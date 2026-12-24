#!/usr/bin/env python3
"""Verify the finite inequality for ordered seven-vertex graphs. Python 3.10+."""
import json
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
import sys

BOUND = Fraction(153,500)
ORDER = 7
EDGES = 21
PERMS = factorial(ORDER)

def require(condition,reason):
    if not condition:
        raise ValueError(reason)

def positive(matrix):
    """Fraction-free elimination. Positive leading minors suffice."""
    n = len(matrix)
    require(n and all(len(row) == n for row in matrix),"square")
    require(all(type(x) is int for row in matrix for x in row),"integral entries")
    require(matrix == list(map(list,zip(*matrix))),"symmetry")
    a = [row[:] for row in matrix]
    prev = 1
    for k in range(n):
        diag = a[k][k]
        require(diag > 0,"positive leading minors")
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j],r = divmod(a[i][j]*diag - a[i][k]*a[k][j],prev)
                require(not r,"Bareiss division")
        prev = diag

def link(i,j):
    if j<i:
        i,j = j,i
    return 1 << (j*(j-1)//2+i)

def selector(edges):
    """Extract a word from an integer encoding the edges on the seven vertices."""
    bits = tuple(link(i,j) for i,j in edges)
    maps = []
    for offset in range(0,21,7):
        maps.append([sum(1<<k for k,b in enumerate(bits) if (x<<offset)&b) for x in range(128)])
    return maps

def take(word,t):
    return t[0][word&127] | t[1][word>>7&127] | t[2][word>>14]

def blocks(data):
    roots = {}
    total = 0
    for r,code,lookup,matrix in data:
        require(r in (1,3,5),"root order")
        root = list(combinations(range(r),2))
        require(type(code) is int and 0 <= code < 1<<len(root),"root mask")
        k = (ORDER-r)//2
        ext = [(i,j) for i,j in combinations(range(r+k),2) if j>=r]
        other = [(i if i<r else i+k,j+k) for i,j in ext]
        if r not in roots:
            roots[r] = (selector(root),selector(ext),selector(other),{})
        index = roots[r][3]
        positive(matrix)
        require(len(lookup)==1<<len(ext),"lookup length")
        require(all(type(x) is int and abs(x)<=len(matrix) for x in lookup),"flag index")
        tab = index.get(code)
        if tab is None:
            tab = [[0]*len(lookup) for _ in lookup]
            index[code] = tab
        for x,i in enumerate(lookup):
            if i:
                for y,j in enumerate(lookup):
                    if j:
                        tab[x][y] += (1 if i*j>0 else -1)*matrix[abs(i)-1][abs(j)-1]
        total += len(matrix)
    print("Positive blocks",len(data),"total dimension",total,flush=True)
    return list(roots.values())

def scalar(terms):
    """Integer coefficients of the two rooted inequalities."""
    t4 = {}
    t3 = {}
    cost = {
        "B": {110:-84,111:-57,120:-420,121:-378,130:-120,131:-66,141:126,
              220:339,221:360,222:225,231:1404,232:1122,242:1924,
              332:669,333:522,343:1466,444:732},
        "C": {110:-732,111:-696,120:-1182,121:-1254,130:727,131:842,141:2751,
              220:936,221:1461,222:864,231:5127,232:4608,242:6894,
              332:2251,333:1912,343:3918,444:1470}
    }
    edge = {
        "B": {121:324,131:324,141:324,221:150,222:60,231:324,232:324,
              242:324,332:156,333:162,343:312},
        "C": {121:2022,131:2022,141:2022,221:705,222:216,231:1468,232:2014,
              242:2022,332:339,333:863,343:1266}
    }
    for kind,*p,mul in terms:
        require(all(type(x) is int and x>=0 for x in p+[mul]),"nonnegative multipliers")
        if kind == "T":
            require(p==[],"triangle parameters")
            v=[]
            for j in range(8):
                d1 = 2*(j==6)-int(j&1==0)
                d2 = 2*(j==5)-int(j&2==0)
                v.append(8*(d1+d2)-5*(j in (5,6)))
            tab = t3.setdefault(93,[0]*128)
            for x in range(8):
                for y in range(8):
                    d1 = 2*(x==6)-int(x&1==0)
                    d2 = 2*(y==5)-int(y&2==0)
                    for e in (0,1):
                        loss = 1024*int(x==6 and y==5 and not e)-256*d1*d2
                        tab[x*16+2*y+e] += mul*(loss+v[x]*v[y])
            continue
        require(kind in ("B","C") and len(p)==1 and 1<=p[0]<=4,"four-clique parameters")
        for a in range(1,16):
            for b in range(1,16):
                i,j = a.bit_count(),b.bit_count()
                if i>j:
                    continue
                tag=100*i+10*j+(a&b).bit_count()
                for c in range(1,16):
                    if c.bit_count()!=p[0]:
                        continue
                    for f in (0,1):
                        key = (a,b,c,f)
                        t4[key] = t4.get(key,0)+mul*(cost[kind][tag]-edge[kind].get(tag,0)*f)
    return t4,t3

def table(data):
    q = blocks(data["blocks"])
    t4,t3 = scalar(data["terms"])
    values = []
    for x in range(1<<EDGES):
        res = 0
        for r,l,h,lookup in q:
            tab = lookup.get(take(x,r))
            if tab is not None:
                res += tab[take(x,l)][take(x,h)]
        if x&7==7:
            # Vertex j contributes j bits, from the earlier vertices in order.
            mask3 = x>>3&7
            mask4 = x>>6&15
            mask5 = x>>10&31
            mask6 = x>>15
            key = 16*(mask5&7)+2*(mask6&7)+(mask6>>5)
            if key in t3:
                res += t3[key][16*mask3+2*(mask4&7)+(mask4>>3)]
            if mask3==7:
                res += t4.get((15-mask4,15-(mask5&15),15-(mask6&15),mask5>>4),0)
        values.append(res)
    return values

def verify(data):
    scale = data["scale"]
    require(type(scale) is int and scale>0,"positive scale")
    values = table(data)
    cliques = [sum(link(i,j) for i,j in combinations(y,2))
               for y in combinations(range(ORDER),5)]
    stars = [sum(link(i,j) for j in range(ORDER) if j!=i) for i in range(ORDER)]
    moves = [selector([(u[i],u[j]) for j in range(ORDER) for i in range(j)])
             for u in permutations(range(ORDER))]
    seen = bytearray(1<<EDGES)
    best = None
    all_graphs = eligible = tested = 0
    for x in range(1<<EDGES):
        if seen[x]:
            continue
        all_graphs += 1
        total = 0
        for t in moves:
            y = take(x,t)
            seen[y] = 1
            total += values[y]
        if any(x & mask == mask for mask in cliques):
            continue
        eligible += 1
        degrees = sorted((x & s).bit_count() for s in stars)
        if degrees == [4]*5+[6]*2:
            continue
        tested += 1
        bound = Fraction(x.bit_count(),2*EDGES) + Fraction(total,2*PERMS*scale)
        if best is None or bound>best:
            best = bound
            index = x
    require((all_graphs,eligible,tested)==(1044,986,985),"enumeration")
    print("Graphs",all_graphs,"K5-free",eligible,"tested",tested)
    print("Largest certificate value",best,"at mask",index)
    print("Minimum slack",BOUND-best)
    require(best <= BOUND,"certificate inequality")
    return best

if __name__=="__main__":
    path = Path(__file__).with_name("proof.json") if len(sys.argv)==1 else Path(sys.argv[1])
    verify(json.loads(path.read_text(encoding="utf-8")))
    print("Verified the finite inequality at",BOUND)
