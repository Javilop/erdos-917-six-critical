#!/usr/bin/env python3
"""Second certificate check using rational squares and permutation sums."""
from pathlib import Path
from fractions import Fraction as F
import json
import subprocess
import sys
import os
import tempfile

def check(ok):
    if not ok:
        raise ArithmeticError("invalid input to independent check")

def integral(x, limit=10**18):
    check(type(x) is int and abs(x) <= limit)

def diagonalize(rows):
    # L D L^T, computed column by column over the rationals.
    k = len(rows)
    check(1 <= k <= 128 and all(len(r) == k for r in rows))
    for j in range(k):
        for i in range(k):
            integral(rows[j][i])
            check(rows[j][i] == rows[i][j])
    lower = []
    diag = []
    for j in range(k):
        row = []
        for i in range(j):
            rhs = rows[j][i] - sum(x*y*z for x,y,z in zip(row,lower[i],diag))
            row.append(F(rhs,diag[i]))
        pivot = rows[j][j] - sum(d*e*e for d,e in zip(diag,row))
        check(pivot > 0)
        lower.append(row)
        diag.append(pivot)
    return k

def write(data,path):
    with path.open("w") as f:
        def emit(*values):
            print(*values,file=f)
        scale = data["scale"]
        integral(scale)
        check(scale>0)
        blocks = data["blocks"]
        terms = data["terms"]
        check(0<len(terms)<=512 and 0<len(blocks)<=256)
        emit(scale,len(terms),len(blocks))
        for tag,*indices,weight in terms:
            check(len(indices)=={"B":1,"C":1,"T":0}[tag])
            for i in indices:
                integral(i,500)
                check(i>=0)
            if tag in ("B","C"):
                check(1<=indices[0]<=4)
            integral(weight)
            check(weight>=0)
            emit(tag,*indices,weight)
        total = 0
        for r,code,look,rows in blocks:
            integral(r)
            check(r in (1,3,5))
            integral(code)
            check(0<=code<2**(r*(r-1)//2))
            dim=diagonalize(rows)
            total += dim
            for i in look:
                integral(i,dim)
            k=(7-r)//2
            check(len(look)==2**(k*r+k*(k-1)//2))
            emit(r,code,len(look),dim)
            emit(*look)
            for row in rows:
                emit(*row)
    print("Rational diagonalization passed",len(blocks),"blocks and",total,"positive pivots",flush=True)

if __name__=="__main__":
    root=Path(__file__).resolve().parent
    data=json.loads((Path(sys.argv[1]) if len(sys.argv)>1 else root/"proof.json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        dst=Path(tmp)/"linear.txt"
        exe=Path(tmp)/"sums"
        write(data,dst)
        subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++20",
                        "-Wall","-Wextra",str(root/"sums.cpp"),"-o",str(exe)],check=True)
        with dst.open() as handle:
            subprocess.run([str(exe)],check=True,stdin=handle)
