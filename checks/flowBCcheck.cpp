// C++17. Direct integer verification of the local inequalities at a 4-clique.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;

using Group = vector<int>;
struct Vertex {
    int S=0,T=0,par=0,special=0,F=0;
    array<int,4> forced{};  // 0 or a singleton bit, indexed by the pivot
};
int count_bits(int x) { int n=0; for(;x;x&=x-1) ++n; return n; }
int bit(int i) { return 1<<i; }
vector<Vertex> types(4); // indices 0 to 3 denote surplus contacts
vector<Group> groups;
int token(const Vertex& a) {
    for(int i=4; i<int(types.size()); ++i) {
        const Vertex& b=types[i];
        if(a.S==b.S && a.T==b.T && a.par==b.par &&
           a.special==b.special && a.forced==b.forced) return i;
    }
    types.push_back(a);
    return int(types.size())-1;
}
void completions(Group& g, array<int,4> contacts, int i=0) {
    if(i==4) { groups.push_back(g); return; }
    Vertex v; v.S=bit(i);
    for(int t=0;t<=contacts[i];++t) {
        size_t size=g.size();
        g.insert(g.end(),t,i);
        g.insert(g.end(),contacts[i]-t,token(v));
        completions(g,contacts,i+1);
        g.resize(size);
    }
}
void enumerate() {
    // At index k, digit 0 unused, 1 touched, or 2+i for a parent touching i.
    for(int S=1;S<=15;++S) if(count_bits(S)>=2) {
        for(int code=0;code<6*6*6*6;++code) {
            Vertex a; a.S=S;
            Group g;
            int n=code,used=0;
            bool ok=true;
            array<int,4> contacts{},blocked{};
            for(int k=0;k<4;++k) {
                int d=n%6; n/=6;
                if(d==0) continue;
                if(!(S&bit(k))) { ok=false; break; }
                if(d==1) {
                    if(count_bits(S)==2) { ok=false; break; }
                    a.T|=bit(k); ++contacts[k]; continue;
                }
                int i=d-2;
                if(i==k) { ok=false; break; }
                Vertex p;
                p.par=p.F=bit(k); p.T=bit(i); p.S=p.par|p.T;
                for(int j=0;j<4;++j) if(!(p.S&bit(j))) {
                    p.forced[j]=p.par; blocked[j]|=p.par;
                }
                used|=p.par; ++contacts[i]; g.push_back(token(p));
            }
            if(!ok) continue;
            for(int j=0;j<4;++j) if(!(S&bit(j))) {
                int R=S & ~(a.T|blocked[j]);
                if(!R) { ok=false; break; }
                if(count_bits(R)==1) { a.forced[j]=R; a.F|=R; }
            }
            if(!ok) continue;
            a.special=a.F&used;
            g.push_back(token(a));
            completions(g,contacts);
        }
    }
}
bool excluded(const Vertex& a,const Vertex& b) {
    for(int j=0;j<4;++j)
        if(a.forced[j] && a.forced[j]==b.forced[j]) return true;
    return (a.special & (b.special|b.par)) || (a.par & b.special);
}
struct Table {
    int q[445]={},e[445]={},lambda[5]={};
    Table(array<int,17> c, array<int,8> w, int U, int l2, int l3) {
        int i=0;
        for(int t:{110,111,120,121,130,131,141,220,221,222,231,232,242,332,333,343,444})
            q[t]=c[i++];
        i=0;
        for(int t:{221,222,231,232,242,332,333,343}) e[t]=w[i++];
        lambda[1]=U; lambda[2]=l2; lambda[3]=l3;
    }
    int ordered(int u, int v) const {
        if(u<4) return 0;
        const auto &a=types[u], &b=types[v];
        int s=count_bits(a.S);
        if(v<4) return ((s==1 ? a.S:a.F)&bit(v)) ? -lambda[s] : 0;
        int t=count_bits(b.S);
        if(s>t) return 0;
        int key=100*s+10*t+count_bits(a.S&b.S);
        if(!e[key] || excluded(a,b)) return q[key];
        int payment=lambda[s]*count_bits(a.F&b.T)+lambda[t]*count_bits(b.F&a.T);
        return q[key]-max(0,e[key]-payment/(1+(s==t)));
    }
    bool check() const {
        vector<vector<int>> matrix(types.size(),vector<int>(types.size()));
        for(int i=0;i<int(types.size());++i) for(int j=0;j<int(types.size());++j)
            matrix[i][j]=ordered(i,j)+ordered(j,i);
        long long pairs=0,zero=0;
        for(int i=0;i<int(groups.size());++i) {
            vector<int> row(types.size());
            for(int u:groups[i]) for(int v=0;v<int(types.size());++v) row[v]+=matrix[u][v];
            for(int j=0;j<=i;++j) {
                int total=0;
                for(int v:groups[j]) total+=row[v];
                if(total<0) {
                    cerr<<"Negative value "<<total<<" at "<<i<<' '<<j<<'\n'; return false;
                }
                ++pairs; zero+=(total==0);
            }
        }
        cout<<pairs<<" pairs, "<<zero<<" zero, all nonnegative\n";
        return true;
    }
};
int main() {
    enumerate();
    cout<<groups.size()<<" groups\n";
    if(groups.size()!=6899) return 1;
    Table B({-84,-57,-420,-378,-120,-66,126,339,360,225,1404,1122,1924,669,522,1466,732},
            {150,60,324,324,324,156,162,312},324,324,324);
    Table C({-732,-696,-1182,-1254,727,842,2751,936,1461,864,5127,4608,6894,2251,1912,3918,1470},
            {705,216,1468,2014,2022,339,863,1266},2022,2022,1266);
    return B.check() && C.check() ? 0 : 1;
}
