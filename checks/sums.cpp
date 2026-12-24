// Independent seven-vertex certificate check. Input from alternate.py only.
// Graphs are encoded in lexicographic edge order. Compute sums over
// every permutation for every labelled graph, by seven coset expansions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using I = __int128;
using namespace std;
using Word = unsigned;
constexpr int size7 = 1<<21;
using Order = array<int,7>;
constexpr Order id{0,1,2,3,4,5,6};
Word bit[7][7];

int extract(Word x, int start, int end, int offset=0) {
    // All pairs whose second member is in [start,end), in lexicographic order.
    int v=0,k=0;
    for(int i=0;i<end;i++)
        for(int j=max(i+1,start);j<end;j++)
            v |= ((x&bit[i>=start?i+offset:i][j+offset])!=0)<<k++;
    return v;
}

struct Term {
    char kind{};
    int idx=0;
    long long w=0;
    int difference(int x, int i)const{
        int wanted=(7^(1<<i));
        return 2*(x==wanted) - !(x&(1<<i));
    }
    I form(int x)const{
        return 8*(difference(x,0)+difference(x,1))-5*(x==6||x==5);
    }
};
vector<Term> terms;
vector<I> table[6][1024];

void read_input(long long& scale){
    int n,m;
    cin>>scale>>n>>m;
    for(int j=0;j<n;j++){
        Term t;
        cin>>t.kind;
        if(t.kind=='B'||t.kind=='C')cin>>t.idx;
        cin>>t.w;
        terms.push_back(t);
    }
    for(int k=0;k<m;k++){
        int r,c,len,d;
        cin>>r>>c>>len>>d;
        vector<int> t(len);
        vector<long long> q(d*d);
        for(auto& z:t)cin>>z;
        for(auto& z:q)cin>>z;
        auto& dst=table[r][c];
        if(dst.empty())dst.resize(len*len);
        for(int i=0;i<len;i++)if(t[i])
            for(int j=0;j<len;j++)if(t[j])
                dst[i*len+j]+=I(t[i]*t[j]<0?-1:1)*q[(abs(t[i])-1)*d+abs(t[j])-1];
    }
    if(!cin)throw "data";
}

I evaluate(Word x){
    I v=0;
    for(int r:{1,3,5}){
        int count=(7-r)/2;
        auto& t=table[r][extract(x,0,r)];
        if(t.empty())continue;
        int len=1<<(r*count+count*(count-1)/2);
        v+=t[extract(x,r,r+count)*len+extract(x,r,r+count,count)];
    }
    if(extract(x,0,3)!=7)return v;
    int a=extract(x,3,4),b=extract(x,4,5)&7;
    int c=extract(x,5,6)&7,d=extract(x,6,7)&7;
    int trig=16*c+2*d+!!(x&bit[5][6]);
    for(auto& t:terms)if(t.kind=='T'&&trig==93){
        I miss=a==6&&b==5&&!(x&bit[3][4]);
        I prod=t.difference(a,0)*t.difference(b,1);
        v+=t.w*(1024*miss-256*prod+t.form(a)*t.form(b));
    }
    if(a!=7)return v;
    unsigned A=15^extract(x,4,5);
    unsigned B=15^(extract(x,5,6)&15);
    unsigned C=15^(extract(x,6,7)&15);
    if(!(A&&B&&C))return v;
    int i=popcount(A),j=popcount(B),k=popcount(C);
    if(i>j)return v;
    int adj=!!(x&bit[4][5]),common=popcount(A&B),entry=0,other=0;
    if(i==1){
        if(j==1){entry=-84+27*common; other=-732+36*common;}
        if(j==2){entry=-420+42*common; other=-1182-72*common;}
        if(j==3){entry=-120+54*common; other=727+115*common;}
        if(j==4){entry=126; other=2751;}
        if(j>1){entry-=324*common*adj; other-=2022*common*adj;}
    }
    if(i==2){
        if(j==2){
            entry=common==2 ? 225-60*adj : 339+(21-150*adj)*common;
            other=common==2 ? 864-216*adj : 936+(525-705*adj)*common;
        }
        if(j==3){
            entry=1686-282*common-324*adj;
            other=5646-519*common-(922+546*common)*adj;
        }
        if(j==4){entry=1924-324*adj; other=6894-2022*adj;}
    }
    if(i==3){
        if(j==3){
            entry=963-147*common-(144+6*common)*adj;
            other=2929-339*common-(-709+524*common)*adj;
        }
        if(j==4){entry=1466-312*adj; other=3918-1266*adj;}
    }
    if(i==4){entry=732; other=1470;}
    for(auto& t:terms)if(t.idx==k){
        if(t.kind=='B')v+=I(t.w)*entry;
        if(t.kind=='C')v+=I(t.w)*other;
    }
    return v;
}

void symmetrize(vector<I>& v){
    vector<I> tmp(size7);
    for(int q=1;q<=6;q++){
        tmp=v;
        for(int p=0;p<q;p++){
            Order o=id;
            swap(o[p],o[q]);
            Word move[3][128]={};
            for(int block=0;block<3;block++)
                for(Word val=0;val<128;val++)
                    for(int i=0;i<7;i++)
                        for(int j=i+1;j<7;j++)
                            if(bit[i][j]&(val<<(7*block)))
                                move[block][val]|=bit[o[i]][o[j]];
            for(Word x=0;x<size7;x++)
                tmp[x]+=v[move[0][x%128]|move[1][x/128%128]|move[2][x/16384]];
        }
        v.swap(tmp);
    }
}

string number(I v){
    if(v<0)return "-"+number(-v);
    if(v<10)return string(1,'0'+int(v));
    return number(v/10)+char('0'+v%10);
}

int main(){
    Word code=1;
    for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
        bit[i][j]=bit[j][i]=code;
        code*=2;
    }
    long long scale;
    read_input(scale);
    vector<I> sums(size7);
    for(Word x=0;x<size7;x++)sums[x]=evaluate(x);
    symmetrize(sums);
    int k5=0,join=0,accepted=0;
    Word stars[7]={};
    for(int i=0;i<7;i++)for(int j=0;j<7;j++)stars[i]|=bit[i][j];
    I best=-(I(1)<<125);
    I D=I(42)*5040*scale;
    for(Word x=0;x<size7;x++){
        // Each five-set has a unique omitted pair of vertices.
        bool ban=false;
        for(int i=0;i<7&&!ban;i++)
            for(int j=i+1;j<7;j++)
                if(popcount(x&~(stars[i]|stars[j]))==10){ban=true;break;}
        if(ban){k5++;continue;}
        int dc[7]={};
        for(Word y:stars)dc[popcount(x&y)]++;
        if(dc[4]==5&&dc[6]==2){join++;continue;}
        accepted++;
        I score=I(popcount(x))*5040*scale+21*sums[x];
        best=max(best,score);
    }
    cout<<"Labelled graphs, tested "<<accepted<<", K5 "<<k5<<", join "<<join<<"\n";
    I g=best,h=D;
    while(h!=0){
        I rem=g%h;
        g=h;h=rem;
    }
    cout<<"Largest score "<<number(best/g)<<"/"<<number(D/g)<<"\n";
    if(accepted+k5+join!=size7||join!=252||500*best>153*D)return 1;
    cout<<"Independent check passed at 153/500\n";
}
