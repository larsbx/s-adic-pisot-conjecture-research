// Independent bounded direct-composite replay of the candidate table.
// Compile: c++ -std=c++17 -O3 tools/research/replay_ar4_prefix8.cpp -o replay
// Run: replay < tests/data/ar4-prefix8-candidates.txt
#include <array>
#include <algorithm>
#include <iostream>
#include <set>
#include <string>
#include <limits>
#include <stdexcept>
using I = __int128_t;
using V = std::array<I,4>;
using M = std::array<V,4>; // columns
I sum(V x) { return x[0]+x[1]+x[2]+x[3]; }
I floor_div(I a,I b){ return a/b-(a%b<0); }
bool verify(std::string w,int R,V center,int target,long long expected) {
    if(w.size()!=8 || w[0]!='A'||target<0||target>3||R<0||R>100) return false;
    std::array<int,32> word{};
    for(int i=0;i<8;i++){
        if(w[i]!='A'&&w[i]!='B') return false;
        word[4*i]=0;word[4*i+1]=1;word[4*i+2]=w[i]=='A'?2:3;word[4*i+3]=w[i]=='A'?3:2;
    }
    std::array<M,33> cols{};
    std::array<V,33> lengths{};
    for(int j=0;j<4;j++){cols[0][j][j]=1;lengths[0][j]=1;}
    for(int k=0;k<32;k++){
        int s=word[k];cols[k+1]=cols[k];
        for(int j=0;j<4;j++){
            if(j!=s)for(int i=0;i<4;i++)cols[k+1][j][i]+=cols[k][s][i];
            lengths[k+1][j]=sum(cols[k+1][j]);
        }
    }
    V row=lengths[32];int m=std::max_element(row.begin(),row.end())-row.begin();
    I lo=*std::min_element(row.begin(),row.end()),hi=row[m];
    if(R!=(12*lo+hi+24*(hi-lo)+lo-1)/lo+1)return false;
    I h0=0;for(int j=0;j<4;j++)h0+=row[j]*center[j];
    if(h0<0||h0>=hi)return false;
    std::array<int,3> axes{};int n=0;for(int j=0;j<4;j++)if(j!=m)axes[n++]=j;
    long long faces=0;
    for(int a=-R;a<=R;a++)for(int b=-R;b<=R;b++)for(int c=-R;c<=R;c++){
        V y=center;y[axes[0]]+=a;y[axes[1]]+=b;y[axes[2]]+=c;
        I h=0;for(int j:axes)h+=row[j]*y[j];
        // Enumerate the single possible maximal-row slab coordinate.
        y[m]=-floor_div(h,hi);h+=hi*y[m];
        if(y[m]<center[m]-R||y[m]>center[m]+R)continue;
        V image{};for(int j=0;j<4;j++)for(int i=0;i<4;i++)image[i]+=cols[32][j][i]*y[j];
        for(int j=0;j<4;j++)if(h<row[j]){
            ++faces; I rem=h;int letter=j;V prefix{};
            // Locate the literal leaf of the whole image and accumulate
            // expanded proper prefixes, never transforming face coordinates.
            for(int k=31;k>=0;k--){
                int s=word[k];
                if(letter!=s&&rem>=lengths[k][letter]){
                    rem-=lengths[k][letter];
                    for(int i=0;i<4;i++)prefix[i]+=cols[k][letter][i];
                    letter=s;
                }
            }
            if(rem!=0||letter!=target||prefix!=image)return false;
        }
    }
    return faces>0&&faces==expected;
}
int main(){
    std::set<std::string> seen;std::string w,p;int R,target;long long a,b,c,d,count;
    while(std::cin>>w){
        if(!(std::cin>>p>>R)||p!="R"||!(std::cin>>p>>a>>b>>c>>d)||p!="center"||
           !(std::cin>>p>>target)||p!="target"||!(std::cin>>p>>count)||p!="count"||
           std::max({a,b,c,d})>1000000||std::min({a,b,c,d})< -1000000||
           !seen.insert(w).second||!verify(w,R,{a,b,c,d},target,count)){
            std::cerr<<"REJECT "<<w<<"\n";return 1;
        }
        std::cout<<w<<" verified "<<count<<std::endl;
    }
    if(seen.size()!=128)return 1;
    std::cout<<"128/128 verified\n";
}
