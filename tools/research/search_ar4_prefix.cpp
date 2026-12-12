// Exploratory bounded candidate search; the separate direct replay is decisive.
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <random>
#include <numeric>
using namespace std; using I=long long; using V=array<I,4>;
I dot(V a,V b){I s=0;for(int j=0;j<4;j++)s+=a[j]*b[j];return s;}
I sum(V a){return accumulate(a.begin(),a.end(),0LL);}
I floorD(I a,I b){I q=a/b;return q-(a%b<0);}
int main(int argc,char**argv){if(argc!=2)return 1;string blocks=argv[1];if(blocks.size()<1||blocks.size()>9||blocks.find_first_not_of("AB")!=string::npos)return 1;vector<int>w;for(char c:blocks){for(int i:{0,1,c=='A'?2:3,c=='A'?3:2})w.push_back(i);}vector<V> r{{1,1,1,1}};for(int s:w){V a=r.back();for(int j=0;j<4;j++)if(j!=s)a[j]+=a[s];r.push_back(a);}V row=r.back();int m=0;for(int i=1;i<4;i++)if(row[i]>row[m])m=i;I l=*min_element(row.begin(),row.end()),u=row[m];int R=(12*l+u+24*(u-l)+l-1)/l+1;vector<int> ax;for(int i=0;i<4;i++)if(i!=m)ax.push_back(i);
auto good=[&](V x,int a,I h,int target){for(int k=w.size()-1;k>=0;k--){int s=w[k];x[s]=sum(x);if(a!=s&&h>=r[k][a]){h-=r[k][a];x[a]--;a=s;}}return a==target&&x==V{0,0,0,0};};
auto slice=[&](V c,int a,int b,int d,int target,I &count){V y=c;y[ax[0]]+=a;y[ax[1]]+=b;y[ax[2]]+=d;y[m]=0;I h=dot(row,y);y[m]=-floorD(h,row[m]);h+=y[m]*row[m]; // h in [0,u)
if(abs(y[m]-c[m])>R)return true;for(int j=0;j<4;j++)if(h<row[j]){count++;if(!good(y,j,h,target))return false;}return true;};
mt19937 rng(733);for(int t=0;t<30000;t++){V c{};int target=t%4,a=target;for(int s:w){int j=a;if(a==s)j=rng()%4;if(a==s&&j!=s)c[j]++;I z=c[s];c[s]=0;c[s]=z-sum(c);a=j;}I n=0;bool ok=true;for(int a:{-R,0,R})for(int b:{-R,0,R})for(int d:{-R,0,R})if(!slice(c,a,b,d,target,n))ok=false;if(!ok)continue;for(int p=0;p<200&&ok;p++)ok=slice(c,int(rng()%(2*R+1))-R,int(rng()%(2*R+1))-R,int(rng()%(2*R+1))-R,target,n);if(!ok)continue;n=0;for(int a=-R;a<=R&&ok;a++)for(int b=-R;b<=R&&ok;b++)for(int d=-R;d<=R&&ok;d++)ok=slice(c,a,b,d,target,n);if(ok){cout<<blocks<<" R "<<R<<" center ";for(auto v:c)cout<<v<<" ";cout<<"target "<<target<<" count "<<n<<endl;return 0;}}cout<<blocks<<" none R "<<R<<endl;}
