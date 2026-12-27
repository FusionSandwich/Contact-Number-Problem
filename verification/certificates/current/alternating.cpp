// Exact interval certificate for a fixed alternating four-ring.
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <cassert>
using namespace std;
using I=int64_t;
static_assert(numeric_limits<int>::digits>=31);
static_assert(numeric_limits<unsigned long long>::digits>=64);
// A box is a dyadic grid square in [0,1]^2. The corner output
// is n times (u,v) in the diamond.
struct XY{int a,b;};
struct Box{int u,v;};
int n;
XY corner(Box b,int i){
 int a=b.u+(i&1),c=b.v+(i>>1);
 return {a+c-n,a-c};
}
I sq(int x){return I(x)*x;}
I r(XY p){return 2*sq(n)+sq(p.a)+2*sq(p.b);}
// Maximize the separation polynomial at the sixteen corner pairs.
bool compatible(Box a,Box b){
 for(int j=0;j<4;j++){
  XY x=corner(a,j);I t=r(x);
  for(int k=0;k<4;k++){
   XY y=corner(b,k);
   if(8*sq(n)*(sq(x.a-y.a)+2*sq(x.b-y.b))>=t*r(y))return true;
  }
 }
 return false;
}
struct Q{int x,y,z;};
Q P[2][7]={
 {{0,0,1},{-2,-1,3},{-2,1,3},{2,-1,3},{2,1,3},{0,-1,1},{0,1,1}},
 {{1,0,1},{2,-3,11},{2,3,11},{-2,-1,3},{-2,1,3},{0,-1,1},{0,1,1}}
};
// Each bit denotes a template whose 1/200 neighborhoods cover the box.
int tags(Box a){
 int ans=0;
 for(int i=0;i<3;i++)for(Q p:P[i>0]){
  if(i==2)p.x=-p.x;
  bool good=true;
  for(int j=0;j<4;j++){
   XY q=corner(a,j);
   if(200*max(abs(p.z*q.a-n*p.x),abs(p.z*q.b-n*p.y))>n*p.z)good=false;
  }
  if(good)ans|=1<<i;
 }
 return ans;
}
I counts[13]={};
struct Tuple{
 Box b[7];
 void recurse(int depth);
};
struct Step{
 Box b[7][4];
 unsigned char comp[7][4][7];
 unsigned char initial[7];
 int depth;
 Tuple child;
 // Forward propagation. old[j] is the set of remaining legal children
 // of the j-th parent among the still unassigned ones.
 void add(int count, unsigned available, unsigned char *old){
  int k=-1,m=5;
  for(unsigned t=available;t;t&=t-1){
   int j=__builtin_ctz(t),h=__builtin_popcount(old[j]);
   if(h<m)k=j,m=h;
  }
  assert(k>=0);
  available^=1u<<k;
  for(unsigned t=old[k];t;t&=t-1){
   int i=__builtin_ctz(t);
   child.b[count]=b[k][i];
   if(count==6)child.recurse(depth+1);
   else{
    unsigned char d[7]{};bool ok=true;
    for(unsigned s=available;s;s&=s-1){
     int j=__builtin_ctz(s);
     d[j]=old[j]&comp[k][i][j];
     if(!d[j]){ok=false;break;}
    }
    if(ok)add(count+1,available,d);
   }
  }
 }
};
void Tuple::recurse(int depth){
 counts[depth]++;
 if(depth>=8){
  int mask=7;
  for(auto x:b)if(!(mask&=tags(x)))break;
  if(mask)return;
 }
 if(depth==12){
  puts("Unresolved");for(auto x:b)printf("%d,%d ",x.u,x.v);puts("");exit(1);
 }
 n*=2;
 Step S{};S.depth=depth;
 // Retain children with support in every other group.
 for(int i=0;i<7;i++){
  S.initial[i]=15;
  for(int a=0;a<4;a++)S.b[i][a]={2*b[i].u+(a&1),2*b[i].v+(a>>1)};
  for(int j=0;j<i;j++){
   int p=0,q=0;
   for(int a=0;a<4;a++)for(int c=0;c<4;c++)if(compatible(S.b[i][a],S.b[j][c])){
    S.comp[i][a][j]|=1u<<c;S.comp[j][c][i]|=1u<<a;p|=1u<<a;q|=1u<<c;
   }
   S.initial[i]&=p;S.initial[j]&=q;
   if(!S.initial[i]||!S.initial[j]){n/=2;return;}
  }
 }
 S.add(0,127,S.initial);
 n/=2;
}
uint64_t adj[64];Tuple T;
// Form the first cover by visiting compatible sets in increasing order.
void init(int k,uint64_t pool){
 if(k==7){T.recurse(3);return;}
 while(__builtin_popcountll(pool)>=7-k){
  int i=__builtin_ctzll(pool);pool&=pool-1;
  T.b[k]={i/8,i%8};init(k+1,pool&adj[i]);
 }
}
int main(){
 n=8;
 for(int i=0;i<64;i++)for(int j=0;j<64;j++)if(compatible({i/8,i%8},{j/8,j%8}))adj[i]|=uint64_t(1)<<j;
 init(0,~uint64_t(0));
 for(int i=3;i<=12;i++)printf("2^%d: %lld\n",i,(long long)counts[i]);
 puts("PASS");
}
