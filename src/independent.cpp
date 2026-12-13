// Second enumeration engine, in arbitrary boxes with an optional third axis.
// Build with C++20. The depth-two shortcut in paired.hpp needs -DEXTENDED.
//   independent dimension max_volume jobs [min_volume] [line|box|all|paired|compare|bands]
// Output records are independent of scheduling after sorting.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
#include <chrono>
using namespace std;
// For the supplement: -DEXTENDED adds a second word for volumes 64..72.
#ifdef EXTENDED
using I=unsigned __int128;
constexpr int maximum=72;
inline int countr_zero(I f){return uint64_t(f)?std::countr_zero(uint64_t(f)):64+std::countr_zero(uint64_t(f>>64));}
inline int countl_zero(I f){return uint64_t(f>>64)?std::countl_zero(uint64_t(f>>64)):64+std::countl_zero(uint64_t(f));}
inline int popcount(I f){return std::popcount(uint64_t(f))+std::popcount(uint64_t(f>>64));}
#else
using I=uint64_t;
constexpr int maximum=63;
#endif
using P=array<int,3>;
inline I bit(int i){return I(1)<<i;}
inline int weight(I f){return popcount(f);}
int vol(P p){return p[0]*p[1]*p[2];}
int dim(P p){return (p[0]>1)+(p[1]>1)+(p[2]>1);}
template<class Func> void visit(P shape,Func f){
 for(int z=0;z<shape[2];z++)for(int y=0;y<shape[1];y++)for(int x=0;x<shape[0];x++)f(P{x,y,z});
}
P turn(P p,P shape){for(int i=0;i<3;i++)p[i]=shape[i]-1-p[i];return p;}
struct Test {
 P n;
 int N;
 array<P,maximum> xyz{};
 array<I,maximum> graph{};
 array<I,3> start{},finish{};
 I universe;
 uint64_t eligible=0;
 set<string> found;
 int id(P p)const{return (p[2]*n[1]+p[1])*n[0]+p[0];}
 explicit Test(P box):n(box),N(vol(n)),universe(bit(N)-1){
  visit(n,[&](P p){
   int i=id(p);xyz[i]=p;
   for(int t=0;t<3;t++){
    if(!p[t])start[t]|=bit(i);
    if(p[t]+1==n[t])finish[t]|=bit(i);
    else {P q=p;q[t]++;int j=id(q);graph[j]|=bit(i);graph[i]|=bit(j);}
   }
  });
 }
 I rotated(I m)const{I r=0;while(m){r|=bit(N-1-countr_zero(m));m&=m-1;}return r;}
 bool crosses(I m)const{
  I q=start[0]&m;I todo=m^q;
  while(q){
   if(finish[0]&q)return true;
   int i=countr_zero(q);q&=q-1;
   I fresh=graph[i]&todo;todo-=fresh;q|=fresh;
  }
  return false;
 }
 bool same(I a,I b)const{
  // Exact aperiodic autocorrelation by signed coordinate differences,
  // accumulated independently for each ordered pair of sites.
  int coeff[1024]={};
  for(int t=0;t<2;t++)for(I k=t?b:a;k;k&=k-1){
   auto p=xyz[countr_zero(k)];
   for(I l=t?b:a;l;l&=l-1){
    auto q=xyz[countr_zero(l)];
    int pos=0;
    for(int i=0;i<3;i++)pos=(2*n[i]-1)*pos+(p[i]-q[i]+n[i]-1);
    coeff[pos]+=1-2*t;
   }
  }
  return all_of(begin(coeff),end(coeff),[](int x){return x==0;});
 }
 string picture(I m)const{
  string s;for(int j=0;j<N;j++)s+=(m&bit(j))?'#':'.';return s;
 }
 inline void check(I a,I b){
  if(weight(a)!=weight(b)||a==b||weight(a)<2*n[0]||weight(a)>(n[0]-2)*(N/n[0]))return;
  if((a^b)&(start[0]|finish[0]))return;
  if(weight(a&start[0])<2||weight(a&finish[0])<2)return;
  if(weight(a&(a>>1)&~finish[0])!=weight(b&(b>>1)&~finish[0]))return;
  int sy=n[0];
  if(weight(a&(a>>sy)&~finish[1])!=weight(b&(b>>sy)&~finish[1]))return;
  if(n[2]>1&&weight(a&(a>>(sy*n[1])))!=weight(b&(b>>(sy*n[1]))))return;
  for(int k=1;k<3;k++)if(!((a|b)&start[k])||!((a|b)&finish[k]))return;
  // Every column junction of the on-mask must have two horizontal bonds.
  I ax=a&(a>>1),bx=b&(b>>1);
  bool okA=true,okB=true;
  for(int i=0;i<n[0]-1;i++){
   I c=start[0]<<i;
   okA&=weight(c&ax)>1;okB&=weight(c&bx)>1;
   if(!okA&&!okB)return;
  }
  bool ac=crosses(a),bc=crosses(b);
  if(ac==bc)return;
  if(bc)swap(a,b);
  for(int i=0;i<N;i++){
   if((a&bit(i))&&!crosses(a^bit(i)))return;
   if(!(b&bit(i))&&crosses(b^bit(i)))return;
  }
  ++eligible;
  if(!same(a,b))return;
  found.insert(to_string(weight(a))+" "+picture(a)+" "+picture(b));
 }
};
// Alternative line enumeration. All one-dimensional polynomials of a
// given length are tried. Their full autocorrelations, first and last
// occupied positions and evaluation ratios at 3 are grouped exactly.
using Pair=pair<I,I>;
using Collection=map<Pair,vector<Pair>>;
Collection catalogue(int l){
 map<vector<int>,vector<I>> bins;
 vector<uint64_t> eval(size_t(1)<<l);
 for(I p=1;p<bit(l);p++){
  vector<int> key={countr_zero(p),countl_zero(p)};
  for(int j=l-1;j>=0;j--){key.push_back(weight(p&(p>>j)));eval[p]=3*eval[p]+((p>>j)&1);}
  bins[key].push_back(p);
 }
 Collection c;
 for(auto const& [k,options]:bins)for(I a:options)for(I b:options)if(a<b){
  auto d=gcd(eval[a],eval[b]);c[{eval[a]/d,eval[b]/d}].push_back({a,b});
 }
 return c;
}
struct Strings:Test{
 int axis,l,count;
 vector<Pair> options;
 I examined=0;
 Strings(P shape,int dir):Test(shape),axis(dir),l(n[axis]),count(N/l){}
 void go(int i,I a,I b){
  if(i==count){
   ++examined;
   check(a,b);
   check(a,rotated(b));
   return;
  }
  int pitch=(axis==0?1:axis==1?n[0]:n[0]*n[1]);
  int shift=(i/pitch)*(l*pitch)+i%pitch;
  for(auto [p,q]:options){
   // A transverse line of length l (y or z) may be empty unless it
   // forms an entire x-slice by itself.
   if(axis!=0&&count==n[0]&&weight(p)<2)continue;
   if(axis==0&&weight(p)>n[0]-2)continue;
   I next=a|(p<<shift),other=b|(q<<shift);
#ifdef EXTENDED
   // With at most one remaining x-line, each longitudinal seam
   // needs at least one bond already (two at a leaf).
   if(axis==0 && i>=count-2){
    int needed=2-(count-i-1);
    bool ok=true,alt=true;
    I h=next&(next>>1),k=other&(other>>1);
    for(int j=0;j<n[0]-1 && (ok||alt);j++){
     I layer=start[0]<<j;
     ok=ok && weight(h&layer)>=needed;
     alt=alt && weight(k&layer)>=needed;
    }
    if(!ok&&!alt)continue;
   }
#endif
   go(i+1,next,other);
  }
 }
 void solve(const Collection& all){
  for(auto const& [key,r]:all){
   // The opposite ratio is equivalent by interchanging the pair.
   // For a reversed comparison this also reverses both whole arrays.
   options.clear();options.emplace_back(0,0);
   auto lift=[&](I p){I r=0;for(int k=0;k<l;k++)if(p&bit(k)){P loc{};loc[axis]=k;r|=bit(id(loc));}return r;};
   for(auto [p,q]:r)options.emplace_back(lift(p),lift(q));
#ifdef EXTENDED
   if(axis==0){
    I one=0,other=0;
    for(auto [p,q]:r)if(weight(p)<=n[0]-2){one|=p&(p>>1);other|=q&(q>>1);}
    if(one+1!=bit(l-1)&&other+1!=bit(l-1))continue;
   }
#endif
   go(0,0,0);
  }
 }
};
struct Layer{
 I a=0,ar=0,b=0,br=0;
};
struct Corr{int offset;I mask;};
struct Detail{
 vector<Layer> possibilities;
 vector<Corr> test;
};
struct Many:Test{
 P U,V;
 int direction,depth;
 vector<Detail> steps;
 I attempts=0,leaves=0;
 explicit Many(P box,P v):Test(box),V(v){
  for(int i=0;i<3;i++)U[i]=n[i]-V[i]+1;
  direction=int(std::max_element(n.begin(),n.end())-n.begin());
  depth=(max(U[direction],V[direction])+1)/2;steps.resize(depth);
  // Add one inversion-related pair of layers to each factor per step.
  for(auto& step:steps)step.possibilities.emplace_back();
  for(int i=0;i<2;i++){
   P shape=i?V:U;
   visit(shape,[&](P p){
    if(i&&p[0]==V[0]-1)return;
    P q=turn(p,shape);int s=min(p[direction],q[direction]);
    auto& choices=steps[s].possibilities;
    size_t l=choices.size();
    I head=bit(id(p)),tail=bit(id(q));
    if(i&&!p[0]){head|=tail;tail=head;}
    for(size_t k=0;k<l;k++){
     Layer t=choices[k];
     if(i){t.b|=head;t.br|=tail;}else{t.a|=head;t.ar|=tail;}
     choices.push_back(t);
    }
   });
  }
  P full{2*n[0]-1,2*n[1]-1,2*n[2]-1};
  visit(full,[&](P r){
   P lag=r;for(int i=0;i<3;i++)lag[i]+=1-n[i];
   int t=n[direction]-1-lag[direction];
   if(t<0||t>=depth||!lag[direction])return;
   I sources=0;
   visit(n,[&](P p){
    P q=p;
    for(int i=0;i<3;i++){
     q[i]+=lag[i];if(q[i]<0||q[i]>=n[i])return;
    }
    sources|=bit(id(p));
   });
   int diff=id(lag);if(diff<0){sources>>=-diff;diff=-diff;}
   steps[t].test.push_back({diff,sources});
  });
  for(auto& phase:steps)sort(phase.test.begin(),phase.test.end(),[](Corr x,Corr y){return weight(x.mask)>weight(y.mask);});
 }
 static inline I times(I a,I b){
  // XOR convolution. Factor spans sum to the box span, so mixed-radix
  // coordinates never carry to the next row or plane.
  I r=0;for(;a;a&=a-1)r^=b<<countr_zero(a);return r;
 }
 void dfs(int j,Layer old){
  const Detail& field=steps[j];
  for(auto z:field.possibilities){
   if((old.a==old.ar&&z.a>z.ar)||(old.b==old.br&&z.b>z.br))continue;
   Layer v{old.a|z.a,old.ar|z.ar,old.b|z.b,old.br|z.br};
   if(j==0){
    if(!(v.a&start[direction])||!(v.ar&start[direction]))continue;
    if(!((v.b|v.br)&start[direction]))continue;
   }
   if((2*j+2>=U[direction]&&v.a==v.ar)||(2*j+2>=V[direction]&&v.b==v.br))continue;
   ++attempts;
   I x,y;
   if(vol(U)<vol(V)){x=times(v.a,v.b);y=times(v.a,v.br);}
   else{x=times(v.b,v.a);y=times(v.br,v.a);}
   if(j+1==depth){++leaves;check(x,y);continue;}
   if(direction==0&&(weight(x&start[0])<2||weight(x&finish[0])<2))continue;
   if(direction==0&&j>0){
    I first=start[0]<<(j-1),last=start[0]<<(n[0]-1-j);
    I X=x&(x>>1),Y=y&(y>>1);
    if((weight(first&X)<2||weight(last&X)<2)&&(weight(first&Y)<2||weight(last&Y)<2))continue;
   }
   bool allowed=true;
   for(auto [d,m]:field.test)if(weight(x&(x>>d)&m)!=weight(y&(y>>d)&m)){allowed=false;break;}
   if(allowed)dfs(j+1,v);
  }
 }
};
#ifdef EXTENDED
#include "paired.hpp"
#endif
struct Work{P box,v;int axis,estimate;};
int main(int argc,char**argv){
 if(argc<4)return 2;
 int dimension=atoi(argv[1]),hi=atoi(argv[2]),jobs=atoi(argv[3]),lo=argc>4?atoi(argv[4]):1;
 string mode=argc>5?argv[5]:"all";
 if(hi>maximum||hi<1||lo<1||(dimension==2&&hi>59)||hi<lo||jobs<1||jobs>64||(dimension!=2&&dimension!=3))return 2;
 vector<Work> todo;set<int> lengths;
 for(int w=4;w<=hi/(dimension==2?3:4);w++)
 for(int h=(dimension==2?3:2);h<=hi/w;h++)
 for(int d=dimension==2?1:2;d<=(dimension==2?1:h);d++){
  P n={w,h,d};
  if(vol(n)>hi||vol(n)<lo||2*w>(w-2)*h*d)continue;
  if(mode!="box"&&mode!="paired"&&mode!="compare")for(int axis=0;axis<dimension;axis++)if(n[axis]>=4){
   lengths.insert(n[axis]);todo.push_back({n,{},axis,n[axis]});
  }
  if(mode!="line")visit(n,[&](P k){
   P u,v;
   for(int i=0;i<3;i++){v[i]=k[i]+1;u[i]=n[i]-k[i];}
   if(v[0]<3||dim(u)<2||dim(v)<2)return;
   int cost=vol(u)+vol(v)-v[1]*v[2];
#ifdef EXTENDED
   if(mode=="paired"&&!pairedJob(n,v))return;
   if(mode=="compare"&&!(n[2]==2 && ((n==P{6,5,2}&&v==P{3,2,1})||
        (n==P{6,6,2}&&v==P{3,4,1})||(n==P{5,7,2}&&v==P{4,6,2})||
        (n==P{6,6,2}&&v==P{4,5,2})||(n==P{7,5,2}&&v==P{4,2,1}))))return;
#endif
   todo.push_back({n,v,-1,cost});
  });
 }
 map<int,Collection> database;for(int l:lengths)database[l]=catalogue(l);
 sort(todo.begin(),todo.end(),[](auto& a,auto& b){return a.estimate>b.estimate;});
 mutex out;atomic<size_t> next{0};
 auto start=chrono::steady_clock::now();vector<thread> pool;
 for(int i=0;i<jobs;i++)pool.emplace_back([&](){
  while(true){
   size_t pos=next++;if(pos>=todo.size())break;
   auto [n,v,axis,cost]=todo[pos];I a,b,hits;set<string> results;bool layered=false;
   if(axis>=0){
    Strings r(n,axis);r.solve(database.at(n[axis]));a=b=r.examined;hits=r.eligible;results=std::move(r.found);
#ifdef EXTENDED
   }else if((pairedJob(n,v)&&mode!="bands")||mode=="compare"){
    Paired r(n,v);r.run();a=r.examined;b=r.joined;hits=r.eligible;
    results=std::move(r.found);layered=true;
#endif
   }else{
    Many r(n,v);r.dfs(0,{});a=r.attempts;b=r.leaves;hits=r.eligible;results=std::move(r.found);
   }
   lock_guard<mutex> hold(out);
   printf("case %d %d %d %d %d %d %d %llu %llu %llu %zu%s\n",n[0],n[1],n[2],axis,v[0],v[1],v[2],
    (unsigned long long)a,(unsigned long long)b,(unsigned long long)hits,results.size(),layered?" paired":"");
   for(const auto& s:results)printf("hit %d %d %d %s\n",n[0],n[1],n[2],s.c_str());
   fflush(stdout);
  }
 });
 for(auto& t:pool)t.join();
 fprintf(stderr,"checked %zu cases in %.3f s\n",todo.size(),chrono::duration<double>(chrono::steady_clock::now()-start).count());
}
