// Independent three-dimensional census using line and section quotients.
// clang++ -O3 -march=native -std=c++20 sections.cpp -o sections
// sections minVolume maxVolume threads [all|lines|thin|thick]
// Tested on x64 Clang. -DPORTABLE replaces carryless multiplication.
// Requires an unsigned 128-bit type. Volumes up to 72.
#include <algorithm>
#include <atomic>
#include <array>
#include <chrono>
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
#include <bit>
#ifndef PORTABLE
#include <immintrin.h>
#endif
using namespace std;
using Mask=unsigned __int128;
using Word=uint64_t;
using Triple=array<int,3>;
using Key=pair<Word,Word>;
using Catalog=map<Key,vector<Key>>;
inline int sizeOf(Triple q){return q[0]*q[1]*q[2];}
inline int weight(Mask a){return popcount(Word(a))+popcount(Word(a>>64));}
inline Mask one(int i){return Mask(1)<<i;}
inline int place(Triple shape,Triple v){return v[0]+shape[0]*(v[1]+v[2]*shape[1]);}
inline int bottom(Mask a){return Word(a)?countr_zero(Word(a)):64+countr_zero(Word(a>>64));}
inline Mask rev(Mask m,int n){
#ifdef __clang__
 return ((Mask(__builtin_bitreverse64(Word(m)))<<64)|__builtin_bitreverse64(Word(m>>64)))>>(128-n);
#else
 Mask out=0;for(;m;m&=m-1)out|=one(n-1-bottom(m));return out;
#endif
}
inline Mask multiply(Word a,Word b){
#ifdef PORTABLE
 Mask out=0;while(a){out^=Mask(b)<<countr_zero(a);a&=a-1;}return out;
#else
 __m128i q=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);
 return (Mask(Word(_mm_extract_epi64(q,1)))<<64)|Word(_mm_cvtsi128_si64(q));
#endif
}
template<class F>void each(Triple n,F fn){
 for(int z=0;z<n[2];z++)for(int y=0;y<n[1];y++)for(int x=0;x<n[0];x++)fn(Triple{x,y,z});
}
#ifdef NEARBY
#include "nearby.hpp"
constexpr int budget=1;
#else
constexpr int budget=2;
#endif
struct Box{
 Triple n;int N;
 Mask board;
 int step[3];
 Mask start[3]{},end[3]{};
 // Store the halves in portable 64-bit fields. Some Win64 C++ ABIs
 // under-align a vector of pairs containing an extended integer.
 struct Lag{int d; Word lo,hi; Mask cells() const{return lo|(Mask(hi)<<64);}};
 vector<Lag> corr;
 Word checks=0,exact=0;
 set<string> hits;
#ifdef NEARBY
 Nearby closest{n};
#endif
 explicit Box(Triple size):n(size),N(sizeOf(n)),board(one(N)-1),step{1,n[0],n[0]*n[1]}{
  each(n,[&](Triple c){for(int d=0;d<3;d++){
   if(c[d]==0)start[d]|=one(place(n,c));
   if(c[d]==n[d]-1)end[d]|=one(place(n,c));
  }});
  each({2*n[0]-1,2*n[1]-1,2*n[2]-1},[&](Triple v){
   for(int i=0;i<3;i++)v[i]-=n[i]-1;
   int lag=place(n,v);if(lag<=0)return;
   Mask pts=0;
   each(n,[&](Triple p){
    for(int i=0;i<3;i++)if(p[i]+v[i]<0||p[i]+v[i]>=n[i])return;
    pts|=one(place(n,p));
   });
   corr.push_back({lag,Word(pts),Word(pts>>64)});
  });
  sort(corr.begin(),corr.end(),[](Lag a,Lag b){return weight(a.cells())>weight(b.cells());});
 }
 inline Mask spread(Mask p)const{
  Mask r=p;
  for(int j=0;j<3;j++)r|=((p&~start[j])>>step[j])|((p&~end[j])<<step[j]);
  return r;
 }
 Mask flood(Mask m,Mask p)const{
  p&=m;
  while(true){Mask a=spread(p)&m;if(a==p)return p;p=a;}
 }
 bool on(Mask m)const{
  Mask part=flood(m,start[0]);
  if(!(part&end[0]))return false;
  if constexpr(budget==1)return true;
  for(;part;part&=part-1)if(!(flood(m^(part&-part),start[0])&end[0]))return false;
  return true;
 }
 bool off(Mask m)const{
  auto a=flood(m,start[0]);
  if(a&end[0])return false;
  if constexpr(budget==1)return true;
  auto b=flood(m,end[0]);
  return !((spread(a)|start[0])&(spread(b)|end[0])&board);
 }
 string pattern(Mask p)const{
  string s;for(int i=0;i<N;i++)s.push_back((p>>i)&1?'#':'.');return s;
 }
 void record(Mask p,Mask q){
#ifdef NEARBY
  closest.consider(p,q,[&](){return pattern(p)+" "+pattern(q);});
#else
  hits.insert(to_string(weight(p))+" "+pattern(p)+" "+pattern(q));
#endif
 }
 inline void check(Mask p,Mask q){
  ++checks;
  if(p==q||weight(p)!=weight(q)||weight(p)<budget*n[0]||weight(p)>(n[0]-budget)*n[1]*n[2])return;
  if((p^q)&(start[0]|end[0]))return;
  if(weight(p&start[0])<budget||weight(p&end[0])<budget)return;
  for(int i=1;i<3;i++)if(!((p|q)&start[i])||!((p|q)&end[i]))return;
  for(auto t:corr){
   const auto pts=t.cells();
   if(weight(p&(p>>t.d)&pts)!=weight(q&(q>>t.d)&pts))return;
  }
  ++exact;
  if(off(p)&&on(q))record(q,p);
  if(off(q)&&on(p))record(p,q);
 }
};
struct Spec{
 Triple n,u,v;int axis;bool rotate;
 int cost;string type;
};
static Catalog lines(int length){
 // A slice that is a line can be catalogued directly.
 map<array<int,20>,vector<Word>> bins;
 for(Word x=1;x<(Word(1)<<length);x++){
  array<int,20> s{};
  s[0]=countr_zero(x);s[1]=countl_zero(x);
  for(int i=0;i<length;i++)s[2+i]=popcount(x&(x>>i));
  bins[s].push_back(x);
 }
 Catalog res;
 for(auto& [key,e]:bins)for(auto a:e)for(auto b:e)if(a<b){
  auto d=gcd(a,b);res[{a/d,b/d}].emplace_back(a,b);
 }
 return res;
}
// Encoding the coefficients of a factor in the output pitch. Pairs
// give its direct and reciprocal patterns. X boundary columns of V
// are tied if the complete V lies in the current plane.
struct Basis{
 vector<Key> gen;
 Word sides[6]{};
 int len=0;
 Basis(Triple n,Triple shape,bool constrained){
  each(shape,[&](Triple p){
   Triple r;for(int j=0;j<3;j++)r[j]=shape[j]-1-p[j];
   int i=place(n,p),k=place(n,r);
   if(i>=64||k>=64)throw logic_error("shape");
   for(int j=0;j<3;j++){
    if(!p[j])sides[2*j]|=Word(1)<<i;
    if(!r[j])sides[2*j+1]|=Word(1)<<i;
   }
   if(constrained&&r[0]==0)return;
   Word x=Word(1)<<i,y=Word(1)<<k;
   if(constrained&&!p[0]){x|=y;y=x;}
   gen.emplace_back(x,y);
  });
  len=int(gen.size());
 }
 // Walk the coefficient cube in Gray order.
 template<class F>void enumerate(bool full,bool v,F fn)const{
  Key z{};if(len>34)throw logic_error("excessive size");
  for(Word j=1;j<Word(1)<<len;j++){
   auto [a,b]=gen[countr_zero(j)];z.first^=a;z.second^=b;
   if(full){
    if(z.first>=z.second)continue;
    if(!(z.first&sides[0])||!(z.first&sides[1]))continue;
    if(v){
     if(!(z.first&(sides[2]|sides[3]))||!(z.first&(sides[4]|sides[5])))continue;
    }else if(!(z.first&sides[2])||!(z.first&sides[3])||
             !(z.first&sides[4])||!(z.first&sides[5]))continue;
   }
   fn(z);
  }
 }
};
struct SectionRun:Box{
 Spec s;
 int count=0,pitch=0;
 Triple unit{};
 vector<Mask> items;vector<pair<Mask,Mask>> tuples;
 Word generated=0;
 explicit SectionRun(Spec q):Box(q.n),s(q){}
 // For a line case the correct orientation can be either. For a thin
 // case we know which factor is the common one across the section.
 void cross(int i,Mask a,Mask b){
  if(i==count){
   if(s.type=="lines"){check(a,b);check(a,rev(b,N));}
   else check(a,s.rotate?rev(b,N):b);
   return;
  }
  int shift=s.type=="lines"?(i/pitch)*pitch*n[s.axis]+i%pitch:i*pitch;
  for(auto [x,y]:tuples){
   if(s.type=="lines"&&s.axis==0&&weight(x)>n[0]-budget)continue;
   Mask u=a|(x<<shift),v=b|(y<<shift);
   if(s.type=="thin"&&s.axis==0&&i){
    // At each newly completed pair of x-planes one of the two
    // candidates must have enough bonds. Here the rotation is fixed.
    Mask plane=start[0]<<(i-1);
    if(weight(plane&u&(u>>1))<budget&&weight(plane&v&(v>>1))<budget)continue;
   }
   cross(i+1,u,v);
  }
 }
 Mask stretch(Word m)const{
  Mask t=0;
  for(;m;m&=m-1){
   int i=countr_zero(m);
   if(s.type=="lines")t|=one(pitch*i);
   else t|=items[i];
  }
  return t;
 }
 void consume(const vector<Key>& entries){
  tuples.clear();tuples.emplace_back(0,0);
  for(auto [x,y]:entries)tuples.emplace_back(stretch(x),stretch(y));
  cross(0,0,0);
 }
 // Only the x lines can be this long. If the first i rows supply
 // no bond across a cut and one row remains, two bonds are impossible.
 // Reflections permute the cuts. Test each possible on-mask.
 void rows(int i,Mask a,Mask b,Word seenA,Word twoA,Word seenB,Word twoB){
  const Word all=(Word(1)<<(n[0]-1))-1;
  bool last=i==count-1;
  if(last&&seenA!=all&&seenB!=all)return;
  int shift=i*n[0];
  for(auto [x,y]:tuples){
   Word ax=Word(x&(x>>1)),by=Word(y&(y>>1));
   Word twiceA=twoA|(seenA&ax),twiceB=twoB|(seenB&by);
   Mask u=a|(x<<shift),v=b|(y<<shift);
   if(last){
    if(twiceA==all||twiceB==all){check(u,v);check(u,rev(v,N));}
   }else rows(i+1,u,v,seenA|ax,twiceA,seenB|by,twiceB);
  }
 }
 void lineMode(const Catalog& data){
  pitch=step[s.axis];count=N/n[s.axis];
  for(auto& [q,v]:data){
   generated+=v.size();
   if(s.axis!=0||budget==1){consume(v);continue;}
   tuples.clear();tuples.emplace_back(0,0);
   Word possibleA=0,possibleB=0;
   for(auto [x,y]:v)if(popcount(x)<=n[0]-2){
    tuples.emplace_back(x,y);possibleA|=x&(x>>1);possibleB|=y&(y>>1);
   }
   const Word all=(Word(1)<<(n[0]-1))-1;
   if(possibleA==all||possibleB==all)rows(0,0,0,0,0,0,0);
  }
 }
 void thinMode(){
  int axis=s.axis;unit=n;unit[axis]=1;pitch=step[axis];count=n[axis];
  Triple common=s.rotate?s.u:s.v,variable=s.rotate?s.v:s.u;
  variable[axis]=1;
  Basis outer(unit,common,!s.rotate),inner(unit,variable,false);
  each(unit,[&](Triple p){items.push_back(one(place(n,p)));});
  // All true nonempty section pairs have the same positive reduced
  // quotient at radix two. Their integer autocorrelations agree.
  outer.enumerate(true,!s.rotate,[&](Key f){
   Catalog bins;
   inner.enumerate(false,false,[&](Key e){
    generated++;
    Word a=Word(multiply(e.first,f.first)),b=Word(multiply(e.first,f.second));
    // A rotated 2D section need not have the same first and last
    // serialized index as the original. Only its span is fixed.
    if(a==b||popcount(a)!=popcount(b))return;
    // Aperiodic 2D autocorrelation equality also holds after linearization.
    for(int j=1;j<sizeOf(unit);j++)
     if(popcount(a&(a>>j))!=popcount(b&(b>>j)))return;
    Word d=gcd(a,b);
    bins[{a/d,b/d}].emplace_back(a,b);
   });
   for(auto const& [key,v]:bins)consume(v);
  });
 }
 void thickMode(){
  Basis a(n,s.u,false),b(n,s.v,true);
  vector<Key> xs,ys;
  a.enumerate(true,false,[&](Key k){xs.push_back(k);});
  b.enumerate(true,true,[&](Key k){ys.push_back(k);});
  generated=xs.size()*ys.size();
  for(auto [f,unused]:xs)for(auto [g,h]:ys)check(multiply(f,g),multiply(f,h));
 }
};
int main(int argc,char**argv){
 if(argc<4)return 2;
 int lo=atoi(argv[1]),hi=atoi(argv[2]),threads=atoi(argv[3]);string only=argc>4?argv[4]:"all";
 if(lo<1||hi<lo||hi>72||threads<1||threads>64)return 2;
 vector<Spec> jobs;map<int,Catalog> catalog;
#ifdef NEARBY
 // All subboxes at fixed width, sorted by transverse size.
 for(int w=6;w<=6;w++)for(int h=2;h<=6;h++)for(int d=1;d<=min(3,h);d++){
#else
 for(int w=4;w<=hi/4;w++)for(int h=2;h<=hi/(2*w);h++)for(int d=2;d<=h;d++){
#endif
  Triple n{w,h,d};
  if(sizeOf(n)<lo||sizeOf(n)>hi||budget*w>(w-budget)*h*d)continue;
  if(only=="all"||only=="lines")for(int j=0;j<3;j++)if(n[j]>=4){
   if(!catalog.count(n[j]))catalog[n[j]]=lines(n[j]);
   jobs.push_back({n,{},{},j,false,n[j]+14,"lines"});
  }
  each(n,[&](Triple p){
   Triple u,v;int r=0,t=0;
   for(int j=0;j<3;j++){u[j]=n[j]-p[j];v[j]=p[j]+1;r+=u[j]>1;t+=v[j]>1;}
   if(v[0]<3||r<2||t<2)return;
   int x=sizeOf(u),y=sizeOf(v),vFree=y-v[1]*v[2];
   Spec item{n,u,v,-1,false,x+vFree,"thick"};
   int best=1000;
   for(int j=0;j<3;j++){
    if(u[j]==1&&x+y/v[j]<best){best=x+y/v[j];item={n,u,v,j,true,best,"thin"};}
    if(v[j]==1&&vFree+x/u[j]<best){best=vFree+x/u[j];item={n,u,v,j,false,best,"thin"};}
   }
   if(only=="all"||only==item.type)jobs.push_back(item);
  });
 }
 sort(jobs.begin(),jobs.end(),[](Spec a,Spec b){return a.cost>b.cost;});
 auto started=chrono::steady_clock::now();
 vector<thread> workers;atomic<size_t> next{0};mutex output;
 for(int j=0;j<threads;j++)workers.emplace_back([&](){
  for(;;){
   size_t i=next++;if(i>=jobs.size())return;
   Spec q=jobs[i];SectionRun run(q);
   if(q.type=="thin")run.thinMode();else if(q.type=="thick")run.thickMode();else run.lineMode(catalog.at(q.n[q.axis]));
   lock_guard<mutex> l(output);
#ifdef NEARBY
   printf("near %d %d %d %d %d %d %d %llu %llu %llu %llu\n",
     q.n[0],q.n[1],q.n[2],q.type=="lines"?q.axis:-1,q.v[0],q.v[1],q.v[2],
     (unsigned long long)run.generated,(unsigned long long)run.checks,(unsigned long long)run.exact,
     (unsigned long long)run.closest.count);
   for(auto& s:run.closest.witness)if(!s.empty())printf("closest %d %d %d %s\n",q.n[0],q.n[1],q.n[2],s.c_str());
#else
   printf("case %d %d %d %d %d %d %d %llu %llu %llu %zu %s %d %d\n",
   q.n[0],q.n[1],q.n[2],q.type=="lines"?q.axis:-1,q.v[0],q.v[1],q.v[2],
   (unsigned long long)run.generated,(unsigned long long)run.checks,(unsigned long long)run.exact,
   run.hits.size(),q.type.c_str(),q.axis,q.rotate);
   for(auto& s:run.hits)printf("hit %d %d %d %s\n",q.n[0],q.n[1],q.n[2],s.c_str());
   #endif
   fflush(stdout);
  }
 });
 for(auto& t:workers)t.join();
 fprintf(stderr,"checked %zu cases in %.3f s\n",jobs.size(),chrono::duration<double>(chrono::steady_clock::now()-started).count());
}
