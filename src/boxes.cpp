// All bivariate factor shapes, using parity only as a superset.
// Build: clang++ -std=c++20 -O3 -march=native boxes.cpp -o boxes
// Invocation: boxes areaMin areaMax threads [specific width, 0 means all]
// The fast backend uses x86 PCLMUL + BMI2. Compile with -DPORTABLE to
// substitute the short, bit-at-a-time definitions of mul and scatter.
#include "grid.hpp"
#include <atomic>
#include <cstdlib>
#include <thread>
#include <chrono>
#include <tuple>
#include <set>
#ifndef PORTABLE
#include <immintrin.h>
#endif
using namespace twins;
static inline M mul(M a,M b){
#ifdef PORTABLE
 M z=0;for(;b;b&=b-1)z^=a<<std::countr_zero(b);return z;
#else
 return static_cast<M>(_mm_cvtsi128_si64(_mm_clmulepi64_si128(
   _mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0)));
#endif
}
static inline M scatter(M value,M slots){
#ifdef PORTABLE
 M z=0;for(;slots;slots&=slots-1,value>>=1)if(value&1)z|=slots&-slots;
 return z;
#else
 return _pdep_u64(value,slots);
#endif
}
struct Pair{ M f,r; };
struct Factor {
 int w,h,s,n;
 bool constrained;
 M cells,freebits,left,right,top,bottom;
 Factor(int width,int height,int pitch,bool constrained):
   w(width),h(height),s(pitch),n((h-1)*s+w),constrained(constrained){
  left=0;for(int y=0;y<h;y++)left|=M(1)<<(s*y);
  right=left<<(w-1);top=bits(w);bottom=top<<((h-1)*s);cells=left*top;
  freebits=cells^(constrained?right:0);
 }
 Pair at(M seed,M positions)const{
  M f=scatter(seed,positions);
  if(constrained)f|=reverseN(f&left,n);
  return {f,reverseN(f,n)};
 }
 M band(int k,bool alongX)const{
  M m=alongX?left*bits(std::min(w,k)):(bits((std::min(h,k)-1)*s+w)&cells);
  return (m|reverseN(m,n))&freebits;
 }
};
struct Task{int w,h,b,d; M extent;};
struct Run{
 Grid g;
 Factor u,v;
 bool alongX;
 int k;
 M uo,vo,ui,vi;
 M outer=0,inner=0,tests=0;
 std::set<std::string> hits;
 std::vector<std::pair<int,M>> rim;
 Run(Task t):g(t.w,t.h),u(t.w+1-t.b,t.h+1-t.d,t.w,false),v(t.b,t.d,t.w,true){
  // Choose a near-balanced split. Outer bands at least one cell wide
  // ensure that all tests applied to partial products are final there.
  alongX=g.w>=g.h;
  k=1;
  for(int j=2;j<=std::min(4,(alongX?g.w:g.h)/2);j++){
   int len=num(u.band(j,alongX))+num(v.band(j,alongX));
   if(len<=25 && len+3<=num(u.freebits)+num(v.freebits)) k=j;
  }
  uo=u.band(k,alongX);vo=v.band(k,alongX);ui=u.freebits^uo;vi=v.freebits^vo;
  if(num(ui)+num(vi)>30||num(uo)>28||num(vo)>28)throw std::logic_error("split too large");
  // Correlation at every lag long enough to use only the two band ends.
  for(int dy=0;dy<g.h;dy++)for(int dx=dy?1-g.w:1;dx<g.w;dx++){
   if(alongX ? (std::abs(dx)<g.w-k) : (dy<g.h-k))continue;
   M band=dx>=0?bits(g.w-dx):(g.T^bits(-dx));
   rim.emplace_back(dy*g.w+dx,band*g.L);
  }
 }
 // A must retain two distinct horizontal connections at each cut.
 // B must have at least two unoccupied cells in each row.
 inline bool possible(M a,M b)const{
  if(alongX){
   for(int i=0;i<k-1;i++){
    M h=a&(a>>1);
    if(num((h>>i)&g.L)<2 || num((h>>(g.w-2-i))&g.L)<2)return false;
   }
  }else{
   for(int i=0;i<k;i++)
    if(num((b>>(i*g.w))&g.T)>g.w-2||num((b>>((g.h-1-i)*g.w))&g.T)>g.w-2)return false;
  }
  return true;
 }
 bool rimOK(M a,M b)const{
  if(alongX){
   if(num(a&g.L)<2||num(a&g.R)<2)return false;
  }else if(!g.height(a,b))return false;
  if(!possible(a,b)&&!possible(b,a))return false;
  for(auto [d,mask]:rim)if(num(a&(a>>d)&mask)!=num(b&(b>>d)&mask))return false;
  return true;
 }
 inline void leaf(M a,M b){
  if(a==b||num(a)!=num(b))return;
  if(num(a)<2*g.w||num(a)>(g.w-2)*g.h)return;
  if(num(a&(a>>1)&~g.R)!=num(b&(b>>1)&~g.R))return;
  if(num(a&(a>>g.w))!=num(b&(b>>g.w)))return;
  if(!g.fits(a)||!g.fits(b)||!g.height(a,b)||a==reverseN(b,g.N))return;
  if(!g.contact(a,b))throw std::logic_error("contact invariant");
  if(!g.exact(a,b))return;
  ++tests;
  if(g.robust_off(b)&&g.robust_on(a))hits.insert(g.line(a,b));
  if(g.robust_off(a)&&g.robust_on(b))hits.insert(g.line(b,a));
 }
 std::vector<Pair> reachable(const Factor& f,M m)const{
  std::vector<Pair> entries;
  for(M i=1;i<(M(1)<<num(m));i++){
   Pair p=f.at(i,m);
   // Reversing either whole factor swaps and/or rotates both masks.
   // An equal outer pattern leaves both choices for the interior.
   if(p.f>p.r)continue;
   if(p.f==p.r&&m==f.freebits)continue;
   if(alongX){if(!(p.f&f.left)||!(p.f&f.right))continue;}
   else if(f.constrained){if(!(p.f&(f.top|f.bottom)))continue;} // V may be vertically offset
   else if(!(p.f&f.top)||!(p.f&f.bottom))continue;
   entries.push_back(p);
  }
  return entries;
 }
 void run(){
  auto us=reachable(u,uo),vs=reachable(v,vo);
  const M nv=M(1)<<num(vi),nu=M(1)<<num(ui);
  // The smaller internal space is enumerated first.
  const bool vInside=nv>=nu;
  for(auto a:us)for(auto b:vs){
   ++outer;
   if(!rimOK(mul(a.f,b.f),mul(a.f,b.r)))continue;
   inner+=nu*nv;
   if(vInside){
    for(M i=0;i<nu;i++){
     M f=u.at(i,ui).f|a.f;
     for(M j=0;j<nv;j++){
      auto p=v.at(j,vi);leaf(mul(f,p.f|b.f),mul(f,p.r|b.r));
     }
    }
   }else{
    for(M i=0;i<nv;i++){
     auto q=v.at(i,vi);M f=q.f|b.f,r=q.r|b.r;
     for(M j=0;j<nu;j++){
      M p=scatter(j,ui)|a.f;leaf(mul(p,f),mul(p,r));
     }
    }
   }
  }
 }
};
std::mutex lockOutput;
int main(int argc,char**argv){
 if(argc<4)return 2;
 int lo=std::atoi(argv[1]),hi=std::atoi(argv[2]),nj=std::atoi(argv[3]);
 int which=argc>4?std::atoi(argv[4]):0;
 if(lo<1||lo>hi||hi>59||nj<1||nj>64)return 2;
 std::vector<Task> jobs;
 for(int w=4;w<=hi/3;w++)if(!which||w==which)
  for(int h=3;w*h<=hi;h++)if(w*h>=lo&&(w-2)*h>=2*w)
   for(int b=3;b<w;b++)for(int d=2;d<h;d++)
    jobs.push_back({w,h,b,d,M(1)<<((w+1-b)*(h+1-d)+(b-1)*d)});
 std::sort(jobs.begin(),jobs.end(),[](const Task& l,const Task& r){return l.extent>r.extent;});
 std::atomic<std::size_t> at{0};std::vector<std::thread> pool;
 const auto started=std::chrono::steady_clock::now();
 for(int j=0;j<nj;j++)pool.emplace_back([&](){
  while(true){
   auto ix=at.fetch_add(1);if(ix>=jobs.size())break;
   auto t=jobs[ix]; Run r(t);r.run();std::lock_guard<std::mutex> guard(lockOutput);
   printf("box %d %d %d %d %c %d %llu %llu %llu %zu\n",t.w,t.h,t.b,t.d,r.alongX?'x':'y',r.k,
     (unsigned long long)r.outer,(unsigned long long)r.inner,(unsigned long long)r.tests,r.hits.size());
   for(const auto& s:r.hits)printf("witness %s\n",s.c_str());
   fflush(stdout);
  }
 });
 for(auto& p:pool)p.join();
 auto dur=std::chrono::duration<double>(std::chrono::steady_clock::now()-started);
 fprintf(stderr,"completed %zu jobs in %.3f s\n",jobs.size(),dur.count());
}
