// Independent second-engine shortcut for depth two. There is no line
// quotient or serialized section catalogue. Split by the actual layers,
// test equality of all in-plane lags, pair contact-compatible layers, and
// test the outer z lag before a full ordered-difference and per-site check.
// Called only for the shapes explicitly selected in pairedJob below.
#include <map>
using W64=uint64_t;
inline bool pairedJob(P n,P v){
 if(n[2]!=2)return false;
 // Three widest branches of the end-band recursion
 return (n==P{6,6,2}&&(v==P{3,2,1}||v==P{5,5,2}))||
        (n==P{7,5,2}&&v==P{6,4,2});
}
struct Paired:Test {
 struct Face{W64 a,b,at,bt,ai,bi;};
 struct Lag{int d;W64 valid;};
 P common,q;
 bool swap;
 int L;
 W64 wires,mask;
 W64 plus[36]{},minus[36]{};
 vector<Lag> lags;
 uint64_t examined=0,joined=0;
 Paired(P n,P v):Test(n),swap(v[2]==2),L(n[0]*n[1]),wires(start[0]|finish[0]),mask((W64(1)<<L)-1){
  P u=n;
  for(int j=0;j<3;j++)u[j]-=v[j]-1;
  common=swap?u:v;
  q=swap?v:u;q[2]=1;
  if(vol(q)>25||vol(common)>12||L>36)throw logic_error("paired shape");
  wires&=mask;
  for(int dy=0;dy<n[1];dy++)for(int dx=dy?1-n[0]:1;dx<n[0];dx++){
   W64 from=0;
   for(int i=0;i<L;i++){
    int x=i%n[0]+dx,y=i/n[0]+dy;
    if(x>=0&&x<n[0]&&y>=0&&y<n[1])from|=W64(1)<<i;
   }
   lags.push_back({dx+n[0]*dy,from});
  }
  // Evaluate a cross-layer product in Z/(2^64). Equal full signed
  // histograms imply equality here. An accidental tie only adds work.
  W64 r=0x7f8299b14d3724abULL,s=1;
  for(int j=0;j<6;j++)s*=2-r*s;
  if(r*s!=1)throw logic_error("inverse");
  plus[0]=minus[0]=1;
  for(int i=1;i<L;i++){plus[i]=plus[i-1]*r;minus[i]=minus[i-1]*s;}
 }
 static W64 test(W64 word,const W64* f){
  W64 r=0;for(;word;word&=word-1)r+=f[std::countr_zero(word)];return r;
 }
 W64 turn2(W64 t)const{
  W64 result=0;
  for(;t;t&=t-1)result|=W64(1)<<(L-1-std::countr_zero(t));
  return result;
 }
 bool plane(W64 a,W64 b)const{
  if(std::popcount(a)!=std::popcount(b))return false;
  for(auto k:lags)if(std::popcount(k.valid&a&(a>>k.d))!=std::popcount(k.valid&b&(b>>k.d)))return false;
  return true;
 }
 void run(){
  vector<int> shift,centers;
  visit(q,[&](P p){shift.push_back(id(p));});
  visit(common,[&](P p){centers.push_back(id(p));});
  for(unsigned mode=1;mode<(1u<<centers.size());mode++){
   W64 f=0,r=0;
   for(size_t i=0;i<centers.size();i++)if(mode>>i&1){
    f|=W64(1)<<centers[i];r|=W64(1)<<centers[centers.size()-1-i];
   }
   // Reversing the common factor swaps outputs, possibly inverting both.
   if(f>=r)continue;
   if(!(f&W64(start[0]))||!(r&W64(start[0])))continue;
   if(swap&&(!(f&W64(start[1]))||!(r&W64(start[1]))))continue;
   if(!swap&&((f^r)&W64(start[0])))continue;
   map<pair<W64,W64>,vector<Face>> table;
   W64 a=0,b=0;
   for(unsigned j=0;j<(1u<<shift.size());j++){
    if(j){int t=shift[std::countr_zero(j)];a^=f<<t;b^=r<<t;}
    ++examined;
    if(!plane(a,b))continue;
    W64 z=swap?turn2(b):b;
    if(!swap&&((a^z)&wires))continue;
    auto key=swap?make_pair(a&wires,z&wires):make_pair(W64(0),W64(0));
    table[key].push_back({a,z,test(a,plus),test(z,plus),test(a,minus),test(z,minus)});
   }
   for(const auto& [key,g]:table){
    auto t=table.find({key.second,key.first});
    if(t==table.end())continue;
    for(const auto& x:g)for(const auto& y:t->second){
     if(swap?x.ai*y.at!=y.bi*x.bt:x.ai*y.at!=x.bi*y.bt)continue;
     ++joined;
     I p=x.a|(I(y.a)<<L);
     I h=swap?(y.b|(I(x.b)<<L)):(x.b|(I(y.b)<<L));
     check(p,h);
    }
   }
  }
 }
};
