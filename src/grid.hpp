#pragma once
#include <algorithm>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <string>
#include <vector>
#include <utility>
#include <mutex>
namespace twins {
using M=std::uint64_t;
inline int num(M z){return std::popcount(z);}
inline M bits(int n){return (M(1)<<n)-1;}
inline M reverseN(M x,int n){
#ifdef __clang__
 return __builtin_bitreverse64(x)>>(64-n);
#else
 M t=0;for(int i=0;i<n;i++){t=(t<<1)|(x&1);x>>=1;}return t;
#endif
}
inline std::string repr(M m,int n){
 std::string z;for(int i=0;i<n;i++)z+=((m>>i)&1)?'#':'.';return z;
}
struct Grid{
 int w,h,N;
 M all,T,D,L,R,sides;
 std::vector<std::pair<int,M>> shifts;
 Grid(int width,int height):w(width),h(height),N(w*h){
  if(w<2||h<2||N>=64)throw std::invalid_argument("board out of range");
  all=bits(N);T=bits(w);D=T<<(N-w);L=all/T;R=L<<(w-1);sides=L|R;
  // Displacements with dy>0 or (dy=0 and dx>0). Restrict the starting columns.
  for(int dy=0;dy<h;dy++)for(int dx=(dy?1-w:1);dx<w;dx++){
   int d=dy*w+dx;
   M band=dx>=0?bits(w-dx):(T^bits(-dx));
   shifts.emplace_back(d,L*band);
  }
 }
 M ext(M x)const{return x|((x&~R)<<1)|((x&~L)>>1)|(x<<w)|(x>>w);}
 M flood(M x,M side)const{
  M p=x&side;
  while(true){M q=x&ext(p);if(q==p)return p;p=q;}
 }
 bool robust_off(M m)const{
  M l=flood(m,L);
  if(l&R)return false;
  M r=flood(m,R);
  // A new cell can attach to a component, or directly to an electrode.
  return !(all&(L|ext(l))&(R|ext(r)));
 }
 bool robust_on(M m)const{
  M active=flood(m,L);
  if(!(active&R))return false;
  for(M u=active;u;u&=u-1)if(!(flood(m^(u&-u),L)&R))return false;
  return true;
 }
 bool exact(M a,M b)const{
  if(num(a)!=num(b))return false;
  for(auto [d,mask]:shifts)if(num(mask&a&(a>>d))!=num(mask&b&(b>>d)))return false;
  return true;
 }
 bool contact(M a,M b)const{return !((a^b)&sides);}
 // Either orientation for B is possible after taking the full reciprocal.
 bool compatible(M a,M b)const{return contact(a,b)||contact(a,reverseN(b,N));}
 bool fits(M a)const{return num(a&L)>=2&&num(a&R)>=2;}
 bool height(M a,M b)const{return ((a|b)&T)&&((a|b)&D);}
 bool validOrdered(M a,M b)const{
  return fits(a)&&fits(b)&&height(a,b)&&contact(a,b)&&exact(a,b)&&robust_on(a)&&robust_off(b);
 }
 std::string line(M a,M b)const{
  if(!contact(a,b))b=reverseN(b,N);
  if(!validOrdered(a,b))throw std::logic_error("invalid witness");
  return std::to_string(w)+" "+std::to_string(h)+" "+std::to_string(num(a))+" "+repr(a,N)+" "+repr(b,N);
 }
};
} // namespace twins
