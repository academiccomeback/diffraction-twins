// Search for an uninterrupted conducting row opposite an empty column.
// Univariate factors cannot qualify (see paper). No one-flip condition here.
#include "grid.hpp"
#include <vector>
#include <algorithm>
#include <set>
#include <iostream>
using namespace twins;
struct F{M a,r;};
std::vector<F> patterns(int w,int h,int s,bool v){
 M L=0;
 for(int i=0;i<h;i++)L|=M(1)<<(s*i);
 M R=L<<(w-1),T=bits(w),D=T<<((h-1)*s);
 int n=(h-1)*s+w;
 std::vector<F> out;
 M p=0,generator=L*bits(w-int(v));
 if(num(generator)>28)throw std::logic_error("too many");
 std::vector<int> indices;
 for(M u=generator;u;u&=u-1)indices.push_back(std::countr_zero(u));
 for(M i=1;i<(M(1)<<indices.size());i++){
  p^=M(1)<<indices[std::countr_zero(i)];
  M a=p;
  if(v)a|=reverseN(p&L,n);
  M b=reverseN(a,n);
  if(a>=b||!(a&L)||!(a&R))continue;
  if(v? !((a|b)&T) : (!(a&T)||!(a&D)))continue;
  out.push_back({a,b});
 }
 return out;
}
inline M product(M a,M b){M c=0;for(;a;a&=a-1)c^=b<<std::countr_zero(a);return c;}
int main(){
 for(int size=12;size<=36;size++)
 for(int w=4;w<=size/3;w++)if(!(size%w)){
  int h=size/w;Grid g(w,h);
  std::set<std::string> ans;
  auto row=[&](M a){
   for(int j=0;j<h;j++)if(((a>>(j*w))&g.T)==g.T)return true;
   return false;
  };
  auto gap=[&](M a){
   for(int i=1;i<w-1;i++)if(!((a>>i)&g.L))return true;
   return false;
  };
  M tested=0;
  for(int b=3;b<w;b++)for(int d=2;d<h;d++){
   auto u=patterns(w+1-b,h+1-d,w,false),v=patterns(b,d,w,true);
   tested+=u.size()*v.size();
   for(auto p:u)for(auto q:v){
    M a=product(p.a,q.a),c=product(p.a,q.r);
    if(!row(a)){if(!row(c))continue;std::swap(a,c);}
    if(!gap(c)||!g.contact(a,c)||!g.height(a,c)||!g.exact(a,c))continue;
    ans.insert("strip "+std::to_string(w)+" "+std::to_string(h)+" "+std::to_string(num(a))+" "+repr(a,size)+" "+repr(c,size));
   }
  }
  std::cout<<"checked "<<w<<" "<<h<<" "<<tested<<" "<<ans.size()<<"\n";
  for(const auto& s:ans)std::cout<<s<<"\n";
 }
}
