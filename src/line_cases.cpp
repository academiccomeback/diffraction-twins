// Exact search for the cases having a univariate integer factor.
// Usage: line_cases [board area upper bound, at most 59] [lower bound]
#include "grid.hpp"
#include <map>
#include <numeric>
#include <cstdlib>
#include <iostream>
using namespace twins;
using Word=std::uint32_t;
using Pair=std::pair<Word,Word>;
using Groups=std::map<Pair,std::vector<Pair>>;
Groups groups(int length){
 // The binary integer x evaluates the line polynomial at 2. Equality of
 // reduced ratios at 2 is necessary only. No converse is used.
 std::map<M,std::vector<Word>> bins;
 for(Word x=1;x<(1u<<length);++x){
  M code=std::bit_width(x);
  for(int k=0;k<length;k++)code=code*31+num(x&(x>>k));
  bins[code].push_back(x);
 }
 Groups g;
 for(auto& [key,bin]:bins)for(auto x:bin)for(auto y:bin)
  if(x!=y && std::bit_width(x)==std::bit_width(y)){
   int d=std::gcd(x,y);
   g[{x/d,y/d}].emplace_back(x,y);
  }
 return g;
}
struct Lines{
 Grid grid; bool bycols;
 int length,n;
 std::vector<std::pair<M,M>> allowed;
 M tested=0,leaves=0;
 std::vector<std::string> hits;
 Lines(int w,int h,bool cols):grid(w,h),bycols(cols),length(cols?h:w),n(cols?w:h){}
 M expand(Word l)const{
  if(!bycols)return l;
  M out=0;for(int y=0;y<length;y++)if((l>>y)&1)out|=M(1)<<(y*grid.w);
  return out;
 }
 void dfs(int i,M a,M b,M last){
  if(i==n){
   ++leaves;
   M rot=reverseN(b,grid.N);
   bool paired=grid.contact(a,b)&&grid.height(a,b);
   bool rotated=grid.contact(a,rot)&&grid.height(a,rot);
   if(grid.fits(a)&&grid.fits(b)&&(paired||rotated)&&grid.exact(a,b)){
    ++tested;
    if(grid.robust_off(b)&&grid.robust_on(a)){
     if(paired)hits.push_back(grid.line(a,b));
     if(rotated&&b!=rot)hits.push_back(grid.line(a,rot));
    }
   }
   return;
  }
  for(auto [x,y]:allowed){
   if(!x&&i==0)continue; // simultaneous up/down reflection permits first line nonempty
   if(bycols&&i&&num(x&last)<2)continue;
   int z=bycols?i:i*grid.w;
   dfs(i+1,a|(x<<z),b|(y<<z),x);
  }
 }
 void run(const Groups& g){
  for(auto const& [key,v]:g){
   allowed.clear();
   for(auto [x,y]:v){
    if(bycols?num(x)<2:num(y)>length-2)continue;
    allowed.emplace_back(expand(x),expand(y));
   }
   if(allowed.empty())continue;
   if(!bycols)allowed.emplace_back(0,0);
   dfs(0,0,0,0);
  }
  printf("lines %d %d %s %llu %llu %zu\n",grid.w,grid.h,bycols?"col":"row",
    (unsigned long long)leaves,(unsigned long long)tested,hits.size());
  for(auto& s:hits)std::cout<<"witness "<<s<<'\n';
  fflush(stdout);
 }
};
int main(int argc,char** argv){
 int hi=argc>1?std::atoi(argv[1]):55, lo=argc>2?std::atoi(argv[2]):1;
 if(hi>59||hi<lo)return 2;
 for(int l=4;l<=hi/3;l++){
  auto g=groups(l);
  for(int n=3;n*l<=hi;n++)if(n*l>=lo){
   if(l*2<=(l-2)*n)Lines(l,n,false).run(g);
   if(n>=4&&n*2<=(n-2)*l)Lines(n,l,true).run(g);
  }
 }
}
