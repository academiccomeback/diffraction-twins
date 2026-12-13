// Sparse-edit cross comparisons for the exceptional atlas cases.
// Use unsigned arithmetic mod 2^64 only to filter, then check every displacement.
// Input per line: case-id width height depth on off radius
// Output per case: "return id hexA hexB" then "checked id radius n_each hits".
// The 7-bit digits of each hex code are one plus a zero-based position.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using W=uint64_t;
struct Term{W a,b;};
struct Item{W key,code;};
W inverse(W a){
 W z=1;
 for(int i=0;i<6;i++)z*=2-a*z;
 if(a*z!=1)throw runtime_error("not invertible");
 return z;
}
W power(W a,int n){
 W q=1;for(;n;n>>=1,a*=a)if(n&1)q*=a;
 return q;
}
// An invertible finalization of a 64-bit word. Only bucket balance matters.
W mix(W x){
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;
 return x^(x>>31);
}

struct Updates{
 vector<Term> delta;
 W a=0,b=0;
 Updates(const string& s,const vector<Term>& weight){
  for(size_t j=0;j<s.size();j++){
   auto [p,q]=weight[j];
   if(s[j]=='#'){a+=p;b+=q;p=-p;q=-q;}
   delta.push_back({p,q});
  }
 }
 template<class F>void visit(unsigned start,W p,W q,W code,int left,F& f)const{
  f(mix(p*q),code);
  if(left==0)return;
  for(unsigned j=start;j<delta.size();j++)
   visit(j+1,p+delta[j].a,q+delta[j].b,(code<<7)|(j+1),left-1,f);
 }
 template<class F>void all(int radius,F f)const{visit(0,a,b,0,radius,f);}
};

int main(){
 int id,w,h,d,r;
 string a,b;
 while(cin>>id>>w>>h>>d>>a>>b>>r){
  if(w<1||h<1||d<1||w>72||h>72||d>72||w*h*d>72||r<0||r>7||
    a.size()!=size_t(w*h*d)||a.size()!=b.size())return 2;
  int n=w*h*d;
  vector<Term> base;
  vector<int> lag;
  for(int j=0;j<n;j++){
   int x=j%w,y=(j/w)%h,z=j/(w*h);
   W v=power(0x2767fd6a32dfb1a5ULL,x)*power(0xd90e4260db15c683ULL,y)*power(0xdaf3b27863987d99ULL,z);
   base.push_back({v,inverse(v)});
   lag.push_back(x+(2*w-1)*(y+(2*h-1)*z));
  }
  auto signature=[&](string s,W code){
   for(;code;code>>=7){int j=int(code&127)-1;s[j]=s[j]=='#'?'.':'#';}
   vector<int> hist(1+2*lag.back());
   for(int i=0;i<n;i++)if(s[i]=='#')
    for(int j=0;j<n;j++)if(s[j]=='#')hist[lag.back()+lag[i]-lag[j]]++;
   return hist;
  };
  W nn=1,bin=1;
  for(int i=1;i<=r;i++){bin=bin*(n-i+1)/i;nn+=bin;}
  Updates m(a,base),t(b,base);
  // Working memory remains bounded even at 72 choose 7.
  unsigned slices=1;
  while(nn/slices>83000000)slices*=2;
  W total=0,hits=0,probes=0;
  for(unsigned z=0;z<slices;z++){
   W cap=1;while(cap<nn/slices/3)cap*=2;
   auto bucket=[&](W k){return (k/slices)&(cap-1);};
   vector<uint32_t> end(cap+1);
   m.all(r,[&](W k,W){if(k%slices==z)++end[bucket(k)+1];});
   for(size_t j=1;j<=cap;j++)end[j]+=end[j-1];
   vector<Item> data(end.back());
   m.all(r,[&](W k,W c){if(k%slices==z)data[end[bucket(k)]++]={k,c};});
   total+=data.size();
   t.all(r,[&](W k,W c){
    if(k%slices!=z)return;
    ++probes;
    W j=bucket(k);
    for(uint32_t i=j?end[j-1]:0;i<end[j];i++){
     const auto& p=data[i];
     if(p.key!=k||!(p.code||c))continue;
     if(signature(a,p.code)==signature(b,c)){
      ++hits;
      printf("return %d %llx %llx\n",id,(unsigned long long)p.code,(unsigned long long)c);
     }
    }
   });
  }
  if(total!=nn||probes!=nn)return 3;
  printf("checked %d %d %llu %llu\n",id,r,(unsigned long long)nn,(unsigned long long)hits);
  fflush(stdout);
 }
}
