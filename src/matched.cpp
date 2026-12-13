// First return with matched contacts. Each job fixes *the same* contact
// changes on both sources, then searches every interior subset separately.
// The key is a necessary condition only. src/matched.py verifies all survivors.
#include <algorithm>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using W=uint64_t;
W invword(W x){
 W z=1;for(int i=0;i<6;i++)z*=2-x*z;
 if(x*z!=1)throw runtime_error("inverse");
 return z;
}
W hashkey(W x){
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;
 return x^(x>>31);
}
struct Change {W up,down;};
struct Hit {W key,code;};
struct Board{
 Change start{};
 vector<Change> contact,core;
 Board(int w,int h,int d,string s){
  W a=1;
  for(int i=0;i<w*h*d;i++){
   int x=i%w,y=i/w%h,z=i/(w*h);
   if(x==0&&i)for(int j=0;j<w-1+(y==0?(2*w-1)*(h-1):0);j++)a*=0xb408f12d45a983a5ULL;
   W b=invword(a);
   bool set=s[i]=='#';
   if(set){start.up+=a;start.down+=b;}
   (x==0||x==w-1?contact:core).push_back(set?Change{-a,-b}:Change{a,b});
   a*=0xb408f12d45a983a5ULL;
   (void)z;
  }
 }
 template<class F>
 void visit(size_t i,int left,W a,W b,W code,F& f)const{
  f(hashkey(a*b),code);
  if(left>0)for(size_t j=i;j<core.size();j++)
   visit(j+1,left-1,a+core[j].up,b+core[j].down,code|(W(1)<<j),f);
 }
 template<class F>void all(W flip,int r,F fn)const{
  W a=start.up,b=start.down;
  for(W t=flip;t;t&=t-1){
   const auto& q=contact[countr_zero(t)];
   a+=q.up;b+=q.down;
  }
  visit(0,r,a,b,0,fn);
 }
};
void split(vector<W>& out,int i,int m,int left,W mask){
 if(!left){out.push_back(mask);return;}
 for(int j=i;j<=m-left;j++)split(out,j+1,m,left-1,mask|(W(1)<<j));
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 int threads=atoi(argv[1]);
 if(threads<1||threads>16)return 2;
 int id,w,h,d,r;
 string a,b;
 while(cin>>id>>w>>h>>d>>a>>b>>r){
  if(w!=6||h<1||h>12||d<1||d>12||w*h*d!=72||r>8||r<1||a.size()!=72||b.size()!=72)return 2;
  for(int i=0;i<72;i++)if((i%w==0||i%w==w-1)&&a[i]!=b[i])return 3;
  Board A(w,h,d,a),B(w,h,d,b);
  mutex write;
  for(int c=0;c<=r;c++){
   vector<W> todo;split(todo,0,int(A.contact.size()),c,0);
   int m=int(A.core.size()),left=r-c;
   W ball=1,term=1;
   for(int j=1;j<=left;j++){term=term*(m-j+1)/j;ball+=term;}
   W cap=1;while(cap<ball/3)cap*=2;
   atomic<size_t> cursor{0};atomic<W> hits{0};vector<thread> pool;
   int team=min(int(todo.size()),threads);
   for(int p=0;p<team;p++)pool.emplace_back([&](){
    vector<uint32_t> ptr(cap+1);
    vector<Hit> table(ball);
    for(;;){
     auto pos=cursor.fetch_add(1);
     if(pos>=todo.size())break;
     W flip=todo[pos];
     fill(ptr.begin(),ptr.end(),0);
     A.all(flip,left,[&](W k,W){++ptr[(k&(cap-1))+1];});
     for(size_t j=1;j<=cap;j++)ptr[j]+=ptr[j-1];
     if(ptr.back()!=ball)throw runtime_error("wrong size A");
     A.all(flip,left,[&](W k,W code){table[ptr[k&(cap-1)]++]={k,code};});
     W probes=0;
     B.all(flip,left,[&](W k,W code){
      ++probes;
      W j=k&(cap-1);
      for(uint32_t q=j?ptr[j-1]:0;q<ptr[j];q++){
       auto e=table[q];
       if(e.key!=k||!(flip||e.code||code))continue;
       lock_guard<mutex> group(write);
       ++hits;
       printf("match %d %llx %llx %llx\n",id,(unsigned long long)flip,
         (unsigned long long)e.code,(unsigned long long)code);
      }
     });
     if(probes!=ball)throw runtime_error("wrong size B");
    }
   });
   for(auto& t:pool)t.join();
   printf("group %d %d %d %zu %llu %llu\n",id,r,c,todo.size(),(unsigned long long)ball,
     (unsigned long long)hits.load());
   fflush(stdout);
  }
 }
}
