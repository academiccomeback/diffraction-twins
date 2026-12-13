// Independent strip search over symbols, without polynomial factorization.
// For 1 <= g <= G, look for a 3-row design of width <= 7*g + extra.
// At extra=4 a hit improves on the construction. 5 includes equality.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
#include <atomic>
#include <thread>
#include <mutex>
#include <string>
using namespace std;
using Code=int64_t;
using Hist=array<int,8>;
constexpr int MAXW=164;
struct Choice{int l,r;};
struct Profile{int w,g; Hist a,b;};
using Lookup=unordered_map<Code,vector<Choice>>;
Code sig[32][32];Lookup table[4][4];
int edge(int a){return a*8+2+(a&1)+((a&2)<<1);}
void prepare(){
 for(int u=0;u<32;u++)for(int v=0;v<32;v++){
  // A is encoded in the two high bits, its middle is always occupied.
  int a=edge(u>>3)&7,b=u&7,c=edge(v>>3)&7,d=v&7;
  Code f=0;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++){
   int n=((a>>i)&(c>>j)&1)-((b>>i)&(d>>j)&1);
   f+=n*(Code(1)<<(12*(j-i+2)));
  }
  sig[u][v]=f;
 }
 for(int u=0;u<4;u++)for(int v=0;v<4;v++)
  for(int x=0;x<32;x++)for(int y=0;y<32;y++)
   table[u][v][sig[edge(u)][y]+sig[x][edge(v)]].push_back({x,y});
}
vector<Profile> profiles(int w,int g){
 vector<Profile> ans;
 for(int e=g;e<=w/2;e++)for(int a=1;a<w;a++){
  int ac=e*(w-e);
  if(ac%a)continue;
  int c=ac/a,d=a+c;
  if(d>w-2*g)continue;
  for(int k=0;k<=min({e-g,d/2,a-g,c-g});k++){
   int r=w-d-2*g;
   for(int j=max(0,e-g-k-(d-2*k));j<=min(r,e-g-k);j++){
    int n6=e-g-k-j;
    Hist top={w-d+g+k,a-g-k,c-g-k,g+k};
    Hist bottom={g,r-j,k,d-2*k-n6,j,g,n6,k};
    ans.push_back({w,g,top,bottom});
   }
  }
 }
 return ans;
}
struct Run{
 int w,g;
 int z[MAXW]{};
 uint64_t nodes=0,leaves=0,hits=0;
 string first;
 Lookup const* dict=nullptr;
 Run(int w,int g):w(w),g(g){}
 bool validFinal(){
  // Lags not involving a newly installed pair of columns are checked here.
  for(int d=0;d<w;d++){
   Code r=0;
   for(int j=0;j<w-d;j++)r+=sig[z[j]][z[j+d]];
   if(r)return false;
  }
  return true;
 }
 string pattern()const{
  string r;
  for(bool on:{true,false}){
   for(int y=0;y<3;y++)for(int j=0;j<w;j++){
    int m=on?edge(z[j]>>3):z[j];
    r+=((m>>y)&1)?'#':'.';
   }
   if(on)r+=' ';
  }
  return r;
 }
 void dfs(int t,Hist& a,Hist& b){
  ++nodes;
  int s=w-1-t;
  if(t>s){
   ++leaves;
   if(validFinal()){if(!hits)first=pattern();hits++;}
   return;
  }
  Code need=0;
  for(int j=1;j<t;j++)need-=sig[z[j]][z[s+j]];
  auto it=dict->find(need);if(it==dict->end())return;
  for(auto [u,v]:it->second){
   if(t==s&&u!=v)continue;
   if(!a[u>>3]||!b[u&7])continue;
   if(t!=s&&(a[v>>3]<=((u>>3)==(v>>3))||b[v&7]<=((u&7)==(v&7))))continue;
   z[t]=u;z[s]=v;a[u>>3]--;b[u&7]--;
   if(t!=s){a[v>>3]--;b[v&7]--;}
   dfs(t+1,a,b);
   if(t!=s){a[v>>3]++;b[v&7]++;}
   a[u>>3]++;b[u&7]++;
  }
 }
 void solve(Profile p){
  for(int i=0;i<4;i++)for(int j=0;j<4;j++){
   int u=edge(i),v=edge(j);
   if(!p.a[i]||!p.b[u&7]||p.a[j]<=(i==j)||p.b[v&7]<=(i==j))continue;
   Hist a=p.a,b=p.b;
   a[i]--;a[j]--;b[u&7]--;b[v&7]--;
   z[0]=u;z[w-1]=v;
   dict=&table[i][j];dfs(1,a,b);
  }
 }
};
int main(int argc,char**argv){
 if(argc<4)return 2;
 int high=atoi(argv[1]),extra=atoi(argv[2]),threads=atoi(argv[3]),low=argc>4?atoi(argv[4]):1;
 if(high<low||low<1||high>22||extra>6||extra<0||threads<1||threads>32)return 2;
 prepare();
 vector<pair<int,int>> jobs;
 for(int g=low;g<=high;g++)for(int w=6*g+1;w<=7*g+extra;w++)jobs.emplace_back(w,g);
 atomic<size_t> next{0};mutex output;
 auto begin=chrono::steady_clock::now();vector<thread> pool;
 for(int j=0;j<threads;j++)pool.emplace_back([&](){
  while(true){
   size_t i=next++;if(i>=jobs.size())return;
   auto [w,g]=jobs[i];Run run(w,g);auto ps=profiles(w,g);
   for(auto p:ps)run.solve(p);
   lock_guard<mutex> lock(output);
   printf("rowcheck %d %d %zu %llu %llu %llu\n",w,g,ps.size(),(unsigned long long)run.nodes,
    (unsigned long long)run.leaves,(unsigned long long)run.hits);
   if(run.hits)printf("example %d %d %s\n",w,g,run.first.c_str());
   fflush(stdout);
  }
 });
 for(auto& x:pool)x.join();
 fprintf(stderr,"checked %zu jobs in %.3f s\n",jobs.size(),chrono::duration<double>(chrono::steady_clock::now()-begin).count());
}
