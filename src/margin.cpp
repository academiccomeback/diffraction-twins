// Exact RMS separation of all edited 6 x 9 objects across both templates.
// The squared distance is the sum of squared differences of all 187 lag counts.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using Word=uint64_t;
struct Object{
 array<int16_t,96> h{};
 Word edits;
 int side,cost;
 Object(int a,Word m,Word e):edits(e),side(a),cost(popcount(e)){
  m^=e;
  int j=0;
  for(int dy=0;dy<9;dy++)for(int dx=dy?-5:0;dx<6;dx++){
   Word rows=0;
   for(int x=0;x<6;x++)if(x+dx>=0&&x+dx<6)rows|=Word(1)<<x;
   Word ok=rows*(((Word(1)<<54)-1)/63);
   h[j++]=int16_t(popcount(m&(m>>(dx+6*dy))&ok));
  }
  if(j!=94)throw 1;
 }
};
struct Best{
 int sq=1000000000;
 Word count=0,a=0,b=0;
 int side1=0,side2=0;
 void update(int v,const Object& x,const Object& y){
  if(v<sq){sq=v;count=0;a=x.edits;b=y.edits;side1=x.side;side2=y.side;}
  if(v==sq)++count;
 }
};
void visit(vector<Object>& table,int a,Word mask,int next,Word edits,int depth){
 table.emplace_back(a,mask,edits);
 if(depth)for(int i=next;i<54;i++)visit(table,a,mask,i+1,edits|(Word(1)<<i),depth-1);
}
int main(){
 array<array<int,9>,2> row={{{63,12,63,12,21,34,17,34,17},{51,0,51,0,29,46,29,46,21}}};
 vector<Object> table;
 for(int a=0;a<2;a++){
  Word m=0;for(int j=0;j<9;j++)m|=Word(row[a][j])<<(6*j);
  visit(table,a,m,0,0,3);
 }
 if(table.size()!=52580)return 1;
 Best best[3][4];
 Word pairs=0;
 for(size_t i=0;i<table.size();i++){
  const Object& x=table[i];
  for(size_t j=0;j<i;j++){
   const Object& y=table[j];
   int cost=max(x.cost,y.cost);
   if(cost==0)continue; // pristine pair
   ++pairs;
   int key=x.side==y.side?x.side:2;
   int cutoff=0;
   for(int r=cost;r<=3;r++)cutoff=max(cutoff,best[key][r].sq);
   int diff=x.h[0]-y.h[0],dist=-diff*diff;
   for(int t=0;t<96;t+=16){
    int partial=0;
    for(int u=t;u<t+16;u++){
     int e=x.h[u]-y.h[u];partial+=e*e;
    }
    dist+=partial*2;
    if(dist>cutoff)break;
   }
   for(int r=cost;r<=3;r++)best[key][r].update(dist,x,y);
  }
 }
 printf("pairs %llu\n",(unsigned long long)pairs);
 for(int r=1;r<=3;r++)for(int g=0;g<3;g++){
  const auto& b=best[g][r];
  printf("gap %d %d %d %llu %d %llx %d %llx\n",r,g,b.sq,(unsigned long long)b.count,
      b.side1,(unsigned long long)b.a,b.side2,(unsigned long long)b.b);
 }
}
