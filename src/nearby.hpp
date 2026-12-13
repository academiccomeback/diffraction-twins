// Inserted into the sections enumerator only with -DNEARBY.
// Compare a tight circuit to every placement in each of two original boxes.
// The templates are the representatives in results/atlas.json (1-based).
struct Placement{
 int id,originalCount,index;
 Mask a,b;
};
struct Nearby{
 vector<Placement> choices;
 int best[2]={73,73};
 string witness[2];
 uint64_t count=0;
 Nearby(Triple n){
  auto add=[&](int id,int H,int D,array<int,12> A,array<int,12> B){
   int f=id==82?0:1;
   for(int swap=0;swap<2;swap++){
    int hh=swap?D:H,dd=swap?H:D;
    for(int y0=0;y0+n[1]<=hh;y0++)for(int z0=0;z0+n[2]<=dd;z0++)for(int flip=0;flip<8;flip++){
     Mask a=0,b=0;
     each(n,[&](Triple p){
      int j=place(n,p);
      for(int i=0;i<3;i++)if(flip&(1<<i))p[i]=n[i]-1-p[i];
      p[1]+=y0;p[2]+=z0;
      if(swap)std::swap(p[1],p[2]);
      int line=p[1]+H*p[2];
      if((A[line]>>p[0])&1)a|=one(j);
      if((B[line]>>p[0])&1)b|=one(j);
     });
     choices.push_back({id,id==82?30:35,f,a,b});
    }
   }
  };
  add(82,4,3,{14,49,14,0,6,27,27,6,0,14,49,14},
              {28,35,28,0,12,27,27,12,0,28,35,28});
  add(146,6,2,{14,49,14,49,14,0,6,27,27,27,27,6},
               {28,35,28,35,28,0,12,27,27,27,27,12});
 }
 template<class Fn>void consider(Mask p,Mask q,Fn describe){
  ++count;
  int mass=weight(p);
  for(size_t j=0;j<choices.size();j++){
   auto t=choices[j];
   int f=t.index;
   int e=mass+t.originalCount-2*weight(t.a&p);
   if(e>=best[f])continue;
   int r=max(e,mass+t.originalCount-2*weight(t.b&q));
   if(r==0||r>=best[f])continue;
   best[f]=r;
   witness[f]=to_string(t.id)+" "+to_string(r)+" "+to_string(j)+" "+describe();
  }
 }
};
