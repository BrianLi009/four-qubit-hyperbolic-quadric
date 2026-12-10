// Level 2: for each level-1 rep (positions 0..30), position 31 = 0, Gray code over positions 32..62 (no pruning);
// write every full carrier with n <= 92 (n = nH + violated non-H lines). Usage: level2 worker nworkers
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
int nl, la[400], lb[400], lc[400], ls[400];
int main(int argc,char**argv){ int W=atoi(argv[1]), NW=atoi(argv[2]);
  FILE*f=fopen("s0b.txt","r"); fscanf(f,"%d",&nl); for(int i=0;i<nl;i++) fscanf(f,"%d %d %d %d",&la[i],&lb[i],&lc[i],&ls[i]); fclose(f);
  int out[300], no=0; for(int i=0;i<nl;i++) if(lc[i]>=31) out[no++]=i;   // non-H lines (exactly one point in H)
  uint64_t pm[63][4]; memset(pm,0,sizeof pm);
  for(int k=0;k<no;k++){int i=out[k]; int pts[3]={la[i],lb[i],lc[i]}; for(int t=0;t<3;t++) if(pts[t]>=31) pm[pts[t]][k>>6]|=1ULL<<(k&63);}
  FILE*r=fopen("level1_reps.txt","r"); uint64_t rep; int nh, sz, idx=0; char fn[64]; sprintf(fn,"level2_%d.bin",W); FILE*o=fopen(fn,"wb");
  while(fscanf(r,"%llu %d %d",(unsigned long long*)&rep,&nh,&sz)==3){ if(idx++%NW!=W) continue;
    uint64_t st[4]={0,0,0,0}; uint64_t y=rep;   // all off-H points 0 initially
    for(int k=0;k<no;k++){int i=out[k]; if((((y>>la[i])^(y>>lb[i])^(y>>lc[i]))&1)!=ls[i]) st[k>>6]|=1ULL<<(k&63);}
    long cnt=0; int mn=999;
    for(uint64_t g=0;;){
      int n=nh+__builtin_popcountll(st[0])+__builtin_popcountll(st[1])+__builtin_popcountll(st[2])+__builtin_popcountll(st[3]);
      if(n<mn) mn=n;
      if(n<=92){ fwrite(&y,8,1,o); cnt++; }
      g++; if(g==(1ULL<<31)) break;
      int j=32+__builtin_ctzll(g); y^=1ULL<<j; st[0]^=pm[j][0]; st[1]^=pm[j][1]; st[2]^=pm[j][2]; st[3]^=pm[j][3];
    }
    fprintf(stderr,"rep %d (nH=%d): %ld carriers with n<=92, min n=%d\n",idx-1,nh,cnt,mn);
  }
  fclose(o);
}
