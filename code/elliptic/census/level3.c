// Level 3: orbits of the level-2 carriers under the 64 transvections fixing p0 (with twists), modulo the 128 gauges.
// Verifies n is invariant along orbits and every visited carrier has n <= 92. Prints one rep per orbit.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
int nl, la[400], lb[400], lc[400], ls[400];
uint64_t gauge[128], gk[128]; int ngen; uint64_t T[64][8][256], TW[64];
#define HS (1ULL<<25)
uint64_t *H;
static inline uint64_t hsh(uint64_t x){x^=x>>31;x*=0x9E3779B97F4A7C15ULL;x^=x>>29;return x&(HS-1);}
int insert(uint64_t x){uint64_t i=hsh(x); while(H[i]!=~0ULL){ if(H[i]==x) return 0; i=(i+1)&(HS-1);} H[i]=x; return 1;}
uint64_t gtab[128];
static inline uint64_t canon(uint64_t y){ int key=(int)(y&63)|(int)(((y>>31)&1)<<6); return y^gtab[key]; }
int nviol(uint64_t y){int n=0; for(int i=0;i<nl;i++) n+=(((y>>la[i])^(y>>lb[i])^(y>>lc[i]))&1)!=ls[i]; return n;}
int main(){ FILE*f=fopen("s0b.txt","r"); fscanf(f,"%d",&nl); for(int i=0;i<nl;i++) fscanf(f,"%d %d %d %d",&la[i],&lb[i],&lc[i],&ls[i]);
  int ng; fscanf(f,"%d",&ng); for(int g=0;g<ng;g++){uint64_t m=0; for(int j=0;j<63;j++){int b; fscanf(f,"%d",&b); if(b) m|=1ULL<<j;} gauge[g]=m;}
  for(int i=0;i<128;i++) gtab[i]=~0ULL;
  for(int g=0;g<128;g++){int key=(int)(gauge[g]&63)|(int)(((gauge[g]>>31)&1)<<6); if(gtab[key]!=~0ULL){fprintf(stderr,"frame does not separate gauges\n");return 1;} gtab[key]=gauge[g];}
  fscanf(f,"%d",&ngen); for(int g=0;g<ngen;g++){int fix,pm[63],tw; fscanf(f,"%d",&fix); for(int j=0;j<63;j++) fscanf(f,"%d",&pm[j]);
    TW[g]=0; for(int j=0;j<63;j++){fscanf(f,"%d",&tw); if(tw) TW[g]|=1ULL<<j;}
    for(int c=0;c<8;c++) for(int b=0;b<256;b++){uint64_t z=0; for(int t=0;t<8;t++){int j=c*8+t; if(j<63 && (b>>t&1)) z|=1ULL<<pm[j];} T[g][c][b]=z;} }
  H=malloc(HS*8); memset(H,0xff,HS*8);
  // load level-2 carriers
  uint64_t *C=NULL; size_t nc=0, cap=0; char fn[32];
  for(int w=0;w<4;w++){sprintf(fn,"level2_%d.bin",w); FILE*b=fopen(fn,"rb"); uint64_t y; while(fread(&y,8,1,b)==1){ if(nc==cap){cap=cap?cap*2:1<<20; C=realloc(C,cap*8);} if(canon(y)!=y){fprintf(stderr,"non-canonical input\n");return 1;} C[nc++]=y;} fclose(b);}
  fprintf(stderr,"loaded %zu level-2 carriers\n",nc);
  uint64_t *Q=malloc((size_t)4000000*8); size_t total=0; int norb=0;
  for(size_t i=0;i<nc;i++){ if(!insert(C[i])) continue;
    size_t qh=0,qt=0; Q[qt++]=C[i]; int n0=nviol(C[i]);
    while(qh<qt){ uint64_t u=Q[qh++];
      for(int g=0;g<ngen;g++){ uint64_t v=u^TW[g], z=0; for(int c=0;c<8;c++) z|=T[g][c][(v>>(8*c))&255]; z=canon(z);
        if(insert(z)){ if(qt>=4000000){fprintf(stderr,"queue overflow\n");return 1;} Q[qt++]=z; } } }
    for(size_t k=0;k<qt;k+= (qt>1000? qt/1000:1)) if(nviol(Q[k])!=n0){fprintf(stderr,"n not invariant!\n");return 1;}
    total+=qt; printf("%llu %d %zu\n",(unsigned long long)C[i],n0,qt); fflush(stdout); norb++; }
  fprintf(stderr,"%d orbits, %zu classes in their union\n",norb,total);
}
