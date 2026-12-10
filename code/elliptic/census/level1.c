// Level 1: all 2^25 assignments of H0 (positions 6..30; frame 0..5 = 0), count violated H-lines, print those <= 21.
#include <stdio.h>
#include <stdint.h>
int nl, la[400], lb[400], lc[400], ls[400];
int main(){ FILE*f=fopen("s0b.txt","r"); fscanf(f,"%d",&nl); for(int i=0;i<nl;i++) fscanf(f,"%d %d %d %d",&la[i],&lb[i],&lc[i],&ls[i]);
  int hl[100],nh=0; for(int i=0;i<nl;i++) if(lc[i]<31 && lb[i]<31 && la[i]<31) hl[nh++]=i;
  long cnt=0, hist[80]={0};
  for(uint32_t m=0;m<(1u<<25);m++){ uint32_t y=m<<6; int n=0;
    for(int k=0;k<nh;k++){int i=hl[k]; n+=(((y>>la[i])^(y>>lb[i])^(y>>lc[i]))&1)!=ls[i];}
    hist[n]++; if(n<=21){printf("%u\n",y);cnt++;} }
  fprintf(stderr,"H lines %d, classes with nH<=21: %ld; min nH = ",nh,cnt); for(int i=0;i<80;i++) if(hist[i]){fprintf(stderr,"%d (x%ld)\n",i,hist[i]);break;}
}
