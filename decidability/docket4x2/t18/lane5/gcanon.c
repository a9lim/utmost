// T17: for growth events after the first, the canonical point of the round that grows,
// relative to R0 (initial right end).  Random starts; report the max.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[4][2]={{1,0},{0,-1},{0,1},{1,0}};
static const int D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}};
static const int Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
#define TL 16384
unsigned char t[TL];
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){int L=atoi(argv[1]);long N=atol(argv[2]);rs^=atol(argv[3])*2654435761ULL;long F=atol(argv[4]);int all=argc>5;
 long cnt=0; int worst=-99999; long hist[80]={0};
 for(long it=0;it<N;it++){memset(t,0,TL);int o=TL/2;int len=1+xr()%L;int dens=1+xr()%7;for(int i=0;i<len;i++)t[o+i]=(xr()%8)<dens;
  int pos=o+xr()%len,q=xr()%4;int R0=o+len-1; if(pos>R0)R0=pos; int mx=R0,halted=0;
  int hq[8],hs[8],nh=0; int lastcan=-(1<<30); int ng=0; int gc[64];
  for(long s=0;s<F;s++){int c=t[pos];
   if(q==2&&c==1&&nh==8&&hq[0]==0&&hs[0]==1&&hq[1]==1&&hs[1]==0&&hq[2]==2&&hs[2]==1) lastcan=pos;
   int w=W[q][c];if(w<0){halted=1;break;}
   if(nh==8){memmove(hq,hq+1,7*sizeof(int));memmove(hs,hs+1,7*sizeof(int));nh=7;}
   hq[nh]=q;hs[nh]=c;nh++;
   t[pos]=w;int d=D[q][c];q=Q[q][c];pos+=d;
   if(pos>mx){ if(q==0 && ng<64){ gc[ng++]=lastcan; } mx=pos;}
   if(pos<2||pos>TL-3)break;}
  if(halted||all){ for(int g=1;g<ng;g++){ if(gc[g]<-(1<<29))continue; cnt++; int v=gc[g]-R0; if(v>worst)worst=v; int b=v+60; if(b<0)b=0; if(b>79)b=79; hist[b]++;} }
 }
 printf("growths after the first: %ld, max (canonical point of growth round) - R0 = %d\n",cnt,worst);for(int i=0;i<80;i++)if(hist[i])printf(" %d:%ld",i-60,hist[i]);printf("\n");}
