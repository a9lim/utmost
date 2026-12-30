// T17 (**): between two consecutive growth events of a halting run, some canonical point
// (C on 1 after the turn) is <= R0 + K, R0 the initial right end.  Report the largest
// min-canonical-point minus R0 seen between consecutive growths.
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
int main(int argc,char**argv){int L=atoi(argv[1]);long N=atol(argv[2]);rs^=atol(argv[3])*2654435761ULL;long F=atol(argv[4]);
 int worst=-100000; long pairs=0; long hist[64]={0};
 for(long it=0;it<N;it++){memset(t,0,TL);int o=TL/2;int len=1+xr()%L;int dens=1+xr()%7;for(int i=0;i<len;i++)t[o+i]=(xr()%8)<dens;
  int pos=o+xr()%len,q=xr()%4;int R0=o+len-1; if(pos>R0)R0=pos; int mx=R0,halted=0;
  int hq[8],hp[8],hs[8];int nh=0; int ng=0; int curmin=1<<30; int gm[64];
  for(long s=0;s<F;s++){int c=t[pos];
   // canonical: history A1@p, B0@p-1, C1@p-2, D0, D1, C1, D0, D1 then C on 1 at p
   if(q==2&&c==1&&nh==8&&hq[0]==0&&hs[0]==1&&hq[1]==1&&hs[1]==0&&hq[2]==2&&hs[2]==1){ if(pos<curmin)curmin=pos; }
   int w=W[q][c];if(w<0){halted=1;break;}
   if(nh==8){memmove(hq,hq+1,7*sizeof(int));memmove(hp,hp+1,7*sizeof(int));memmove(hs,hs+1,7*sizeof(int));nh=7;}
   hq[nh]=q;hp[nh]=pos;hs[nh]=c;nh++;
   t[pos]=w;int d=D[q][c];q=Q[q][c];pos+=d;
   if(pos>mx){ if(q==0 && ng<64){ gm[ng++]=curmin; curmin=1<<30;} mx=pos;}
   if(pos<2||pos>TL-3)break;}
  if(halted){ for(int i=1;i<ng;i++){pairs++; int v=gm[i]-R0; if(v>worst)worst=v; int b=v+32; if(b<0)b=0; if(b>63)b=63; hist[b]++;}}
 }
 printf("pairs %ld worst (min canon between growths) - R0 = %d\n",pairs,worst);for(int i=0;i<64;i++)if(hist[i])printf(" %d:%ld",i-32,hist[i]);printf("\n");}
