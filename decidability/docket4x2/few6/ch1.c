// #1 ---0LB_1RC1LC_0RD0LD_1LA1RD: max visits (B on a blank at a new leftmost cell, 011 ahead) over words 011w. few6.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 16384
#define OFF 8192
static unsigned char tp[W];
// A0 halt, A1 0LB, B0 1RC, B1 1LC, C0 0RD, C1 0LD, D0 1LA, D1 1RD
static int wr[4][2]={{0,0},{1,1},{0,0},{1,1}};
static int dr[4][2]={{0,-1},{1,-1},{1,-1},{-1,1}};
static int nx[4][2]={{-1,1},{2,2},{3,3},{0,3}};
int main(int argc,char**argv){
  int n=atoi(argv[1]); long maxsteps=atol(argv[2]);
  int best=0; long hist[64]={0}; long caps=0;
  for(long w=0; w<(1L<<n); w++){
    memset(tp,0,W);
    tp[OFF+1]=0; tp[OFF+2]=1; tp[OFF+3]=1;
    for(int i=0;i<n;i++) tp[OFF+4+i]=(w>>i)&1;
    int pos=OFF,q=1,lo=OFF; long t=0; int v=0;
    while(t<maxsteps){
      int x=tp[pos];
      if(q==0&&x==0)break;
      tp[pos]=wr[q][x]; pos+=dr[q][x]; q=nx[q][x]; t++;
      if(pos<lo){ lo=pos; if(q==1&&tp[pos]==0&&tp[pos+1]==0&&tp[pos+2]==1&&tp[pos+3]==1) v++; }
      if(pos<2||pos>W-3)break;
    }
    if(t>=maxsteps) caps++;
    if(v>best){best=v; fprintf(stderr,"n=%d v=%d w=",n,v); for(int i=0;i<n;i++) fprintf(stderr,"%d",(int)((w>>i)&1)); fprintf(stderr," t=%ld\n",t);}
    hist[v<63?v:63]++;
  }
  printf("n=%d best=%d caps=%ld hist:",n,best,caps); for(int i=0;i<=best;i++) printf(" %ld",hist[i]); printf("\n");
}
