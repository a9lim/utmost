// H1 exhaustive: all words of length n, all head positions, all states: max left visits (A on 1, blank to left)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 4096
static unsigned char x[W];
// H1 = ---0LB_1LC1LB_1RD0RA_1LB0RC
static const int wr[4][2]={{0,0},{1,1},{1,0},{1,0}}, mv[4][2]={{0,-1},{-1,-1},{1,1},{-1,1}}, nq[4][2]={{-1,1},{2,1},{3,0},{1,2}};
int main(int argc,char**argv){
  int N=atoi(argv[1]);
  for(int n=1;n<=N;n++){
    int best=-1,bestR=-1; long bw=0; int bp=0,bq=0; long bt=0;
    for(long w=0;w<(1L<<n);w++) for(int p=0;p<n;p++) for(int q0=0;q0<4;q0++){
      int off=W/2; memset(x+off-1000,0,2000+n);
      for(int i=0;i<n;i++) x[off+i]=(w>>i)&1;
      int lo=off, hi=off+n-1, pos=off+p, q=q0, lv=0, rv=0; long t=0;
      while(lo<=hi && !x[lo]) lo++; while(hi>=lo && !x[hi]) hi--; if(lo>hi){lo=hi=pos;}
      while(1){
        int s=x[pos];
        if(q==0&&s==1){int i=pos-1; while(i>=off-990 && !x[i]) i--; if(i<off-990) lv++;}
        if(q==2&&s==0){int i=pos+1; while(i<=off+n+990 && !x[i]) i++; if(i>off+n+990) rv++;}
        if(q==0&&s==0) break;
        int nw=wr[q][s]; x[pos]=nw; if(nw){ if(pos<lo)lo=pos; if(pos>hi)hi=pos; }
        int np=nq[q][s]; pos+=mv[q][s]; q=np; t++;
        if(pos<off-990||pos>off+n+990){printf("overflow\n");exit(1);}
        if(t>10000000){printf("long\n");break;}
      }
      if(lv>best){best=lv;bw=w;bp=p;bq=q0;bt=t;}
      if(rv>bestR) bestR=rv;
    }
    printf("n=%d maxLeft=%d maxRight=%d  ",n,best,bestR);
    printf("%c:",'A'+bq); for(int i=0;i<n;i++){ if(i==bp) printf("[%d]",(int)((bw>>i)&1)); else printf("%d",(int)((bw>>i)&1)); } printf(" t=%ld\n",bt); fflush(stdout);
  }
}
