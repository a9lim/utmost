// exhaustive over S (|S| = n) : Can S [r1..rk] = tape S^R 0 0 runs, C on first 1. report halting runs with overshoot >= target
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 2048
#define SZ 4096
static int W[4][2]={{1,0},{0,0},{0,1},{1,0}}, D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}}, Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
int main(int argc,char**argv){
  int n=atoi(argv[1]); int target=atoi(argv[2]); long fuel=atol(argv[3]); int maxshow=atoi(argv[4]);
  int nr=argc-5; int rr[64]; for(int i=0;i<nr;i++) rr[i]=atoi(argv[5+i]);
  static unsigned char t[SZ]; long cnt[20]={0}; int shown=0;
  for(long S=0;S<(1L<<n);S++){
    memset(t,0,SZ);
    // S nearest first: bit i of S is cell q-3-i
    int q0=OFF;
    for(int i=0;i<n;i++) t[q0-3-i]=(S>>i)&1;
    int p=q0; for(int i=0;i<nr;i++){ for(int k=0;k<rr[i];k++) t[p++]=1; if(i<nr-1) p++; }
    int hi0=p-1, hi=hi0, lo0=q0-3-n+1, lo=q0;
    int pos=q0,q=2,halted=0;
    for(long st=0;st<fuel;st++){
      int s=t[pos];
      if(q==1&&s==1){halted=1;break;}
      int nq=Q[q][s]; t[pos]=W[q][s]; pos+=D[q][s]; q=nq;
      if(pos>hi)hi=pos; if(pos<lo)lo=pos;
      if(pos<lo0-1||pos>SZ-4) break;
    }
    if(halted){int ov=hi-hi0; cnt[ov<19?ov:19]++; if(ov>=target&&shown<maxshow){shown++; printf("ov %d S(nearest first)=",ov); for(int i=0;i<n;i++) printf("%d",(int)((S>>i)&1)); printf("\n");}}
  }
  printf("n=%d counts:",n); for(int i=0;i<10;i++) printf(" %ld",cnt[i]); printf("\n");
}
