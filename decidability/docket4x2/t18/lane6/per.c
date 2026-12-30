// Can S [2] with S = (pattern)^k, nearest first.  max growth of halting runs as k grows.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 8192
#define SZ 16384
static int W[4][2]={{1,0},{0,0},{0,1},{1,0}}, D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}}, Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
int sim(unsigned char*S,int n,long fuel,long*steps){
  static unsigned char t[SZ]; memset(t,0,SZ);
  int q0=OFF; for(int i=0;i<n;i++) t[q0-3-i]=S[i];
  t[q0]=1;t[q0+1]=1; int hi0=q0+1,hi=hi0,lo0=q0-3-n+1;
  int pos=q0,q=2;
  for(long st=0;st<fuel;st++){
    int s=t[pos];
    if(q==1&&s==1){*steps=st;return hi-hi0;}
    int nq=Q[q][s]; t[pos]=W[q][s]; pos+=D[q][s]; q=nq;
    if(pos>hi)hi=pos;
    if(pos<lo0-1||pos>SZ-4) return -1;
  }
  return -2;
}
int main(int argc,char**argv){
  int P=atoi(argv[1]); int K=atoi(argv[2]); long fuel=atol(argv[3]);
  unsigned char S[4096];
  for(int pat=0;pat<(1<<P);pat++){
    // skip non-primitive? keep all
    int best=0; char line[4096]; int lp=0;
    for(int k=1;k<=K;k++){
      int n=P*k; for(int i=0;i<n;i++) S[i]=(pat>>(i%P))&1;
      // also allow a fixed cap: the far end must hold a wall "11" for halting: append 11
      S[n]=1;S[n+1]=1;
      long st; int g=sim(S,n+2,fuel,&st);
      lp+=sprintf(line+lp,"%d ",g<0?-1:g/2);
      if(g>best)best=g;
    }
    if(best>=4){ printf("pat ");for(int i=0;i<P;i++)printf("%d",(pat>>i)&1); printf(" : %s\n",line);}
  }
}
