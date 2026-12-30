// T18 probe: halting runs, right growth events
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// machine: trans[q][s] = write, dir(+1/-1), next; halt = -1
int W[4][2], D[4][2], N[4][2];
void parse(const char *s){
  for(int q=0;q<4;q++)for(int a=0;a<2;a++){
    const char *t=s+q*7+a*3;
    if(t[2]=='-'){N[q][a]=-1;continue;}
    W[q][a]=t[0]-'0'; D[q][a]=t[1]=='R'?1:-1; N[q][a]=t[2]-'A';}
}
#define OFF 200
#define SZ 600
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){
  parse(argv[1]); int L=atoi(argv[2]); long iters=atol(argv[3]); int lim=atoi(argv[4]);
  int verbose=argc>5?atoi(argv[5]):0; rs+=argc>6?atol(argv[6]):0;
  long hist[64]={0}; int bestover=-1, bestleft=-1;
  static char tape[SZ], init[SZ];
  for(long it=0;it<iters;it++){
    memset(tape,0,SZ);
    for(int i=0;i<L;i++) tape[OFF+i]=xr()&1;
    memcpy(init,tape,SZ);
    int q=xr()%4, p=OFF+xr()%L, q0=q, p0=p;
    int maxp=OFF+L-1, minp=OFF; int ng=0; int gt[64];
    int halted=0, t;
    for(t=0;t<lim;t++){
      int s=tape[p];
      if(N[q][s]<0){halted=1;break;}
      tape[p]=W[q][s]; p+=D[q][s]; q=N[q][s];
      if(p<5||p>SZ-5)break;
      if(p>maxp){maxp=p; if(ng<64)gt[ng]=t; ng++;}
      if(p<minp)minp=p;
    }
    if(!halted)continue;
    int over=maxp-(OFF+L-1), left=OFF-minp;
    hist[ng<63?ng:63]++;
    if(over>bestover||left>bestleft||(verbose&&ng>=verbose)){
      if(over>bestover)bestover=over; if(left>bestleft)bestleft=left;
      printf("over %d left %d ng %d steps %d start %c@%d word ",over,left,ng,t,'A'+q0,p0-OFF);
      for(int i=0;i<L;i++)putchar('0'+init[OFF+i]); printf(" gt");
      for(int i=0;i<ng&&i<64;i++)printf(" %d",gt[i]); printf("\n");
    }
  }
  for(int i=0;i<10;i++)printf("ng=%d: %ld\n",i,hist[i]);
}
