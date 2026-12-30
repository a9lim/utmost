// For halting runs from random words (random state and head), record for each growth index j the
// largest distance the head goes left of the growth point before the next growth (or halt).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2],D[4][2],N[4][2],H[4][2];
void parse(const char*s){int q=0,k=0;for(const char*p=s;*p;){if(*p=='_'){p++;continue;}
 if(p[0]=='-'){H[q][k]=1;}else{H[q][k]=0;W[q][k]=p[0]-'0';D[q][k]=p[1]=='R'?1:-1;N[q][k]=p[2]-'A';}
 p+=3;k++;if(k==2){k=0;q++;}}}
#define SZ 200000
#define OFF 100000
static unsigned char tape[SZ];
static unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){parse(argv[1]);int L=atoi(argv[2]);long samples=atol(argv[3]);long lim=atol(argv[4]);
 int best[16];int cnt[16];memset(best,0,sizeof best);memset(cnt,0,sizeof cnt);
 for(long r=0;r<samples;r++){
  memset(tape+OFF-L-5000,0,2*L+10000);
  for(int i=0;i<L;i++)tape[OFF+i]=xr()&1;
  int q=xr()%4,p=OFF+xr()%L;int hi=OFF+L-1;int g=0;int gp=0;int mind[16];for(int i=0;i<16;i++)mind[i]=0;
  long t;int halted=0;
  for(t=0;t<lim;t++){int s=tape[p];if(H[q][s]){halted=1;break;}
   int d=D[q][s];if(d==1&&p+1>hi){hi=p+1;if(g<15)g++;gp=p;}
   tape[p]=W[q][s];p+=d;q=N[q][s];
   if(g>0&&gp-p>mind[g])mind[g]=gp-p;
   if(p<OFF-L-4000||p>OFF+2*L+4000)break;}
  if(halted){cnt[g]++;for(int j=1;j<=g;j++)if(mind[j]>best[j]){best[j]=mind[j];}}
 }
 printf("halting runs by growth count:");for(int j=0;j<8;j++)printf(" %d",cnt[j]);printf("\nmax left excursion after growth j:");for(int j=1;j<8;j++)printf(" %d",best[j]);printf("\n");}
