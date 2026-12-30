// T18 from G: A at r-1, tape X 1 1 |. count growth in halting runs, print tails at growths
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2], D[4][2], N[4][2];
void parse(const char *s){ for(int q=0;q<4;q++)for(int a=0;a<2;a++){ const char *t=s+q*7+a*3;
    if(t[2]=='-'){N[q][a]=-1;continue;} W[q][a]=t[0]-'0'; D[q][a]=t[1]=='R'?1:-1; N[q][a]=t[2]-'A';}}
#define OFF 300
#define SZ 900
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){
  parse(argv[1]); int L=atoi(argv[2]); long iters=atol(argv[3]); int lim=atoi(argv[4]); int pr=atoi(argv[5]); rs+=argc>6?atol(argv[6]):0;
  static char tape[SZ], init[SZ]; long hist[16]={0};
  for(long it=0;it<iters;it++){
    memset(tape,0,SZ); for(int i=0;i<L;i++) tape[OFF+i]=xr()&1; tape[OFF+L]=1; tape[OFF+L+1]=1;
    memcpy(init,tape,SZ);
    int q=0, p=OFF+L-1, t, halted=0, maxp=OFF+L+1, ng=0; int gt[16]; char snap[16][64];
    for(t=0;t<lim;t++){ int s=tape[p]; if(N[q][s]<0){halted=1;break;}
      tape[p]=W[q][s]; p+=D[q][s]; q=N[q][s]; if(p<5||p>SZ-5)break;
      if(p>maxp){maxp=p; if(ng<16){gt[ng]=t; for(int k=0;k<40;k++)snap[ng][k]='0'+tape[p-39+k]; snap[ng][40]=0;} ng++;}
    }
    if(!halted)continue;
    hist[ng<15?ng:15]++;
    if(ng>=pr){ printf("ng %d t %d X ",ng,t); for(int i=0;i<L;i++)putchar('0'+init[OFF+i]); for(int g=0;g<ng&&g<16;g++)printf(" | g%d@%d %s",g,gt[g],snap[g]); printf("\n");}
  }
  for(int i=0;i<8;i++)printf("ng=%d: %ld\n",i,hist[i]);
}
