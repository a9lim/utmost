// Count right growth events in halting runs: an event = head reaches a new max after having
// been at least 4 cells left of the old max since the last new max.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2],D[4][2],N[4][2],H[4][2];
void parse(const char*s){int q=0,k=0;for(const char*p=s;*p;){if(*p=='_'){p++;continue;}
 if(p[0]=='-'||p[2]=='Z'){H[q][k]=1;}else{H[q][k]=0;W[q][k]=p[0]-'0';D[q][k]=p[1]=='R'?1:-1;N[q][k]=p[2]-'A';}
 p+=3;k++;if(k==2){k=0;q++;}}}
#define SZ 65536
#define OFF 32768
static unsigned char tape[SZ];
static unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){parse(argv[1]);int L=atoi(argv[2]);long n=atol(argv[3]);long lim=atol(argv[4]);int mode=argc>5?atoi(argv[5]):0;
 long hist[16][16];memset(hist,0,sizeof hist);
 for(long it=0;it<n;it++){
   int Lw=L; memset(tape+OFF-12000,0,L+24000);
   long w=0;
   if(mode==1){ // exhaustive enumeration index
   }
   for(int i=0;i<L;i++)tape[OFF+i]=xr()&1;
   int q0=xr()%4,p0=xr()%L;
   int q=q0,p=OFF+p0,hi=OFF+L-1,lo=p;long t;int halted=0;int f=0;int ev=0;int armed=1;int first=1;int over=0;
   for(t=0;t<lim;t++){int s=tape[p];if(H[q][s]){halted=1;break;}
    tape[p]=W[q][s];p+=D[q][s];q=N[q][s];
    if(p>hi){ if(armed){ev++;armed=0;} hi=p; }
    if(p<hi-4) armed=1;
    if(p<OFF-10000||p>OFF+L+10000){f=1;break;}}
   over=hi-(OFF+L-1);
   if(halted){ if(ev>15)ev=15; if(over>15)over=15; hist[ev][over]++; }
 }
 for(int e=0;e<16;e++){int any=0;for(int o=0;o<16;o++)if(hist[e][o])any=1; if(!any)continue; printf("events %d:",e);for(int o=0;o<16;o++)if(hist[e][o])printf(" over%d:%ld",o,hist[e][o]);printf("\n");}
}
