// worst.c: for a (4,2) machine, over all tapes of length L (cells 0..L-1, blank outside), every head pos and state,
// run up to FUEL steps; report max halting time and the start, and count non-halting.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2],D[4][2],N[4][2],H[4][2];
int main(int argc,char**argv){
  char*m=argv[1]; int L=atoi(argv[2]); long FUEL=argc>3?atol(argv[3]):1000000;
  for(int q=0;q<4;q++)for(int x=0;x<2;x++){char*t=m+q*7+x*3; if(t[0]=='-'||t[2]=='Z'){H[q][x]=1;}else{H[q][x]=0;W[q][x]=t[0]-'0';D[q][x]=t[1]=='R'?1:-1;N[q][x]=t[2]-'A';}}
  int SZ=1<<22; unsigned char*tape=malloc(SZ); long best=-1; int bq=0,bp=0; unsigned bt=0; long nh=0;
  for(unsigned t=0;t<(1u<<L);t++)for(int p=0;p<L;p++)for(int q0=0;q0<4;q0++){
    memset(tape+SZ/2-4096,0,8192+L); 
    int off=SZ/2; for(int i=0;i<L;i++)tape[off+i]=(t>>i)&1;
    long pos=off+p; int q=q0; long s=0; long lo=off,hi=off+L;
    while(s<FUEL){int x=tape[pos]; if(H[q][x])break; tape[pos]=W[q][x]; pos+=D[q][x]; q=N[q][x]; s++;
      if(pos<lo){lo=pos; if(off-lo>4000)break;} if(pos>hi){hi=pos; if(hi-off>4000)break;}}
    if(s>=FUEL||off-lo>4000||hi-off>4000){nh++;continue;}
    if(s>best){best=s;bq=q0;bp=p;bt=t;}
  }
  printf("L=%d max=%ld nonhalt=%ld start=%c:",L,best,nh,'A'+bq);
  for(int i=0;i<L;i++){if(i==bp)printf("[%d]",(bt>>i)&1);else printf("%d",(bt>>i)&1);} printf("\n");
}
