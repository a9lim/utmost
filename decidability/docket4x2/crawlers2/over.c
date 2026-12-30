// Exhaustive overshoot probe: for every start state, word of length L, head position,
// run to a step limit; for halting runs record max overshoot left/right of [0,L-1].
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2],D[4][2],N[4][2],H[4][2];
void parse(const char*s){int q=0,k=0;for(const char*p=s;*p;){if(*p=='_'){p++;continue;}
 if(p[0]=='-'||p[2]=='Z'){H[q][k]=1;}else{H[q][k]=0;W[q][k]=p[0]-'0';D[q][k]=p[1]=='R'?1:-1;N[q][k]=p[2]-'A';}
 p+=3;k++;if(k==2){k=0;q++;}}}
#define SZ 4096
#define OFF 2048
static unsigned char tape[SZ];
int main(int argc,char**argv){parse(argv[1]);int L0=atoi(argv[2]),L1=atoi(argv[3]);long lim=atol(argv[4]);
 for(int L=L0;L<=L1;L++){int hl=0,hr=0,ul=0,ur=0;long nh=0,nu=0,maxT=0;int bw=-1,bq=0,bp=0,bwr=-1,bqr=0,bpr=0;
  for(int q0=0;q0<4;q0++)for(long w=0;w<(1L<<L);w++)for(int p0=0;p0<L;p0++){
   memset(tape+OFF-1100,0,L+2200);
   for(int i=0;i<L;i++)tape[OFF+i]=(w>>i)&1;
   int q=q0,p=OFF+p0,lo=p,hi=p;long t;int halted=0;
   for(t=0;t<lim;t++){int s=tape[p];if(H[q][s]){halted=1;break;}
    tape[p]=W[q][s];p+=D[q][s];q=N[q][s];if(p<lo)lo=p;if(p>hi)hi=p;
    if(p<OFF-1000||p>OFF+L+1000)break;}
   int ol=OFF-lo; if(ol<0)ol=0; int orr=hi-(OFF+L-1); if(orr<0)orr=0;
   if(halted){nh++;if(t>maxT)maxT=t;if(ol>hl){hl=ol;bw=w;bq=q0;bp=p0;}if(orr>hr){hr=orr;bwr=w;bqr=q0;bpr=p0;}}
   else{nu++;if(ol>ul)ul=ol;if(orr>ur)ur=orr;}
  }
  printf("L=%d halting %ld maxT %ld overL %d overR %d | nonhalting %ld overL %d overR %d",L,nh,maxT,hl,hr,nu,ul,ur);
  if(bw>=0){printf(" | worstL q%c ",'A'+bq);for(int i=0;i<L;i++)printf(i==bp?"[%d]":"%d",(bw>>i)&1);}
  if(bwr>=0){printf(" worstR q%c ",'A'+bqr);for(int i=0;i<L;i++)printf(i==bpr?"[%d]":"%d",(bwr>>i)&1);}
  printf("\n");fflush(stdout);}
}
