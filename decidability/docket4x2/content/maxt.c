// maxt SPEC N MAXSTEPS: over all configs: state q, tape word of span N (cells 0..N-1), head at any pos,
// run until halt or MAXSTEPS; report per N the max halting time and its config; count unknown.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[8][2],D[8][2],Q[8][2],H[8][2],m;
#define TL 200000
unsigned char tape[TL];
int main(int argc,char**argv){
  char*s=argv[1]; int N=atoi(argv[2]); long MS=atol(argv[3]);
  m=(strlen(s)+1)/7;
  for(int q=0;q<m;q++)for(int x=0;x<2;x++){char*a=s+7*q+3*x; if(a[0]=='-'||a[2]=='Z'){H[q][x]=1;}else{H[q][x]=0;W[q][x]=a[0]-'0';D[q][x]=a[1]=='L'?-1:1;Q[q][x]=a[2]-'A';}}
  long best=-1; int bq=0,bp=0; unsigned bw=0; long unk=0, tot=0;
  for(unsigned w=0;w<(1u<<N);w++) for(int p=0;p<N;p++) for(int q=0;q<m;q++){
    memset(tape+TL/2-MS-2>0?tape:tape,0,0);
    int base=TL/2; for(int i=0;i<N;i++) tape[base+i]=(w>>i)&1;
    int pos=base+p, st=q; long t=0; int lo=base, hi=base+N-1;
    for(;t<MS;t++){int x=tape[pos]; if(H[st][x]) break; tape[pos]=W[st][x]; int nq=Q[st][x]; pos+=D[st][x]; st=nq; if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(pos<=0||pos>=TL-1){t=MS;break;}}
    for(int i=lo;i<=hi;i++) tape[i]=0;
    tot++;
    if(t>=MS){unk++; continue;}
    if(t>best){best=t;bq=q;bp=p;bw=w;}
  }
  printf("N=%d max=%ld q=%c pos=%d w=",N,best,'A'+bq,bp); for(int i=0;i<N;i++) putchar('0'+((bw>>i)&1)); printf(" unknown=%ld/%ld\n",unk,tot);
}
