/* maxhalt SPAN CAP < specs : for each machine the latest halting step over all starts of the span */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int main(int argc,char**argv){ int span=atoi(argv[1]); int cap=atoi(argv[2]); char spec[64]; long worst=0; int nm=0;
  while(scanf("%63s",spec)==1){ int W[4][2],D[4][2],Q[4][2],H[4][2];
    for(int q=0;q<4;q++)for(int s=0;s<2;s++){const char*c=spec+q*7+s*3; if(c[0]=='-'){H[q][s]=1;continue;} H[q][s]=0;W[q][s]=c[0]-'0';D[q][s]=(c[1]=='R')?1:-1;Q[q][s]=c[2]-'A';}
    long mx=0; static unsigned char tape[4096];
    for(int q0=0;q0<4;q0++)for(int bits=0;bits<(1<<span);bits++)for(int h=0;h<span;h++){
      memset(tape,0,sizeof tape); for(int i=0;i<span;i++)tape[2000+i]=(bits>>i)&1;
      int pos=2000+h,q=q0; long t=0; int halted=0;
      while(t<cap){int s=tape[pos]; if(H[q][s]){halted=1;t++;break;} tape[pos]=W[q][s]; pos+=D[q][s]; q=Q[q][s]; t++;}
      if(halted&&t>mx)mx=t; }
    if(mx>worst)worst=mx; nm++; if(mx>2)printf("%s latest halt %ld\n",spec,mx); }
  printf("%d machines, latest halting step %ld\n",nm,worst); return 0;}
