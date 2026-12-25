/* orbit SPEC REFLECT MAXSTEPS NLO NHI : for every state q and n in NLO..NHI, run from
   q on the first of n ones (margin to the right of cell O), blank elsewhere.
   At each entry into the margin print state:marginlen:otherlen. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
static unsigned char tape[N];
int main(int argc,char**argv){
  const char*spec=argv[1]; int refl=atoi(argv[2]); long maxs=atol(argv[3]); int nlo=atoi(argv[4]),nhi=atoi(argv[5]);
  int W[4][2],D[4][2],Q[4][2],H[4][2],enter[4]={0,0,0,0};
  for(int q=0;q<4;q++)for(int s=0;s<2;s++){const char*c=spec+q*7+s*3; if(c[0]=='-'){H[q][s]=1;continue;} H[q][s]=0;W[q][s]=c[0]-'0';D[q][s]=(c[1]=='R')?1:-1; if(refl)D[q][s]=-D[q][s]; Q[q][s]=c[2]-'A'; if(D[q][s]==1)enter[Q[q][s]]=1;}
  long O=N/2;
  for(int q0=0;q0<4;q0++){ if(!enter[q0])continue;
    for(int n=nlo;n<=nhi;n++){
      long lo=O,hi=O+n; memset(tape,0,N); for(int i=0;i<n;i++)tape[O+i]=1;
      long pos=O; int q=q0; long t=0; int rec=0; const char*end="run";
      printf("%c %d |",'A'+q0,n);
      while(t<maxs){
        int s=tape[pos]; if(H[q][s]){end="halt";break;}
        tape[pos]=W[q][s]; int d=D[q][s]; q=Q[q][s]; long np=pos+d; t++;
        if(np<lo)lo=np; if(np>hi)hi=np;
        if(np<8||np>N-8){end="far";break;}
        if(pos==O-1&&np==O){ long h=hi; while(h>=O&&!tape[h])h--; long l=lo; while(l<O&&!tape[l])l++;
          printf(" %c:%ld:%ld",'A'+q,h-O+1,O-l); if(++rec>=48){end="cap";break;} }
        pos=np;
      }
      printf(" | %s %ld\n",end,t);
    }}
  return 0;}
