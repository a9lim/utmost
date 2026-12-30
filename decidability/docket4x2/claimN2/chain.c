// context-free chains: cf(T): run from (?.T, B, 1101); if growth before popping below T -> T2 (stack above ?).
// For every T up to n frames, iterate cf and report max chain length.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXL (1<<16)
static char S[MAXL]; static int sp; static char R[2*MAXL]; static int rs,re;
// returns 9 growth (S holds T2, sp), 7 touched, 3 rr, 4 gl, 5 fuel
int cf(long maxsteps){
  rs=MAXL; re=MAXL; R[re++]=1;R[re++]=1;R[re++]=0;R[re++]=1;
  int mode=1; char q='B';
  for(long t=0;t<maxsteps;t++){
    if(mode==0){ int len=re-rs;
      if(len==0) return 3;
      if(len==4&&R[rs]==1&&R[rs+1]==1&&R[rs+2]==0&&R[rs+3]==1) return 4;
      if(R[rs]==0){S[sp++]=0;rs++;continue;}
      if(len>=2&&R[rs+1]==1){S[sp++]=1;rs+=2;continue;}
      if(len==1) return 9;
      rs+=2; R[--rs]=1;R[--rs]=0;R[--rs]=1;R[--rs]=1; mode=1;q='B';continue;
    } else {
      if(sp==0) return 7;
      char f=S[--sp];
      if(f==0){ if(q=='A'){q='B';R[--rs]=0;} else if(q=='B'){q='C';R[--rs]=1;} else {q='B';R[--rs]=1;} }
      else { if(q=='A'){q='B';R[--rs]=1;R[--rs]=1;} else if(q=='B'){q='A';R[--rs]=1;R[--rs]=0;} else {S[sp++]=0;rs++;mode=0;} }
    }
  }
  return 5;
}
int main(int argc,char**argv){
  int n=atoi(argv[1]); long hist[64]={0}; int best=0;
  for(int k=1;k<=n;k++) for(long m=0;m<(1L<<k);m++){
    sp=0; for(int i=0;i<k;i++) S[sp++]=(m>>i)&1;
    int len=0; int o;
    char first[64]; for(int i=0;i<k;i++) first[i]=S[i];
    while((o=cf(10000000L))==9 && len<60){ len++; }
    hist[len]++;
    if(len>=2 && len>=best){best=len; printf("chain %d end=%d T=",len,o); for(int i=0;i<k;i++) putchar(first[i]?'b':'a'); printf("\n");}
  }
  for(int i=0;i<64;i++) if(hist[i]) printf("len %d: %ld\n",i,hist[i]);
}
