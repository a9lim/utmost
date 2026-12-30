// stack at a second growth (from (Z,B,1101)): collect top-12 frames; then test (Y+top, B,1101) for growth
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXL (1<<16)
static char S[MAXL]; static int sp; static char R[2*MAXL]; static int rs,re;
static char snap[MAXL]; static int snapn;
int runZ(const char*Z,int nz,int*gr,long maxsteps,int snapat){
  sp=0; for(int i=0;i<nz;i++) S[sp++]=Z[i];
  rs=MAXL; re=MAXL; R[re++]=1;R[re++]=1;R[re++]=0;R[re++]=1;
  int mode=1; char q='B'; *gr=0;
  for(long t=0;t<maxsteps;t++){
    if(mode==0){ int len=re-rs;
      if(len==0) return 3;
      if(len==4&&R[rs]==1&&R[rs+1]==1&&R[rs+2]==0&&R[rs+3]==1) return 4;
      if(R[rs]==0){S[sp++]=0;rs++;continue;}
      if(len>=2&&R[rs+1]==1){S[sp++]=1;rs+=2;continue;}
      if(len==1){(*gr)++; if(*gr==snapat){memcpy(snap,S,sp);snapn=sp;} rs++;} else rs+=2;
      R[--rs]=1;R[--rs]=0;R[--rs]=1;R[--rs]=1; mode=1;q='B';continue;
    } else {
      if(sp==0) return q=='A'?0:(q=='B'?1:2);
      char f=S[--sp];
      if(f==0){ if(q=='A'){q='B';R[--rs]=0;} else if(q=='B'){q='C';R[--rs]=1;} else {q='B';R[--rs]=1;} }
      else { if(q=='A'){q='B';R[--rs]=1;R[--rs]=1;} else if(q=='B'){q='A';R[--rs]=1;R[--rs]=0;} else {S[sp++]=0;rs++;mode=0;} }
    }
  }
  return 5;
}
int main(int argc,char**argv){
  int n=atoi(argv[1]); int K=atoi(argv[2]); char Z[64];
  // collect distinct top-K windows (or whole stack if shorter) at the growth
  static char seen[1<<20]; int nd=0;
  for(int k=0;k<=n;k++) for(long m=0;m<(1L<<k);m++){
    for(int i=0;i<k;i++) Z[i]=(m>>i)&1;
    int g; runZ(Z,k,&g,100000000L,1);
    if(g>=1){ // snapshot taken at the (first further) growth
      int L=snapn<K?snapn:K; char buf[64]; for(int i=0;i<L;i++) buf[i]=snap[snapn-L+i]?'b':'a'; buf[L]=0;
      unsigned key=1; for(int i=0;i<L;i++) key=key*2+(snap[snapn-L+i]); key&=(1<<20)-1;
      if(!seen[key]){seen[key]=1;nd++; printf("%d %s\n",snapn<K, buf);} }
  }
  fprintf(stderr,"distinct %d\n",nd);
}
