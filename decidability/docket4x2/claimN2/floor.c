// floor lemma check: run from (Z,B,1101); between consecutive growths record min stack height h_i.
// violation: h_{i+1} >= h_i for a phase that ends in a growth.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXL (1<<16)
static char S[MAXL]; static int sp; static char R[2*MAXL]; static int rs,re;
int H[256]; int nh;
int runZ(const char*Z,int nz,long maxsteps){
  sp=0; for(int i=0;i<nz;i++) S[sp++]=Z[i];
  rs=MAXL; re=MAXL; R[re++]=1;R[re++]=1;R[re++]=0;R[re++]=1;
  int mode=1; char q='B'; nh=0; int h=sp;
  for(long t=0;t<maxsteps;t++){
    if(mode==0){ int len=re-rs;
      if(len==0) return 3;
      if(len==4&&R[rs]==1&&R[rs+1]==1&&R[rs+2]==0&&R[rs+3]==1) return 4;
      if(R[rs]==0){S[sp++]=0;rs++;continue;}
      if(len>=2&&R[rs+1]==1){S[sp++]=1;rs+=2;continue;}
      if(len==1){ H[nh++]=h; h=sp; rs++; } else rs+=2;
      R[--rs]=1;R[--rs]=0;R[--rs]=1;R[--rs]=1; mode=1;q='B';continue;
    } else {
      if(sp==0) return q=='A'?0:(q=='B'?1:2);
      char f=S[--sp]; if(sp<h)h=sp;
      if(f==0){ if(q=='A'){q='B';R[--rs]=0;} else if(q=='B'){q='C';R[--rs]=1;} else {q='B';R[--rs]=1;} }
      else { if(q=='A'){q='B';R[--rs]=1;R[--rs]=1;} else if(q=='B'){q='A';R[--rs]=1;R[--rs]=0;} else {S[sp++]=0;rs++;mode=0;} }
    }
  }
  return 5;
}
int check(const char*Z,int k,int verbose){
  int o=runZ(Z,k,1000000000L); int bad=0;
  for(int i=1;i<nh;i++) if(H[i]>=H[i-1]) bad=1;
  if(verbose||bad){ printf("o=%d growths=%d h:",o,nh); for(int i=0;i<nh;i++) printf(" %d",H[i]); printf(" |Z|=%d%s\n",k,bad?" VIOLATION":""); }
  return bad;
}
int main(int argc,char**argv){
  if(argc>2 && argv[1][0]=='Z'){ const char*z=argv[2]; int k=strlen(z); char Z[4096]; for(int i=0;i<k;i++) Z[i]=z[i]=='b'; check(Z,k,1); return 0; }
  int n=atoi(argv[1]); char Z[4096]; long viol=0, multi=0;
  for(int k=0;k<=n;k++) for(long m=0;m<(1L<<k);m++){
    for(int i=0;i<k;i++) Z[i]=(m>>i)&1;
    viol+=check(Z,k,0); if(nh>=2) multi++;
  }
  printf("exhaustive to %d: violations %ld, runs with >=2 growths %ld\n",n,viol,multi);
  if(argc>3){ int L=atoi(argv[2]); long N=atol(argv[3]); srand(7); long v2=0,m2=0;
    for(long it=0;it<N;it++){ for(int i=0;i<L;i++) Z[i]=rand()&1; v2+=check(Z,L,0); if(nh>=2)m2++; }
    printf("random L=%d N=%ld: violations %ld, >=2 growths %ld\n",L,N,v2,m2);}
}
