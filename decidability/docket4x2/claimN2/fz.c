// from (Z,B,1101): count further growths, all Z up to n frames (bits: 0=a,1=b) ; plus random long Z
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXL 1<<16
static char S[MAXL]; static int sp; static char R[2*MAXL]; static int rs,re;
int runZ(const char*Z,int nz,int*gr,long maxsteps){
  sp=0; for(int i=0;i<nz;i++) S[sp++]=Z[i];
  rs=MAXL; re=MAXL; R[re++]=1;R[re++]=1;R[re++]=0;R[re++]=1;
  int mode=1; char q='B'; *gr=0;
  for(long t=0;t<maxsteps;t++){
    if(mode==0){ int len=re-rs;
      if(len==0) return 3;
      if(len==4&&R[rs]==1&&R[rs+1]==1&&R[rs+2]==0&&R[rs+3]==1) return 4;
      if(R[rs]==0){S[sp++]=0;rs++;continue;}
      if(len>=2&&R[rs+1]==1){S[sp++]=1;rs+=2;continue;}
      if(len==1){(*gr)++;rs++;} else rs+=2;
      R[--rs]=1;R[--rs]=0;R[--rs]=1;R[--rs]=1; mode=1;q='B';continue;
    } else {
      if(sp==0) return q=='A'?0:(q=='B'?1:2);
      char f=S[--sp];
      if(f==0){ if(q=='A'){q='B';R[--rs]=0;} else if(q=='B'){q='C';R[--rs]=1;} else {q='B';R[--rs]=1;} }
      else { if(q=='A'){q='B';R[--rs]=1;R[--rs]=1;} else if(q=='B'){q='A';R[--rs]=1;R[--rs]=0;} else {S[sp++]=0;rs++;mode=0;} }
      if(rs<16){fprintf(stderr,"ovf\n");exit(1);}
    }
  }
  return 5;
}
int main(int argc,char**argv){
  int n=atoi(argv[1]); long cnt[6][8]; memset(cnt,0,sizeof cnt); char Z[64];
  for(int k=0;k<=n;k++) for(long m=0;m<(1L<<k);m++){
    for(int i=0;i<k;i++) Z[i]=(m>>i)&1;
    int g; int o=runZ(Z,k,&g,1000000000L); if(g>7)g=7; cnt[o][g]++;
    if(g>=2){printf("g=%d o=%d Z=",g,o);for(int i=0;i<k;i++)putchar(Z[i]?'b':'a');putchar('\n');}
  }
  const char*nm[6]={"retA","retB","retC","rr","gl","fuel"};
  for(int o=0;o<6;o++){printf("%s:",nm[o]);for(int g=0;g<4;g++)printf(" %ld",cnt[o][g]);printf("\n");}
  if(argc>2){ int L=atoi(argv[2]); long N=atol(argv[3]); srand(12345); static char ZZ[1<<15]; long c2[8]={0};
    for(long it=0;it<N;it++){ for(int i=0;i<L;i++) ZZ[i]=rand()&1; int g; int o=runZ(ZZ,L,&g,1000000000L); if(g>7)g=7; c2[g]++; if(o==5) printf("fuel!\n"); }
    printf("random L=%d:",L); for(int g=0;g<4;g++) printf(" %ld",c2[g]); printf("\n"); }
}
