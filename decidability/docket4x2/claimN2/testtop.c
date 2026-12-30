#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXL (1<<16)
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
    }
  }
  return 5;
}
int main(int argc,char**argv){
  int n=atoi(argv[1]); const char*top=argv[2]; int tl=strlen(top); char Z[128]; long cnt[6][3]; memset(cnt,0,sizeof cnt);
  for(int k=0;k<=n;k++) for(long m=0;m<(1L<<k);m++){
    for(int i=0;i<k;i++) Z[i]=(m>>i)&1;
    for(int i=0;i<tl;i++) Z[k+i]=top[i]=='b';
    int g; int o=runZ(Z,k+tl,&g,100000000L); if(g>2)g=2; cnt[o][g]++;
    if(g>=1 && cnt[o][g]<=3){printf("grow o=%d Y=",o); for(int i=0;i<k;i++)putchar(Z[i]?'b':'a'); printf("\n");}
  }
  const char*nm[6]={"retA","retB","retC","rr","gl","fuel"};
  printf("top %s:",top); for(int o=0;o<6;o++) printf(" %s=%ld/%ld",nm[o],cnt[o][0],cnt[o][1]+cnt[o][2]); printf("\n");
}
