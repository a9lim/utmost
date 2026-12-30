// from (Y, B, (001)^s 11011 (1101)^j): count growths (no marker)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXL (1<<16)
static char S[MAXL]; static int sp; static char R[2*MAXL]; static int rs,re;
int run(const char*Y,int ny,const char*w0,long maxsteps,int*gr){
  sp=0; for(int i=0;i<ny;i++) S[sp++]=Y[i];
  rs=MAXL; re=MAXL; int L=strlen(w0); for(int i=0;i<L;i++) R[re++]=w0[i]-'0';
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
  int n=atoi(argv[1]); const char*w0=argv[2]; char Y[64]; long cnt[6][2]; memset(cnt,0,sizeof cnt); long ex=-1; int exk=0;
  for(int k=0;k<=n;k++) for(long m=0;m<(1L<<k);m++){
    for(int i=0;i<k;i++) Y[i]=(m>>i)&1;
    int g; int o=run(Y,k,w0,100000000L,&g); cnt[o][g>0]++; if(g>0&&ex<0){ex=m;exk=k;}
  }
  long G=0; for(int o=0;o<6;o++) G+=cnt[o][1];
  printf("%s: grow %ld (rr %ld gl %ld ret %ld)", w0, G, cnt[3][0], cnt[4][0], cnt[0][0]+cnt[1][0]+cnt[2][0]);
  if(ex>=0){printf(" e.g. Y="); for(int i=0;i<exk;i++) putchar((ex>>i)&1?'b':'a');} printf("\n");
}
