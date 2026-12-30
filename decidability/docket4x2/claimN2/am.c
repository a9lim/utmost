// abstract machine for #12's Claim N recursion; enumerate all v of length n (normalized: last bit 1)
// tape model: stack frames S (a=0,b=1) and right word as char array.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXL 4096
static char S[MAXL]; static int sp;
static char R[2*MAXL]; static int rs, re; // right word R[rs..re)
// returns outcome code: 0 ret A,1 ret B,2 ret C, 3 rr, 4 glider, 5 fuel ; *gr = growths
int run(const char *v, int n, int *gr, long maxsteps){
  sp=0; rs=MAXL; re=MAXL; for(int i=0;i<n;i++) R[re++]=v[i];
  while(re>rs && R[re-1]==0) re--;
  int mode=0; char q='B'; *gr=0;
  for(long t=0;t<maxsteps;t++){
    if(mode==0){ // particle reading R[rs..re)
      int len=re-rs;
      if(len==0) return 3;
      if(len==4 && R[rs]==1&&R[rs+1]==1&&R[rs+2]==0&&R[rs+3]==1) return 4;
      if(R[rs]==0){ S[sp++]=0; rs++; continue; }
      if(len>=2 && R[rs+1]==1){ S[sp++]=1; rs+=2; continue; }
      // 10.. or 1
      if(len==1){ (*gr)++; rs++; } else { rs+=2; }
      // prepend 1101
      R[--rs]=1; R[--rs]=0; R[--rs]=1; R[--rs]=1;
      mode=1; q='B'; continue;
    } else {
      if(sp==0) return q=='A'?0:(q=='B'?1:2);
      char f=S[--sp];
      if(f==0){
        if(q=='A'){ q='B'; R[--rs]=0; }
        else if(q=='B'){ q='C'; R[--rs]=1; }
        else { q='B'; R[--rs]=1; }
      } else {
        if(q=='A'){ q='B'; R[--rs]=1; R[--rs]=1; }
        else if(q=='B'){ q='A'; R[--rs]=1; R[--rs]=0; }
        else { // relaunch: w=R starts with 1
          if(R[rs]!=1){ fprintf(stderr,"bad\n"); exit(1);} 
          S[sp++]=0; rs++; mode=0; }
      }
      if(rs<16){ fprintf(stderr,"overflow\n"); exit(1);} 
    }
  }
  return 5;
}
int main(int argc,char**argv){
  int n=atoi(argv[1]); long cnt[6][8]; memset(cnt,0,sizeof cnt);
  char v[64]; int maxg=0;
  for(long m=0;m<(1L<<(n-1));m++){
    for(int i=0;i<n-1;i++) v[i]=(m>>i)&1; v[n-1]=1;
    int g; int o=run(v,n,&g,100000000L);
    if(g>7) g=7;
    cnt[o][g]++;
    if((o<=2 && g>=2) || g>=3){ if(g>maxg || 1){ static int shown=0; if(shown<5){ printf("o=%d g=%d v=",o,g); for(int i=0;i<n;i++) putchar('0'+v[i]); putchar('\n'); shown++;} } }
  }
  const char*nm[6]={"retA","retB","retC","rr","gl","fuel"};
  for(int o=0;o<6;o++){ printf("%s:",nm[o]); for(int g=0;g<8;g++) printf(" %ld",cnt[o][g]); printf("\n"); }
}
