#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// M1 left visits; T[q][x]={write,dir(+1 deeper),next}; A0 halt
static const int T[4][2][3]={{{-1,0,0},{1,1,1}},{{1,-1,2},{0,1,1}},{{0,-1,1},{0,1,3}},{{1,1,0},{0,1,3}}};
static int tape[512], w[64];
static int L; static int maxg[4]; static int best[4][64]; static long cnt; static int maxfar[4];
static int visit(int q,int n,int *far){
  int pos=0, ext=n; *far=0;
  for(long s=0;s<100000000L;s++){
    int x=tape[pos];
    if(q==0&&x==0) return -1;
    tape[pos]=T[q][x][0]; int d=T[q][x][1]; q=T[q][x][2];
    if(tape[pos]&&pos>=ext) ext=pos+1;
    pos+=d;
    if(d>0 && pos==n-1) (*far)++;
    if(pos<0) return ext;
  }
  fprintf(stderr,"long\n"); exit(1);
}
static void go(int i){ // fill w[i..L-1]; w[L-1]=1 fixed, building from far end down: i = next index to fill (descending)
  if(i<0){
    cnt++;
    for(int q=0;q<4;q+=1){ if(q==2) continue;
      memset(tape,0,sizeof(tape)); memcpy(tape,w,sizeof(int)*L);
      int far; int e=visit(q,L,&far);
      if(far>maxfar[q]) maxfar[q]=far;
      if(e>=0 && e-L>maxg[q]){maxg[q]=e-L; memcpy(best[q],w,sizeof(int)*L);}
    }
    return;
  }
  w[i]=1; go(i-1);
  if(w[i+1]==1){ w[i]=0; go(i-1); }
}
int main(int argc,char**argv){
  L=atoi(argv[1]); for(int q=0;q<4;q++){maxg[q]=-9;maxfar[q]=0;}
  w[L-1]=1; go(L-2);
  printf("L=%d words=%ld",L,cnt);
  const char*nm="ABCD";
  for(int q=0;q<4;q++){ if(q==2) continue; printf("  %c:g=%d far=%d ",nm[q],maxg[q],maxfar[q]); if(maxg[q]>0){for(int i=L-1;i>=0;i--) printf("%d",best[q][i]);} }
  printf("\n");
}
