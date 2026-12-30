#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int T[4][2][3]={{{-1,0,0},{1,1,1}},{{1,-1,2},{0,1,1}},{{0,-1,1},{0,1,3}},{{1,1,0},{0,1,3}}};
static int tape[512], w[64], cntd[512];
static int L; static long cnt; static int mx[64]; static int ex[64][64];
static int visit(int q,int n){
  int pos=0; memset(cntd,0,sizeof(cntd)); cntd[0]=1;
  for(long s=0;s<100000000L;s++){
    int x=tape[pos];
    if(q==0&&x==0) return -1;
    tape[pos]=T[q][x][0]; int d=T[q][x][1]; q=T[q][x][2];
    pos+=d;
    if(d>0) cntd[pos]++;
    if(pos<0) return 0;
  }
  exit(1);
}
static void go(int i){
  if(i<0){
    cnt++;
    for(int q=0;q<4;q+=3){
      memset(tape,0,sizeof(tape)); memcpy(tape,w,sizeof(int)*L);
      visit(q,L);
      for(int d=0;d<L+6;d++) if(cntd[d]>mx[d]){mx[d]=cntd[d]; memcpy(ex[d],w,sizeof(int)*L);}
    }
    return;
  }
  w[i]=1; go(i-1);
  if(w[i+1]==1){ w[i]=0; go(i-1); }
}
int main(int argc,char**argv){
  L=atoi(argv[1]); w[L-1]=1; go(L-2);
  printf("L=%d: max commands per depth:",L);
  for(int d=0;d<L+6;d++) printf(" %d",mx[d]); printf("\n");
}
