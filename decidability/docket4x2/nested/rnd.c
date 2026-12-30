#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int T[4][2][3]={{{-1,0,0},{1,1,1}},{{1,-1,2},{0,1,1}},{{0,-1,1},{0,1,3}},{{1,1,0},{0,1,3}}};
static int tape[4096], w[1024];
static unsigned long long s=88172645463325252ULL;
static unsigned long long xr(){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
static int visit(int q,int n,long *steps){
  int pos=0, ext=n;
  for(long t=0;t<2000000000L;t++){
    int x=tape[pos];
    if(q==0&&x==0){*steps=t; return -1;}
    tape[pos]=T[q][x][0]; int d=T[q][x][1]; q=T[q][x][2];
    if(tape[pos]&&pos>=ext) ext=pos+1;
    pos+=d;
    if(pos<0){*steps=t; return ext;}
  }
  printf("LONG\n"); exit(1);
}
int main(int argc,char**argv){
  int L=atoi(argv[1]); long N=atol(argv[2]); int mode=argc>3?atoi(argv[3]):0;
  int hist[64]={0}; long maxsteps=0;
  for(long it=0;it<N;it++){
    // random no-00 word, far cell 1; mode 1: bias toward 1s
    w[L-1]=1;
    for(int i=L-2;i>=0;i--){ if(w[i+1]==0) w[i]=1; else { int p = mode? (xr()%4!=0) : (xr()&1); w[i]=p; } }
    for(int q=0;q<4;q+=3){
      memset(tape,0,sizeof(int)*(L+200)); memcpy(tape,w,sizeof(int)*L);
      long st; int e=visit(q,L,&st); if(st>maxsteps) maxsteps=st;
      if(e>=0){ hist[e-L]++; if(e-L>=5){ printf("growth %d: ",e-L); for(int i=L-1;i>=0;i--) printf("%d",w[i]); printf(" q=%d\n",q);} }
    }
  }
  printf("L=%d N=%ld mode=%d growth hist:",L,N,mode); for(int g=0;g<8;g++) printf(" %d",hist[g]); printf(" maxsteps %ld\n",maxsteps);
}
