#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int T[4][2][3]={{{-1,0,0},{1,1,1}},{{1,-1,2},{0,1,1}},{{0,-1,1},{0,1,3}},{{1,1,0},{0,1,3}}};
static int tape[512], w[64], init[512]; static int L;
static long long S1[100]; // S1[l] = number of no-00 strings of length l with top bit 1 (l>=1)
static long long rk(int *t,int lo,int hi){ // tail cells lo..hi-1 (hi exclusive = extent), lsb at lo; S-word assumed
  int n=hi-lo; while(n>0 && t[lo+n-1]==0) n--;
  if(n==0) return 0;
  long long r=0; for(int l=1;l<n;l++) r+=S1[l];
  for(int i=n-2;i>=0;i--) if(t[lo+i]==1 && t[lo+i+1]==1) r+= (i==0)?1:S1[i];
  return r+1;
}
static int visit(int q,int n){
  int pos=0, ext=n;
  for(long s=0;s<100000000L;s++){
    int x=tape[pos];
    if(q==0&&x==0) return -1;
    tape[pos]=T[q][x][0]; int d=T[q][x][1]; q=T[q][x][2];
    if(tape[pos]&&pos>=ext) ext=pos+1;
    pos+=d;
    if(pos<0) return ext;
  }
  exit(1);
}
static long long mx[64]; static int ex[64][64];
static void go(int i){
  if(i<0){
    for(int q=0;q<4;q+=3){
      memset(tape,0,sizeof(int)*(L+100)); memcpy(tape,w,sizeof(int)*L);
      int e=visit(q,L); if(e<0) continue;
      for(int m=1;m<=L;m++){
        long long d=rk(tape,L-m,e)-rk(w,L-m,L);
        if(d>mx[m]){mx[m]=d; memcpy(ex[m],w,sizeof(int)*L);}
      }
    }
    return;
  }
  w[i]=1; go(i-1);
  if(w[i+1]==1){ w[i]=0; go(i-1); }
}
int main(int argc,char**argv){
  S1[1]=1; S1[2]=2; for(int i=3;i<100;i++) S1[i]=S1[i-1]+S1[i-2];
  L=atoi(argv[1]); w[L-1]=1; go(L-2);
  printf("L=%d max rank increase of far m-tail, m=1..:",L);
  for(int m=1;m<=L;m++) printf(" %lld",mx[m]); printf("\n");
}
