#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int T[4][2][3]={{{-1,0,0},{1,1,1}},{{1,-1,2},{0,1,1}},{{0,-1,1},{0,1,3}},{{1,1,0},{0,1,3}}};
static int tape[512], w[64]; static int L;
static int tab[40][40]; // tab[m][J] = max growth over words with J joints in last m cells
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
static void go(int i){
  if(i<0){
    for(int q=0;q<4;q+=3){
      memset(tape,0,sizeof(int)*(L+100)); memcpy(tape,w,sizeof(int)*L);
      int e=visit(q,L); if(e<0) continue; int g=e-L;
      for(int m=2;m<=L && m<40;m++){
        int J=0; for(int c=L-m;c<L-1;c++) if(w[c]&&w[c+1]) J++;
        if(g>tab[m][J]) tab[m][J]=g;
      }
    }
    return;
  }
  w[i]=1; go(i-1);
  if(w[i+1]==1){ w[i]=0; go(i-1); }
}
int main(int argc,char**argv){
  L=atoi(argv[1]); memset(tab,-1,sizeof(tab)); w[L-1]=1; go(L-2);
  for(int m=2;m<=L&&m<40;m+=1){ printf("m=%2d:",m); for(int J=0;J<m;J++) printf(" %2d",tab[m][J]); printf("\n"); }
}
