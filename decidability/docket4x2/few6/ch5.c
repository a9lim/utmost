// #5 1LA0LB_1RC0LA_0RD1RA_1RB---: max visit chain over all words of length n (last cell 1). few6 lane.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 4096
#define OFF 1024
static unsigned char tp[W];
// trans: [q][x] -> write, dir, next ; -1 halt
static int wr[4][2]={{1,0},{1,0},{0,1},{1,-1}};
static int dr[4][2]={{-1,-1},{1,-1},{1,1},{1,0}};
static int nx[4][2]={{0,1},{2,0},{3,0},{1,-1}};
int main(int argc,char**argv){
  int n=atoi(argv[1]); long maxsteps=atol(argv[2]);
  int best=0; long hist[64]={0};
  for(long w=0; w<(1L<<(n-1)); w++){
    memset(tp,0,W);
    int hi=OFF+n;
    for(int i=0;i<n-1;i++) tp[OFF+1+i]=(w>>i)&1;
    tp[OFF+n]=1;
    int pos=OFF, q=1, lo=OFF, visits=0; long t=0; int outcome=0;
    while(t<maxsteps){
      int x=tp[pos];
      if(q==3&&x==1){outcome=1;break;}
      int a=wr[q][x],d=dr[q][x],nq=nx[q][x];
      tp[pos]=a; pos+=d; q=nq; t++;
      if(pos<lo){ lo=pos; if(q==1){visits++;} else if(q==0){outcome=2;break;} }
      if(pos>hi){ hi=pos; if(q==1&&tp[pos]==0){outcome=3;break;} }
      if(pos<2||pos>W-3){outcome=4;break;}
    }
    if(t>=maxsteps) outcome=5;
    if(visits>best){best=visits; fprintf(stderr,"n=%d visits=%d word=",n,visits); for(int i=0;i<n;i++) fprintf(stderr,"%d",tp[0]*0+((i<n-1)?(int)((w>>i)&1):1)); fprintf(stderr," outcome=%d t=%ld\n",outcome,t);}
    if(outcome==5) {fprintf(stderr,"TIMEOUT w=%ld\n",w);}
    hist[visits<63?visits:63]++;
  }
  printf("n=%d best=%d hist:",n,best); for(int i=0;i<=best;i++) printf(" %ld",hist[i]); printf("\n");
}
