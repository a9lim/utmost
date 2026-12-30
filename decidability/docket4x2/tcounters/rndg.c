// random/structured long words: max in-visit growth for M2 right visits
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned char tape[1<<16];
int tw[4][2]={{-1,1},{0,1},{1,0},{1,0}}, td[4][2]={{0,-1},{1,1},{1,-1},{-1,-1}}, tq[4][2]={{-1,1},{2,3},{1,2},{0,3}};
int visit(int q, unsigned char*w, int n, long*steps, int*grow){
  memset(tape,0,n+1000);
  memcpy(tape+1,w,n);
  int pos=1,hi=n,maxpos=n; long st=0;
  while(1){
    int c=tape[pos];
    if(q==0&&c==0) return -2;
    tape[pos]=tw[q][c]; if(tape[pos]&&pos>maxpos) maxpos=pos;
    int d=td[q][c]; q=tq[q][c]; pos+=d; st++;
    if(pos<1){*steps=st;*grow=maxpos-n;return q;}
    if(pos>hi) hi=pos;
    if(q==1||q==2){int allz=1; for(int k=pos;k<=hi+1;k++) if(tape[k]){allz=0;break;} if(allz) return -3;}
    if(pos>n+900) return -4;
  }
}
int main(int argc,char**argv){
  long trials=atol(argv[1]); int n=atoi(argv[2]); srand(atoi(argv[3]));
  unsigned char w[8192]; int best=-99; long beststeps=0;
  for(long tr=0;tr<trials;tr++){
    // structured: blocks of zeros of random length and random short 1-patterns
    int len=0; int mode=rand()%3;
    while(len<n){
      if(mode==0){ w[len++]=rand()&1; }
      else { int z=rand()%(mode==1?8:30); for(int i=0;i<z&&len<n;i++) w[len++]=0; int b=1+rand()%6; for(int i=0;i<b&&len<n;i++) w[len++]=(rand()%4)?1:0; }
    }
    w[n-1]=1;
    for(int q=1;q<=2;q++){ long st; int g; int r=visit(q,w,n,&st,&g);
      if(r==-4){printf("fuel/runaway!\n");}
      if(r>=0){ if(g>best){best=g; printf("growth %d steps %ld q%d: ",g,st,q); for(int i=0;i<n;i++) putchar('0'+w[i]); printf("\n"); fflush(stdout);} if(st>beststeps) beststeps=st; }
    }
  }
  printf("best growth %d, max steps %ld\n",best,beststeps);
}
