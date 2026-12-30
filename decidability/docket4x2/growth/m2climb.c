// Hill-climb for C1 counterexamples on M2 (---1LB_0RC1RD_1RB0LC_1LA0LD), right side.
// A B visit on 00x (x near-first); X = most cells past 00x's far end the visit writes a 1 on.
// Objective: 4X - LAM R(x) (LAM=4: C1 says obj <= 4).  Usage: m2climb SEED MAXLEN ITERS [restarts [LAM]]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define TP 8192
static unsigned char tape[TP];
static unsigned long long rng;
static unsigned rnd(void){ rng^=rng<<13; rng^=rng>>7; rng^=rng<<17; return (unsigned)(rng>>11); }
// returns X, sets *res: 0 return, 1 escape, 2 halt, 3 fuel
static int visit(const unsigned char*x,int n,int*res,long*steps){
  int L=n+2; memset(tape,0,L+600);
  for(int i=0;i<n;i++) tape[2+i]=x[i];
  int far=L-1; while(far>=0&&!tape[far]) far--;
  int far0=far, maxf=far, pos=0, q=1; long st=0; // q: 0=A 1=B 2=C 3=D
  while(1){
    if(++st>20000000){*res=3;break;}
    int c=tape[pos];
    if(q==0){ if(c==0){*res=2;break;} tape[pos]=1; pos--; q=1; }
    else if(q==1){ if(c==0){ pos++; q=2; } else { pos++; q=3; } }
    else if(q==2){ if(c==0){ tape[pos]=1; if(pos>far) far=pos; if(pos>maxf) maxf=pos; pos++; q=1; } else { tape[pos]=0; if(pos==far){ while(far>=0&&!tape[far]) far--; } pos--; q=2; } }
    else { if(c==0){ tape[pos]=1; if(pos>far) far=pos; if(pos>maxf) maxf=pos; pos--; q=0; } else { tape[pos]=0; if(pos==far){ while(far>=0&&!tape[far]) far--; } pos--; q=3; } }
    if(pos<0){*res=0;break;}
    if(pos>=TP-8){*res=3;break;}
    if((q==1||q==2)&&pos>far){*res=1;break;}
  }
  *steps=st; return maxf-far0;
}
static int runs1(const unsigned char*x,int n){int r=0;for(int i=0;i<n;i++) if(x[i]&&(i==0||!x[i-1])) r++; return r;}
static int LAM=4; // objective 4X - LAM*R (LAM=4: C1 excess times 4)
static int score(const unsigned char*x,int n,int*X,int*res){ long st; *X=visit(x,n,res,&st); if(*res==3) return 100000; return 4**X-LAM*runs1(x,n); }
int main(int argc,char**argv){
  rng=strtoull(argv[1],0,10)*2654435761ULL+12345; int MAXN=atoi(argv[2]); long IT=atol(argv[3]); int RS=argc>4?atoi(argv[4]):1; if(argc>5) LAM=atoi(argv[5]);
  unsigned char cur[1024], nw[1024]; int globalbest=-99;
  for(int r=0;r<RS;r++){
    int n=8+rnd()%(MAXN-8); for(int i=0;i<n;i++) cur[i]=(rnd()%3==0); cur[n-1]=1;
    int X,res; int s=score(cur,n,&X,&res);
    for(long it=0;it<IT;it++){
      int m=n; memcpy(nw,cur,n);
      int op=rnd()%5;
      if(op==0){ int i=rnd()%m; nw[i]^=1; }
      else if(op==1 && m<MAXN){ int i=rnd()%(m+1); memmove(nw+i+1,nw+i,m-i); nw[i]=rnd()&1; m++; }
      else if(op==2 && m>4){ int i=rnd()%m; memmove(nw+i,nw+i+1,m-i-1); m--; }
      else if(op==3){ int i=rnd()%m, j=rnd()%m; unsigned char t=nw[i]; nw[i]=nw[j]; nw[j]=t; }
      else { int i=rnd()%m; int k=1+rnd()%4; for(int j=i;j<i+k&&j<m;j++) nw[j]^=1; }
      while(m>1&&!nw[m-1]) m--;
      int X2,res2; int s2=score(nw,m,&X2,&res2);
      if(s2>100000-1){ printf("FUEL n=%d ",m); for(int i=0;i<m;i++) putchar('0'+nw[i]); printf("\n"); fflush(stdout); }
      if(s2>=s || (rnd()%200==0)){ memcpy(cur,nw,m); n=m; s=s2; X=X2; }
      if(s>globalbest){ globalbest=s; printf("best obj=%d X=%d n=%d R=%d ",s,X,n,runs1(cur,n)); for(int i=0;i<n;i++) putchar(cur[i]?'1':'.'); printf("\n"); fflush(stdout); }
    }
  }
  return 0;
}
