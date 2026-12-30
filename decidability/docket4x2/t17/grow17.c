#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 2048
#define OFF 900
int c[N];
// returns outcome: 0 halt 1 closedA 2 closedD 9 run ; tracks growth
int run(int mode,int p,int lo,int hi,int *rg,int *lg,long *steps){
  int mn=lo,mx=hi; long s=0; *rg=0;*lg=0;
  for(;;){
    s++; if(s>5000000){*steps=s;return 9;}
    if(p<5||p>N-5){*steps=s;return 8;}
    if(mode==0){ // A
      if(p<mn){*steps=s;return 1;}
      if(c[p]==0){c[p]=1; if(p>mx){mx=p;} p--; }
      else if(c[p-1]==1){*steps=s;return 0;}
      else if(c[p-2]==0){c[p-2]=1;c[p-1]=1;c[p]=0; if(p-2<mn)mn=p-2; p-=3;}
      else {c[p-2]=0; mode=1; p++;}
    } else { // D, c[p-1]==1
      if(p>mx){*steps=s;return 2;}
      if(p==mx && c[p]==1 && c[p-2]==0 && c[p-3]==1){*steps=s;return 3;}
      if(c[p]==0){c[p-1]=0;c[p]=1; p++;}
      else if(c[p+1]==0){c[p]=0; mode=0; p+=2;}
      else {c[p]=0; p+=2;}
    }
    // recompute bounds lazily: mn/mx are support bounds (approx: mx grows when writing 1 beyond)
    if(mode==0 && p>mx){} 
    int g=mx-hi; if(g>*rg)*rg=g; int h=lo-mn; if(h>*lg)*lg=h;
  }
}
int main(int argc,char**argv){
  int Lmax=atoi(argv[1]);
  for(int L=1;L<=Lmax;L++){
    int worst=0,worstl=0; long maxs=0; unsigned ww=0; int wm=0,wp=0; long cnt[10]={0};
    for(unsigned w=0; w<(1u<<L); w++){
      if(!(w&1) || !(w>>(L-1)&1)) continue;
      for(int mode=0;mode<2;mode++) for(int p=-1;p<=L+1;p++){
        if(mode==1 && (p<1 || !((w>>(p-1))&1))) continue;
        memset(c,0,sizeof c);
        for(int i=0;i<L;i++){c[OFF+i]=(w>>i)&1;}
        int rg,lg; long st;
        int o=run(mode,OFF+p,OFF,OFF+L-1,&rg,&lg,&st);
        cnt[o]++;
        if(rg>worst){worst=rg;ww=w;wm=mode;wp=p;}
        if(lg>worstl)worstl=lg;
        if(st>maxs)maxs=st;
      }
    }
    printf("L=%d rightgrow %d leftgrow %d maxsteps %ld  halt %ld closA %ld closD %ld cyc6 %ld run %ld off %ld  worst ",L,worst,worstl,maxs,cnt[0],cnt[1],cnt[2],cnt[3],cnt[9],cnt[8]);
    for(int i=0;i<L;i++)putchar('0'+((ww>>i)&1)); printf(" %c %d\n",wm?'D':'A',wp);
  }
}
