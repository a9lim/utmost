// exhaustive: for all words of length L (first,last =1), all start modes/positions, compute left & right growth
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 1024
#define OFF 400
int c[N];
int run(int mode,int p,int lo,int hi,int *el,int *er){
  int mn=lo,mx=hi; long s=0;
  for(;;){
    s++; if(s>10000000){return 9;}
    if(mode==0){ if(p>mx){*el=lo-mn;*er=mx-hi;return 2;}
      int a=c[p],b=c[p+1];
      if(a==0){c[p+1]=1-b; if(c[p+1]&&p+1>mx)mx=p+1; p+=2;}
      else if(b==1){c[p]=0;c[p+1]=0;p-=1;}
      else {c[p+1]=1; if(p+1>mx)mx=p+1; mode=1;p-=1;}
    } else { if(p<mn){*el=lo-mn;*er=mx-hi;return 1;}
      if(c[p]==0){c[p]=1; if(p<mn)mn=p; p-=1;}
      else if(c[p-1]==1){*el=lo-mn;*er=mx-hi;return 0;}
      else if(c[p-2]==1){c[p-1]=1;c[p]=0;p-=3;}
      else {c[p-1]=1; if(p-1<mn)mn=p-1; c[p]=0; mode=0;}
    }
  }
}
int main(int argc,char**argv){
  int Lmax=atoi(argv[1]);
  for(int L=1;L<=Lmax;L++){
    int bl=0,br=0,bl0=0,blz=0; unsigned bestw=0,rw=0; int bm=0,bp=0,rm=0,rp=0;
    for(unsigned w=0; w<(1u<<L); w++){
      if(!(w&1) || !(w>>(L-1)&1)) continue;
      for(int mode=0;mode<2;mode++) for(int p=-2;p<=L+1;p++){
        memset(c,0,sizeof c); int z=0;
        for(int i=0;i<L;i++){c[OFF+i]=(w>>i)&1; z+=!c[OFF+i];}
        int el,er; int r=run(mode,OFF+p,OFF,OFF+L-1,&el,&er);
        if(r==9){printf("NONTERM L=%d w=%u\n",L,w);continue;}
        if(r<9){ if(el>bl){bl=el;bestw=w;bm=mode;bp=p;} if(er>br){br=er;rw=w;rm=mode;rp=p;} }
      }
    }
    printf("L=%2d maxleft=%d maxright=%d  (left worst w=",L,bl,br);
    for(int i=0;i<L;i++)putchar('0'+((bestw>>i)&1)); printf(" %c %d) right worst ","CA"[bm],bp); for(int i=0;i<L;i++)putchar('0'+((rw>>i)&1)); printf(" %c %d\n","CA"[rm],rp);
    fflush(stdout);
  }
}
