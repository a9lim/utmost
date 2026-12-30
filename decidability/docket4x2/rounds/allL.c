// H4 macro, start: B on last cell of L (L ends in 1), then 0 1, R empty. Exhaustive over L of length n.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 4096
static unsigned char x[W];
int main(int argc,char**argv){
  int N=atoi(argv[1]);
  for(int n=1;n<=N;n++){
    int best=-1,bestl=-1; long bw=0; int bestr=0;
    for(long w=0; w<(1L<<(n-1)); w++){
      memset(x,0,W); int off=W/2;
      for(int i=0;i<n-1;i++) x[off+i]=(w>>i)&1;
      x[off+n-1]=1; x[off+n]=0; x[off+n+1]=1;
      int lo=off, hi=off+n+1, b=off+n-1, rv=0, lv=0, rounds=0;
      while(1){
        int r=b; while(x[r]) r--;
        if(r<lo) {lv++; }
        x[r]=1; x[r-1]^=1; if(r-1<lo) lo=r-1; if (x[lo]==0) {/*keep*/}
        int k=1; while(x[r+2*k]) k++;
        int p=r+2*k;
        for(int j=r+1;j<p;j+=2) x[j]^=1;
        x[p]=1; if(p>hi){hi=p; rv++;}
        rounds++;
        if(x[p-1]) break;
        b=p-2;
        if(lo<10||hi>W-10){printf("overflow\n");exit(1);}
      }
      // lo tracking: lo = min position ever written 1; good enough
      if(rv>best || (rv==best && lv>bestl)){best=rv;bestl=lv;bw=w;bestr=rounds;}
    }
    printf("%d rv=%d lv=%d rounds=%d L=",n,best,bestl,bestr);
    for(int i=0;i<n-1;i++) putchar('0'+((bw>>i)&1)); printf("1\n"); fflush(stdout);
  }
}
