// R-empty starts (B on last cell of L, then 0 1): max rv among runs with no left visit, and among runs with lv=k.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 8192
static unsigned char x[W];
int main(int argc,char**argv){
  int N=atoi(argv[1]);
  for(int n=2;n<=N;n++){
    int best[8]={0}; long bw[8]={0};
    for(long w=0; w<(1L<<(n-1)); w++){
      int off=W/2; memset(x+off-400,0,800+n);
      for(int i=0;i<n-1;i++) x[off+i]=(w>>i)&1;
      x[off+n-1]=1; x[off+n]=0; x[off+n+1]=1;
      int lo=off; while(!x[lo]) lo++;
      int hi=off+n+1, b=off+n-1, rv=0, lv=0;
      while(1){
        int r=b; while(x[r]) r--;
        if(r<lo){lv++;}
        x[r]=1; x[r-1]^=1; if(r-1<lo && x[r-1]) lo=r-1; if(r<lo) lo=r;
        int k=1; while(x[r+2*k]) k++;
        int p=r+2*k;
        for(int j=r+1;j<p;j+=2) x[j]^=1;
        x[p]=1; if(p>hi){hi=p; rv++;}
        if(x[p-1]) break;
        b=p-2;
      }
      if(lv>7) lv=7;
      if(rv>best[lv]){best[lv]=rv;bw[lv]=w;}
    }
    printf("n=%d rv by lv:",n); for(int k=0;k<6;k++) printf(" %d",best[k]);
    printf("  lv0 worst L="); for(int i=0;i<n-1;i++) putchar('0'+((bw[0]>>i)&1)); printf("1\n"); fflush(stdout);
  }
}
