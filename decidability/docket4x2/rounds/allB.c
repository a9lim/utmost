// H4 macro from B at any position of any word of length n (blank elsewhere). Max rounds, rv, lv.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 8192
static unsigned char x[W];
int main(int argc,char**argv){
  int N=atoi(argv[1]);
  for(int n=1;n<=N;n++){
    int bestro=0, bestrv=0, bestlv=0; long bw1=0; int bb1=0;
    for(long w=0; w<(1L<<n); w++) for(int bpos=0;bpos<n;bpos++){
      memset(x+W/2-200,0,400+n+200); int off=W/2;
      for(int i=0;i<n;i++) x[off+i]=(w>>i)&1;
      int lo=off, hi=off+n-1, b=off+bpos, rv=0, lv=0, rounds=0;
      while(1){
        int r=b; while(x[r]) r--;
        if(r<lo) {lv++; lo=r-1;}
        x[r]=1; x[r-1]^=1;
        int k=1; while(x[r+2*k]) k++;
        int p=r+2*k;
        for(int j=r+1;j<p;j+=2) x[j]^=1;
        x[p]=1; if(p>hi){hi=p; rv++;}
        rounds++;
        if(x[p-1]) break;
        b=p-2;
        if(lo<W/2-190||hi>W/2+n+190){printf("overflow\n");exit(1);}
      }
      if(rounds>bestro){bestro=rounds;bw1=w;bb1=bpos;}
      if(rv>bestrv) bestrv=rv;
      if(lv>bestlv) bestlv=lv;
    }
    printf("%d maxrounds=%d maxrv=%d maxlv=%d  w=",n,bestro,bestrv,bestlv);
    for(int i=0;i<n;i++) putchar(i==bb1?'[':' '),putchar('0'+((bw1>>i)&1)); printf("\n"); fflush(stdout);
  }
}
