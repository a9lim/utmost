// H4 macro from B at position bpos of word w (length n). Count left visits before first right visit,
// left/right visits after. Random words. Report maxima.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1<<16)
static unsigned char x[W];
int main(int argc,char**argv){
  int n=atoi(argv[1]); long trials=atol(argv[2]); int bmax=atoi(argv[3]); srand(atoi(argv[4]));
  int m1=0,m2=0,m3=0; 
  for(long t=0;t<trials;t++){
    int off=W/2; memset(x+off-4000,0,8000+n);
    for(int i=0;i<n;i++) x[off+i]=rand()&1;
    int bpos=rand()%bmax; if(bpos>=n) bpos=n-1;
    int lo=off, hi=off+n-1, b=off+bpos, l1=0,l2=0,r2=0, seenR=0;
    while(1){
      int r=b; while(x[r]) r--;
      if(r<lo){ if(seenR) l2++; else l1++; lo=r-1;}
      x[r]=1; x[r-1]^=1;
      int k=1; while(x[r+2*k]) k++;
      int p=r+2*k;
      for(int j=r+1;j<p;j+=2) x[j]^=1;
      x[p]=1; if(p>hi){hi=p; seenR=1; r2++;}
      if(x[p-1]) break;
      b=p-2;
      if(lo<off-3900||hi>off+n+3900){printf("overflow\n");exit(1);}
    }
    if(l1>m1){m1=l1;} if(l2>m2) m2=l2; if(r2>m3) m3=r2;
  }
  printf("n=%d: max left visits before first right %d, after %d; right visits %d\n",n,m1,m2,m3);
}
