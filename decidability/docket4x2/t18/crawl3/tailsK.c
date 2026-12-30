// window [R0-K, rightmost 1] at canonical points after the first growth with u < R0-K-1 (head outside); unique words
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 400
#define SZ 1200
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static char c[SZ];
int main(int argc,char**argv){
  int L=atoi(argv[1]); long iters=atol(argv[2]); int K=atoi(argv[3]); rs+=argc>4?atol(argv[4]):0;
  for(long it=0;it<iters;it++){
    memset(c,0,SZ); int len=1+xr()%L; for(int i=0;i<len;i++) c[OFF+i]=xr()&1;
    int r=OFF+len-1; while(r>OFF&&!c[r])r--;
    int mode=xr()&1, p=OFF+xr()%len; int R0=r>p?r:p; if(R0>r) r=R0; int ng=0;
    for(int t=0;t<50000;t++){
      if(p<3||p>SZ-4)break;
      if(mode){
        if(!c[p]){ int any=0; for(int k=p+2;k<SZ;k++) if(c[k]){any=1;break;} if(!any) break; c[p+1]^=1; p+=2; }
        else if(c[p+1]){ c[p]=c[p+1]=0; p--; }
        else { c[p+1]=1; if(p+1>r){ r=p+1; ng++; } mode=0; p--; }
      } else {
        if(!c[p]){ int any=0; for(int k=p-1;k>=0;k--) if(c[k]){any=1;break;} if(!any) break; c[p]=1; p--; continue; }
        if(c[p-1]){ break; }
        c[p-1]=1; c[p]=0;
        if(c[p-2]) { p-=3; }
        else { mode=1; if(ng>=1 && p < R0-K-1){ int rr=SZ-1; while(!c[rr]) rr--; for(int k=R0-K;k<=rr;k++){ putchar('0'+c[k]);} printf(" %d\n", rr-R0); } }
      }
    }
  }
}
