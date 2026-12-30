// (***): every growth round lands at <= R0-1, or the next round escapes. R0 = max(rightmost 1, head) at start. All runs.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 400
#define SZ 1200
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static char c[SZ];
int main(int argc,char**argv){
  int L=atoi(argv[1]); long iters=atol(argv[2]); int sh=atoi(argv[3]); rs+=argc>4?atol(argv[4]):0;
  long hist[64]={0}; long bad=0, badesc=0, tot=0; int shown=0;
  for(long it=0;it<iters;it++){
    memset(c,0,SZ); int len=1+xr()%L; for(int i=0;i<len;i++) c[OFF+i]=xr()&1;
    int r=OFF+len-1; while(r>OFF&&!c[r])r--;
    int mode=xr()&1, p=OFF+xr()%len; int R0=r>p?r:p; if(R0>r) r=R0; int grew=0, pend=0, pendu=0;
    for(int t=0;t<50000;t++){
      if(p<3||p>SZ-4)break;
      if(mode){
        if(!c[p]){ int any=0; for(int k=p+2;k<SZ;k++) if(c[k]){any=1;break;} if(!any){ if(pend){badesc++;} pend=0; break;} c[p+1]^=1; p+=2; }
        else if(c[p+1]){ c[p]=c[p+1]=0; p--; }
        else { c[p+1]=1; if(p+1>r){ r=p+1; grew=1;} mode=0; p--; }
      } else {
        if(!c[p]){ int any=0; for(int k=p-1;k>=0;k--) if(c[k]){any=1;break;} if(!any) break; c[p]=1; p--; continue; }
        if(c[p-1]){ break; }
        c[p-1]=1; c[p]=0;
        if(c[p-2]) { p-=3; }
        else { mode=1;
          if(pend){ bad++; pend=0; if(shown<10){shown++; printf("bad: growth round landed at %+d, next round did not escape\n", pendu);} }
          if(grew){ tot++; int d=p-R0; hist[(d+40)<0?0:(d+40>63?63:d+40)]++; if(d> -1-sh) { pend=1; pendu=d; } }
          grew=0; }
      }
    }
  }
  printf("growth rounds %ld, landed > R0-1-%d and next round not escaping: %ld, landed there and escaped: %ld\n", tot, sh, bad, badesc);
  for(int i=0;i<64;i++) if(hist[i]) printf("%+d:%ld ", i-40, hist[i]); printf("\n");
}
