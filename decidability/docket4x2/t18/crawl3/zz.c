// after the first growth: at round ends, track final run L and whether the two cells before the final run are "00";
// count rounds ending with L decreased (non-growth) while previous L even>=4; and how 00-before-final arises/ends
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 400
#define SZ 1200
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static char c[SZ];
int fin(int *s0){ int rr=SZ-1; while(rr>0&&!c[rr]) rr--; int s=rr; while(s>0&&c[s-1]) s--; *s0=s; return rr-s+1; }
int main(int argc,char**argv){
  int L=atoi(argv[1]); long iters=atol(argv[2]); rs+=argc>3?atol(argv[3]):0;
  long dec_even[2]={0}, zz_rounds[2]={0}, zz_next_notesc[2]={0}, runs_with_zz[2]={0};
  int shown=0;
  for(long it=0;it<iters;it++){
    memset(c,0,SZ); int len=1+xr()%L; for(int i=0;i<len;i++) c[OFF+i]=xr()&1;
    int r=OFF+len-1; while(r>OFF&&!c[r])r--;
    int mode=xr()&1, p=OFF+xr()%len; if(p>r) r=p; int ng=0, halted=0;
    int lastL=-1, lastzz=0; long de=0, zr=0, zn=0; int anyzz=0;
    for(int t=0;t<50000;t++){
      if(p<3||p>SZ-4)break;
      if(mode){
        if(!c[p]){ int any=0; for(int k=p+2;k<SZ;k++) if(c[k]){any=1;break;} if(!any){ break;} c[p+1]^=1; p+=2; }
        else if(c[p+1]){ c[p]=c[p+1]=0; p--; }
        else { c[p+1]=1; if(p+1>r){ r=p+1; ng++; } mode=0; p--; }
      } else {
        if(!c[p]){ int any=0; for(int k=p-1;k>=0;k--) if(c[k]){any=1;break;} if(!any) break; c[p]=1; p--; continue; }
        if(c[p-1]){ halted=1; break; }
        c[p-1]=1; c[p]=0;
        if(c[p-2]) { p-=3; }
        else { mode=1; int s; int Lf=fin(&s); int zz = (!c[s-1] && !c[s-2]);
          if(ng>=1){
            if(lastL>=4 && lastL%2==0 && Lf<lastL) de++;
            if(zz){ zr++; anyzz=1; }
            if(lastzz && zz) zn++;
          }
          lastL=Lf; lastzz=zz; }
      }
    }
    dec_even[halted]+=de; zz_rounds[halted]+=zr; zz_next_notesc[halted]+=zn; runs_with_zz[halted]+=anyzz;
  }
  for(int h=0;h<2;h++) printf("%s: L decreased from even>=4: %ld; rounds ending with 00 before final run: %ld (in %ld runs); consecutive such rounds: %ld\n", h?"halting":"other", dec_even[h], zz_rounds[h], runs_with_zz[h], zz_next_notesc[h]);
}
