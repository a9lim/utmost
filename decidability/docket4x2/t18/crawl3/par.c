// final-run length L (last run of 1s) at round ends; check parity changes between growth rounds, and growth after even L>=4
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 400
#define SZ 1200
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static char c[SZ];
int finalL(){ int rr=SZ-1; while(rr>0&&!c[rr]) rr--; int s=rr; while(s>0&&c[s-1]) s--; return rr-s+1; }
int main(int argc,char**argv){
  int L=atoi(argv[1]); long iters=atol(argv[2]); rs+=argc>3?atol(argv[3]):0;
  long parch=0, parchh=0, rounds=0, evenG=0, evenGh=0, evenGesc=0; int shown=0;
  for(long it=0;it<iters;it++){
    memset(c,0,SZ); int len=1+xr()%L; for(int i=0;i<len;i++) c[OFF+i]=xr()&1;
    int r=OFF+len-1; while(r>OFF&&!c[r])r--;
    int mode=xr()&1, p=OFF+xr()%len; if(p>r) r=p; int ng=0, grew=0, halted=0, esc=0;
    int lastL=-1, evenflag=0, pc=0, eg=0, egr=0;
    for(int t=0;t<50000;t++){
      if(p<3||p>SZ-4)break;
      if(mode){
        if(!c[p]){ int any=0; for(int k=p+2;k<SZ;k++) if(c[k]){any=1;break;} if(!any){esc=1; break;} c[p+1]^=1; p+=2; }
        else if(c[p+1]){ c[p]=c[p+1]=0; p--; }
        else { c[p+1]=1; if(p+1>r){ r=p+1; ng++; grew=1; if(evenflag){ eg++; } } mode=0; p--; }
      } else {
        if(!c[p]){ int any=0; for(int k=p-1;k>=0;k--) if(c[k]){any=1;break;} if(!any) break; c[p]=1; p--; continue; }
        if(c[p-1]){ halted=1; break; }
        c[p-1]=1; c[p]=0;
        if(c[p-2]) { p-=3; }
        else { mode=1; rounds++; int Lf=finalL();
          if(ng>=1){ if(!grew && lastL>=0 && ((Lf^lastL)&1)) { pc++; if(shown<5){shown++; printf("parity change %d -> %d (ng %d)\n", lastL, Lf, ng);} }
                     if(grew){ evenflag = (Lf%2==0 && Lf>=4); } }
          lastL=Lf; grew=0; }
      }
    }
    parch+=pc; if(halted) parchh+=pc; evenG+=eg; if(halted) evenGh+=eg; if(esc) evenGesc+=eg;
  }
  printf("rounds %ld; parity changes between growths: %ld (in halting runs %ld); growths after an even L>=4 growth: %ld (halting %ld, escaping %ld)\n", rounds, parch, parchh, evenG, evenGh, evenGesc);
}
