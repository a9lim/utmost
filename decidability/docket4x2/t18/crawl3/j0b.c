// between consecutive growth rounds, is there an A pass reading a never-visited cell on the left (retreat into J0)?
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 400
#define SZ 1200
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static char c[SZ], vis[SZ];
int main(int argc,char**argv){
  int L=atoi(argv[1]); long iters=atol(argv[2]); rs+=argc>3?atol(argv[3]):0;
  long ok=0, bad=0, badh=0; int shown=0, maxc=0, maxh=0; long hist[16]={0};
  for(long it=0;it<iters;it++){
    memset(c,0,SZ); memset(vis,0,SZ); for(int i=0;i<L;i++) c[OFF+i]=xr()&1;
    int r=OFF+L-1; while(r>OFF&&!c[r])r--;
    int mode=xr()&1, p=OFF+xr()%L; int ng=0, armed=0, b=0, halted=0, fresh=1, cnt=0, maxcur=0;
    for(int t=0;t<20000;t++){
      if(p<3||p>SZ-4)break;
      if(mode){
        vis[p]=vis[p+1]=1;
        if(!c[p]){ int any=0; for(int k=p+2;k<SZ;k++) if(c[k]){any=1;break;} if(!any) break; c[p+1]^=1; p+=2; vis[p]=1; }
        else if(c[p+1]){ c[p]=c[p+1]=0; p--; vis[p]=1; }
        else { c[p+1]=1; if(p+1>r){ r=p+1; ng++; if(fresh){ cnt=0; fresh=0;} cnt++; if(cnt>maxc){maxc=cnt;} if(halted==0 && cnt>maxcur) maxcur=cnt; } mode=0; p--; }
      } else {
        if(!vis[p]) fresh=1; vis[p]=1;
        if(!c[p]){ int any=0; for(int k=p-1;k>=0;k--) if(c[k]){any=1;break;} if(!any) break; c[p]=1; p--; continue; }
        if(!vis[p-1]) fresh=1; vis[p-1]=1;
        if(c[p-1]){ halted=1; break; }
        if(!vis[p-2]) fresh=1; vis[p-2]=1;
        c[p-1]=1; c[p]=0;
        if(c[p-2]) { p-=3; } else { mode=1; }
      }
    }
    if(halted && maxcur>maxh) maxh=maxcur; hist[maxcur<15?maxcur:15]+= halted;
  }
  printf("max growths between fresh reads: all runs %d, halting %d\n", maxc, maxh); for(int i=0;i<6;i++) printf("halting runs with max %d: %ld\n", i, hist[i]);
}
