// after the first growth: at canonical points print sigma (visited, left of u) and delta (right of u to r)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 400
#define SZ 1200
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static char c[SZ], vis[SZ];
int main(int argc,char**argv){
  int L=atoi(argv[1]); long iters=atol(argv[2]); int which=atoi(argv[3]); rs+=argc>4?atol(argv[4]):0;
  for(long it=0;it<iters;it++){
    memset(c,0,SZ); memset(vis,0,SZ); for(int i=0;i<L;i++) c[OFF+i]=xr()&1;
    int r=OFF+L-1; while(r>OFF&&!c[r])r--;
    int mode=xr()&1, p=OFF+xr()%L; int ng=0; int vmin=p;
    for(int t=0;t<20000;t++){
      if(p<3||p>SZ-4)break;
      if(p<vmin) vmin=p;
      if(mode){
        if(!c[p]){ int any=0; for(int k=p+2;k<SZ;k++) if(c[k]){any=1;break;} if(!any) break; c[p+1]^=1; p+=2; }
        else if(c[p+1]){ c[p]=c[p+1]=0; p--; }
        else { c[p+1]=1; if(p+1>r){ r=p+1; ng++;} mode=0; p--; }
      } else {
        if(!c[p]){ int any=0; for(int k=p-1;k>=0;k--) if(c[k]){any=1;break;} if(!any) break; c[p]=1; p--; continue; }
        if(p-2<vmin) vmin=p-2;
        if(c[p-1]){ break; }
        c[p-1]=1; c[p]=0;
        if(c[p-2]) { p-=3; }
        else { mode=1;
          if(ng>=1){ if(which==0){ for(int k=p+1;k<=r;k++) putchar('0'+c[k]); putchar('\n'); }
                     else { for(int k=vmin+1;k<p;k++) putchar('0'+c[k]); putchar('\n'); } }
        }
      }
    }
  }
}
