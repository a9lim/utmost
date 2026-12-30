// per round: first C1 landing at p >= s-1 (final run [s,rr] after the flip): record (p-s, f=c[p-1], L); then outcome of the round
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 400
#define SZ 1200
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static char c[SZ];
static long tab[8][2][40][4];
int main(int argc,char**argv){
  int L=atoi(argv[1]); long iters=atol(argv[2]); int verbose=atoi(argv[3]); rs+=argc>4?atol(argv[4]):0;
  for(long it=0;it<iters;it++){
    memset(c,0,SZ); for(int i=0;i<L;i++) c[OFF+i]=xr()&1;
    int r=OFF+L-1; while(r>OFF&&!c[r])r--;
    int mode=xr()&1, p=OFF+xr()%L; int ng=0, halted=0; int rec=-1, rf=0, rL=0, grew=0;
    char log[4000]; int n=0;
    for(int t=0;t<20000;t++){
      if(p<3||p>SZ-4)break;
      if(mode){
        if(!c[p]){ int any=0; for(int k=p+2;k<SZ;k++) if(c[k]){any=1;break;} if(!any){ if(rec>=-1&&rL) { tab[rec+1][rf][rL<39?rL:39][3]++; } if(n<3900) n+=sprintf(log+n,"E "); break;} c[p+1]^=1; p+=2;
          if(rL==0){ int rr=SZ-1; while(rr>0&&!c[rr])rr--; int s=rr; while(c[s-1])s--; if(p>=s-1 && rr>0){ rec=p-s; rf=c[p-1]; rL=rr-s+1; if(rec>5)rec=5; if(n<3900) n+=sprintf(log+n,"(%d,%d,L%d)",p-s,rf,rL);} } }
        else if(c[p+1]){ c[p]=c[p+1]=0; p--; }
        else { c[p+1]=1; if(p+1>r){ r=p+1; ng++; grew=1; if(n<3900) n+=sprintf(log+n,"G");} mode=0; p--; }
      } else {
        if(!c[p]){ int any=0; for(int k=p-1;k>=0;k--) if(c[k]){any=1;break;} if(!any) break; c[p]=1; p--; continue; }
        if(c[p-1]){ halted=1; if(n<3900) n+=sprintf(log+n," H"); break; }
        c[p-1]=1; c[p]=0;
        if(c[p-2]) { p-=3; }
        else { if(rL){ tab[rec+1][rf][rL<39?rL:39][grew]++; if(n<3900) n+=sprintf(log+n," "); } rL=0; grew=0; mode=1; }
      }
    }
    if(verbose && ng>=verbose && halted){ printf("%s\n", log); }
  }
  if(!verbose) for(int a=0;a<7;a++) for(int f=0;f<2;f++) for(int l=1;l<40;l++){ long *x=tab[a][f][l]; if(x[0]+x[1]+x[3]) printf("off %d f %d L %d: nogrow %ld grow %ld esc %ld\n", a-1, f, l, x[0], x[1], x[3]); }
}
