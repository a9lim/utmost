// exhaustive: words of length n, modes A/C, head in word; max right growth beyond max(n-1) ; print those >= thr
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 3000
#define SZ 3200
static char c[SZ];
int main(int argc,char**argv){
  int n=atoi(argv[1]); int thr=atoi(argv[2]); int lim=atoi(argv[3]); int haltonly=argc>4?atoi(argv[4]):0;
  int best=-1; long cnt[16]={0};
  for(long w=0; w<(1L<<n); w++) for(int mode=0;mode<2;mode++) for(int p0=0;p0<n;p0++){
    memset(c,0,SZ); for(int i=0;i<n;i++) c[OFF+i]=(w>>i)&1;
    int R0=OFF+n-1, r=R0; int p=OFF+p0, m=mode, halted=0, lo=OFF;
    for(int t=0;t<lim;t++){
      if(p<3||p>SZ-4)break;
      if(m){
        if(!c[p]){ int any=0; for(int k=p+2;k<=r+1;k++) if(c[k]){any=1;break;} if(!any) break; c[p+1]^=1; p+=2; }
        else if(c[p+1]){ c[p]=c[p+1]=0; p--; }
        else { c[p+1]=1; if(p+1>r) r=p+1; m=0; p--; }
      } else {
        if(!c[p]){ if(p<lo){ int any=0; for(int k=p-1;k>=lo-2;k--) if(c[k]){any=1;break;} if(!any) break;} c[p]=1; p--; if(p<lo)lo=p; continue; }
        if(c[p-1]){ halted=1; break; }
        c[p-1]=1; c[p]=0;
        if(c[p-2]) { p-=3; } else { m=1; }
        if(p<lo)lo=p;
      }
    }
    if(haltonly && !halted) continue;
    int g=r-R0; cnt[g<15?g:15]++;
    if(g>=thr){ printf("g=%d %s@%d ", g, mode?"C":"A", p0); for(int i=0;i<n;i++)putchar('0'+((w>>i)&1)); printf(" %s\n", halted?"H":"-"); }
  }
  for(int i=0;i<8;i++) printf("growth %d: %ld\n", i, cnt[i]);
}
