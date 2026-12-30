// P: from a canonical config c (C on 1 at q, cells q-1,q-2 = 0), let R = last 1 of the tape at c.
// After the first visit right of R, every canonical point q' satisfies q' <= R - 4 (halting runs).
// Starts: random tape, random state/pos; c = the K-th canonical point (K random in 1..8).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 4096
#define SZ 8192
static int W[4][2]={{1,0},{0,0},{0,1},{1,0}}, D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}}, Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
unsigned long long rs=88172645463325252ULL; static inline unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static unsigned char t[SZ], tc[SZ];
int main(int argc,char**argv){
  int L=atoi(argv[1]); long N=atol(argv[2]); long fuel=atol(argv[3]); rs^=atol(argv[4])*2654435761ULL; double dens=argc>5?atof(argv[5]):0.5;
  long halts=0, grownhalts=0; int maxrel=-100000; long lowviol=0; int shown=0; long hist[64]={0};
  for(long it=0;it<N;it++){
    memset(t,0,SZ);
    int n=4+xr()%(L-3);
    for(int i=0;i<n;i++) t[OFF+i]=((xr()%1000)<dens*1000)?1:0;
    int pos=OFF+xr()%n, q=xr()%4;
    int K=1+xr()%8, nc=0, R=-1, lo1=-1, grown=0, mrel=-100000, low=0; int cq=0;
    int hq[8],hs[8]; long hc=0; int halted=0;
    for(long st=0;st<fuel;st++){
      int s=t[pos];
      int iscan=0;
      if(q==2&&s==1&&hc>=8){
        int i8=(hc-8)&7,i7=(hc-7)&7,i6=(hc-6)&7;
        if(hq[i8]==0&&hs[i8]==1&&hq[i7]==1&&hs[i7]==0&&hq[i6]==2&&hs[i6]==1) iscan=1;
      }
      if(iscan){ nc++;
        if(nc==K){ R=-1; lo1=-1; for(int i=0;i<SZ;i++) if(t[i]){ if(lo1<0) lo1=i; R=i; } memcpy(tc,t,SZ); cq=pos; }
        else if(nc>K && grown){ if(pos-R>mrel) mrel=pos-R; }
      }
      if(q==1&&s==1){halted=1;break;}
      int nq=Q[q][s]; t[pos]=W[q][s]; hq[hc&7]=q; hs[hc&7]=s; hc++;
      pos+=D[q][s]; q=nq;
      if(pos<4||pos>SZ-4) break;
      if(nc>=K && R>=0){ if(pos>R) grown=1; if(pos<lo1) low=1; }
    }
    if(halted && nc>=K){ halts++; if(low) lowviol++; if(grown){ grownhalts++; int r=mrel+40; if(r<0)r=0; if(r>63)r=63; hist[r]++;
      if(mrel>maxrel){ maxrel=mrel; }
      if(mrel>-4 && shown<5){ shown++; printf("P viol rel=%d q=%d tape(lo1..R)=",mrel,cq-lo1); for(int i=lo1;i<=R;i++) printf("%d",tc[i]); printf("\n"); } } }
  }
  printf("halts(after K-th canon) %ld, of which grew %ld; max rel %d; went left of lo1: %ld\n hist:",halts,grownhalts,maxrel,lowviol);
  for(int i=0;i<64;i++) if(hist[i]) printf(" %d:%ld",i-40,hist[i]); printf("\n");
}
