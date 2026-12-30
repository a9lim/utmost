// (H4): between consecutive growth rounds (after the first), some round sets a new record low of first-difference d
// (records counted from the first growth round on). The halting round's d = leftmost changed cell vs last canonical snapshot.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 4096
#define SZ 8192
static int W[4][2]={{1,0},{0,0},{0,1},{1,0}}, D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}}, Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
unsigned long long rs=88172645463325252ULL; static inline unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static unsigned char t[SZ], snap[SZ];
int main(int argc,char**argv){
  int L=atoi(argv[1]); long N=atol(argv[2]); long fuel=atol(argv[3]); rs^=atol(argv[4])*2654435761ULL; int mode=argc>5?atoi(argv[5]):0;
  long halts=0, viol=0, multi=0; int shown=0; long maxg=0;
  for(long it=0;it<N;it++){
    memset(t,0,SZ);
    int n=4+xr()%(L-3);
    for(int i=0;i<n;i++) t[OFF+i]=xr()&1;
    int pos=OFF+xr()%n, q=xr()%4; int q0=q,p0=pos;
    unsigned char t0[SZ]; memcpy(t0,t+OFF,n);
    int hi=OFF+n-1; if(pos>hi) hi=pos; int lo=OFF; if(pos<lo) lo=pos;
    int hq[8],hs[8]; long hc=0;
    int havesnap=1; int ng=0; int grew=0; int bad=0, halted=0; static int sd[4096], sc[4096]; int sp=0; memcpy(snap,t,SZ);
    for(long st=0;st<fuel;st++){
      int s=t[pos];
      int iscan=0;
      if(q==2&&s==1&&hc>=8){
        int i8=(hc-8)&7,i7=(hc-7)&7,i6=(hc-6)&7;
        if(hq[i8]==0&&hs[i8]==1&&hq[i7]==1&&hs[i7]==0&&hq[i6]==2&&hs[i6]==1) iscan=1;
      }
      int ishalt=(q==1&&s==1);
      if(iscan||ishalt){
        int d=1<<30;
        if(havesnap){ for(int i=lo;i<=hi;i++) if(t[i]!=snap[i]){d=i;break;} }
        if(ishalt){ // halting step: B on 1. The halt also writes nothing more; A wrote 0 at pos+1 already.
        }
        // this round: grew?
        while(sp>0 && sd[sp-1]>=d){ sp--; if(sc[sp]>=2) bad=1; }
        if(grew){ ng++; for(int i=0;i<sp;i++) sc[i]++; }
        if(sp<4096){ sd[sp]=d; sc[sp]=0; sp++; }
        if(ishalt){halted=1;break;}
        memcpy(snap,t,SZ); havesnap=1; grew=0;
      }
      int nq=Q[q][s]; t[pos]=W[q][s]; hq[hc&7]=q; hs[hc&7]=s; hc++;
      pos+=D[q][s]; q=nq;
      if(pos<4||pos>SZ-4) break;
      if(pos<lo) lo=pos;
      if(pos>hi){ hi=pos; grew=1; }
    }
    if(halted){ for(int i=0;i<sp;i++) if(sc[i]>=2) bad=1; halts++; if(ng>=2) multi++; if(ng>maxg)maxg=ng; if(bad){viol++; if(shown<3){shown++; printf("viol q=%d pos=%d tape=",q0,p0-OFF); for(int i=0;i<n;i++)printf("%d",t0[i]); printf("\n");}} }
  }
  printf("halts %ld multi-growth %ld viol %ld maxgrowths %ld\n",halts,multi,viol,maxg);
}
