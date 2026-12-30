// T17 probe: in halting runs, between consecutive growth events, is there a canonical point
// that is a new record low (left of every earlier canonical point)?
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 4096
#define SZ 8192
static int W[4][2]={{1,0},{0,0},{0,1},{1,0}}, D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}}, Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
unsigned long long rs=88172645463325252ULL; static inline unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){
  int L=atoi(argv[1]); long N=atol(argv[2]); long fuel=atol(argv[3]); rs^=atol(argv[4])*2654435761ULL;
  static unsigned char t[SZ];
  long halts=0, viol=0, ng[10]={0}; long violshown=0;
  for(long it=0;it<N;it++){
    memset(t,0,SZ);
    int n=4+xr()%(L-3);
    for(int i=0;i<n;i++) t[OFF+i]=xr()&1;
    int pos=OFF+xr()%n, q=xr()%4; int q0=q,pos0=pos; unsigned char t0[SZ]; memcpy(t0,t+OFF,n);
    int hi=OFF+n-1; if(pos>hi) hi=pos; int hi0=hi; int lo=OFF;
    // history of last 8 (q,s)
    int hq[8],hs[8]; int hc=0;
    int recmin=1<<30; int sincegrow_rec=1; int ngrow=0; int bad=0; int halted=0;
    int firstcan=1; int cansince=1; int anygrow=0;
    for(long st=0;st<fuel;st++){
      int s=t[pos];
      if(q==2&&s==1&&hc>=8){
        int i8=(hc-8)&7,i7=(hc-7)&7,i6=(hc-6)&7;
        if(hq[i8]==0&&hs[i8]==1&&hq[i7]==1&&hs[i7]==0&&hq[i6]==2&&hs[i6]==1){
          if(pos<recmin){recmin=pos; sincegrow_rec=1;} cansince=1;
        }
      }
      if(W[q][s]<0||(q==1&&s==1)){halted=1;break;}
      int nq=Q[q][s]; t[pos]=W[q][s]; hq[hc&7]=q; hs[hc&7]=s; hc++;
      pos+=D[q][s]; q=nq;
      if(pos<4||pos>SZ-4) break;
      if(pos>hi){ hi=pos; // growth step
        if(cansince||!anygrow){ ngrow++; if(anygrow && !sincegrow_rec) bad=1; }
        anygrow=1; cansince=0; sincegrow_rec=0;
      }
    }
    if(halted){ halts++; int g=hi-hi0; if(g>9)g=9; ng[g]++; if(bad){viol++; if(violshown<3){violshown++; printf("viol it=%ld q=%d pos=%d tape=",it,q0,pos0-OFF); for(int i=0;i<n;i++) printf("%d",t0[i]); printf("\n");} } }
  }
  printf("halts %ld viol %ld  overshoot:",halts,viol); for(int i=0;i<10;i++) printf(" %ld",ng[i]); printf("\n");
}
