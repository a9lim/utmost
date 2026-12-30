// After the first growth (R' = last 1 just before the first visit right of it), print the tape from R'-3 to the last 1
// at every canonical point, and the canonical position relative to R'. Random starts; only halting runs.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 4096
#define SZ 8192
static int W[4][2]={{1,0},{0,0},{0,1},{1,0}}, D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}}, Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
unsigned long long rs=88172645463325252ULL; static inline unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static unsigned char t[SZ];
int main(int argc,char**argv){
  int L=atoi(argv[1]); long N=atol(argv[2]); long fuel=atol(argv[3]); rs^=atol(argv[4])*2654435761ULL; double dens=argc>5?atof(argv[5]):0.5; int from=argc>6?atoi(argv[6]):3;
  static char out[256][512]; 
  for(long it=0;it<N;it++){
    memset(t,0,SZ);
    int n=4+xr()%(L-3);
    for(int i=0;i<n;i++) t[OFF+i]=((xr()%1000)<dens*1000)?1:0;
    int pos=OFF+xr()%n, q=xr()%4;
    int nc=0, Rp=-1, grown=0, nout=0, halted=0;
    int hq[8],hs[8]; long hc=0;
    for(long st=0;st<fuel;st++){
      int s=t[pos];
      int iscan=0;
      if(q==2&&s==1&&hc>=8){
        int i8=(hc-8)&7,i7=(hc-7)&7,i6=(hc-6)&7;
        if(hq[i8]==0&&hs[i8]==1&&hq[i7]==1&&hs[i7]==0&&hq[i6]==2&&hs[i6]==1) iscan=1;
      }
      if(iscan){ nc++;
        if(grown && nout<256){ int hi=Rp; for(int i=Rp;i<SZ;i++) if(t[i]) hi=i; char*b=out[nout++]; int k=sprintf(b,"%+d ",pos-Rp); for(int i=Rp-from;i<=hi;i++) b[k++]=t[i]?'1':'.'; b[k]=0; }
      }
      if(q==1&&s==1){halted=1;break;}
      int nq=Q[q][s]; t[pos]=W[q][s]; hq[hc&7]=q; hs[hc&7]=s; hc++;
      pos+=D[q][s]; q=nq;
      if(pos<4||pos>SZ-4) break;
      if(nc>=1 && !grown){ int last=-1; for(int i=pos+4;i>=pos-4;i--) ; }
      if(nc>=1 && !grown){ // track last 1
        // cheap: the last 1 can only change near pos
        static int lastR; if(st==0||Rp<0){ lastR=-1; for(int i=0;i<SZ;i++) if(t[i]) lastR=i; Rp=lastR; }
        if(pos>Rp){ grown=1; }
        else { // recompute last 1 if we wrote near it
          if(Rp>=0 && !t[Rp]){ int r=Rp; while(r>0 && !t[r]) r--; Rp=r; }
          if(t[pos-D[nq][0]*0] && 0) ;
        }
      }
    }
    if(halted && grown) for(int j=0;j<nout;j++) printf("%s\n",out[j]);
  }
}
