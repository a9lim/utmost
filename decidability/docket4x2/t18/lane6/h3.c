// (H3): every growth round after the first has first-difference position below all earlier rounds' (or halts).
// rounds delimited by canonical points; first-difference = leftmost cell whose value differs between consecutive canonical tapes.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 4096
#define SZ 8192
static int W[4][2]={{1,0},{0,0},{0,1},{1,0}}, D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}}, Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
unsigned long long rs=88172645463325252ULL; static inline unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static unsigned char t[SZ], snap[SZ];
int main(int argc,char**argv){
  int L=atoi(argv[1]); long N=atol(argv[2]); long fuel=atol(argv[3]); rs^=atol(argv[4])*2654435761ULL;
  long halts=0, viol=0, multi=0; int shown=0;
  for(long it=0;it<N;it++){
    memset(t,0,SZ);
    int n=4+xr()%(L-3);
    for(int i=0;i<n;i++) t[OFF+i]=xr()&1;
    int pos=OFF+xr()%n, q=xr()%4; int q0=q,p0=pos;
    unsigned char t0[SZ]; memcpy(t0,t+OFF,n);
    int hi=OFF+n-1; if(pos>hi) hi=pos; int lo=OFF; if(pos<lo) lo=pos;
    int hq[8],hs[8]; long hc=0;
    int havesnap=0; int recd=1<<30; int ngrowrounds=0; int grewthisround=0; int bad=0, halted=0;
    int snlo=0,snhi=0;
    for(long st=0;st<fuel;st++){
      int s=t[pos];
      if(q==2&&s==1&&hc>=8){
        int i8=(hc-8)&7,i7=(hc-7)&7,i6=(hc-6)&7;
        if(hq[i8]==0&&hs[i8]==1&&hq[i7]==1&&hs[i7]==0&&hq[i6]==2&&hs[i6]==1){
          if(havesnap){
            int d=1<<30; for(int i=lo;i<=hi;i++) if(t[i]!=snap[i]){d=i;break;}
            if(grewthisround){ ngrowrounds++; if(ngrowrounds>=2 && !(d<recd)) bad=1; }
            if(d<recd) recd=d;
          } else if(grewthisround) ngrowrounds++;
          memcpy(snap,t,SZ); havesnap=1; grewthisround=0;
        }
      }
      if(q==1&&s==1){halted=1;break;}
      int nq=Q[q][s]; t[pos]=W[q][s]; hq[hc&7]=q; hs[hc&7]=s; hc++;
      pos+=D[q][s]; q=nq;
      if(pos<4||pos>SZ-4) break;
      if(pos<lo) lo=pos;
      if(pos>hi){ hi=pos; grewthisround=1; }
    }
    if(halted){ halts++; if(ngrowrounds+grewthisround>=2) multi++; if(bad){viol++; if(shown<3){shown++; printf("viol q=%d pos=%d tape=",q0,p0-OFF); for(int i=0;i<n;i++)printf("%d",t0[i]); printf("\n");}} }
  }
  printf("halts %ld multi-growth %ld viol %ld\n",halts,multi,viol);
}
