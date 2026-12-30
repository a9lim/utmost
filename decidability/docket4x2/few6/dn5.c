// #5: particle count change per pass, split by whether the next pass returns. few6.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 4096
#define OFF 1024
static unsigned char tp[W];
static int wr[4][2]={{1,0},{1,0},{0,1},{1,-1}};
static int dr[4][2]={{-1,-1},{1,-1},{1,1},{1,0}};
static int nx[4][2]={{0,1},{2,0},{3,0},{1,-1}};
int main(int argc,char**argv){
  int n=atoi(argv[1]); long maxsteps=atol(argv[2]);
  long H[2][41]={{0}}; // [next returns?][dN+20]
  for(long w=0; w<(1L<<(n-1)); w++){
    memset(tp,0,W);
    for(int i=0;i<n-1;i++) tp[OFF+1+i]=(w>>i)&1;
    tp[OFF+n]=1;
    int pos=OFF,q=1,lo=OFF,hi=OFF+n; long t=0;
    int ones=0; for(int i=0;i<W;i++) ones+=tp[i];
    int cnt[256]; int nv=0; cnt[nv++]=ones;
    while(t<maxsteps){
      int x=tp[pos]; if(q==3&&x==1)break;
      ones+= (int)wr[q][x]-(int)x;
      tp[pos]=wr[q][x]; pos+=dr[q][x]; q=nx[q][x]; t++;
      if(pos<lo){ lo=pos; if(q==1){ if(nv<255) cnt[nv++]=ones; } else break; }
      if(pos>hi){hi=pos; if(q==1&&tp[pos]==0)break;}
      if(pos<2||pos>W-3)break;
    }
    // passes i: cnt[i] -> cnt[i+1]; next returns iff i+2 < nv
    for(int i=0;i+1<nv;i++){ int d=cnt[i+1]-cnt[i]; if(d<-20)d=-20; if(d>20)d=20; H[(i+2<nv)?1:0][d+20]++; }
  }
  for(int a=0;a<2;a++){ printf("%s:",a?"next returns":"next dies"); for(int d=0;d<41;d++) if(H[a][d]) printf(" %d:%ld",d-20,H[a][d]); printf("\n"); }
}
