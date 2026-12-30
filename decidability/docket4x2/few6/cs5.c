// #5: c*_k (highest changed cell per pass, absolute); distribution of c*_{k+1}-c*_k by k. few6.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 4096
#define OFF 1024
static unsigned char tp[W], prev[W];
static int wr[4][2]={{1,0},{1,0},{0,1},{1,-1}};
static int dr[4][2]={{-1,-1},{1,-1},{1,1},{1,0}};
static int nx[4][2]={{0,1},{2,0},{3,0},{1,-1}};
int main(int argc,char**argv){
  int n=atoi(argv[1]); long maxsteps=atol(argv[2]);
  long H[8][81]={{0}}; long drops=0; int first=1;
  for(long w=0; w<(1L<<(n-1)); w++){
    memset(tp,0,W);
    for(int i=0;i<n-1;i++) tp[OFF+1+i]=(w>>i)&1;
    tp[OFF+n]=1;
    int pos=OFF,q=1,lo=OFF,hi=OFF+n; long t=0; int k=0; int pc=-1000;
    memcpy(prev,tp,W);
    while(t<maxsteps){
      int x=tp[pos]; if(q==3&&x==1)break;
      tp[pos]=wr[q][x]; pos+=dr[q][x]; q=nx[q][x]; t++;
      if(pos<lo){ lo=pos; if(q==1){
          int h=-1; for(int kk=W-3;kk>=0;kk--) if(tp[kk]!=prev[kk]){h=kk;break;}
          h-=OFF;
          if(pc>-1000){ int d=h-pc; if(d<-40)d=-40; if(d>40)d=40; H[k<7?k:7][d+40]++; if(d<0&&k>=2){drops++; if(first){first=0; fprintf(stderr,"drop at k=%d w=%ld: %d -> %d\n",k,w,pc,h);}} }
          pc=h; k++;
          memcpy(prev,tp,W);
        } else break; }
      if(pos>hi){hi=pos; if(q==1&&tp[pos]==0)break;}
      if(pos<2||pos>W-3)break;
    }
  }
  for(int k=1;k<8;k++){ printf("k=%d:",k); for(int d=0;d<81;d++) if(H[k][d]) printf(" %d:%ld",d-40,H[k][d]); printf("\n"); }
  printf("drops at k>=2: %ld\n",drops);
}
