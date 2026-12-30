// #5: at every visit, count 1s strictly left of the first frontier; also check far-end descent and h>=p0. few6.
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
  long hist[8]={0}; long minh=100000; long bad=0; int maxnew=0; long hcnt[64]={0};
  for(long w=0; w<(1L<<(n-1)); w++){
    memset(tp,0,W);
    for(int i=0;i<n-1;i++) tp[OFF+1+i]=(w>>i)&1;
    tp[OFF+n]=1;
    int pos=OFF, q=1, lo=OFF, hi=OFF+n; long t=0;
    memcpy(prev,tp,W);
    while(t<maxsteps){
      int x=tp[pos];
      if(q==3&&x==1)break;
      tp[pos]=wr[q][x]; pos+=dr[q][x]; q=nx[q][x]; t++;
      if(pos<lo){ lo=pos; if(q==1){
          int c=0; for(int k=pos+1;k<OFF;k++) c+=tp[k];
          if(c>maxnew){maxnew=c; fprintf(stderr,"new max %d at w=%ld visit pos %d\n",c,w,pos-OFF);}
          hist[c<7?c:7]++;
          int h=-1; for(int k=W-3;k>=0;k--) if(tp[k]!=prev[k]){h=k;break;}
          if(h<0||prev[h]!=1||tp[h]!=0) bad++;
          if(h-OFF<minh) minh=h-OFF;
          hcnt[(h-OFF)<63?(h-OFF<0?0:h-OFF):63]++;
          memcpy(prev,tp,W);
        } else break; }
      if(pos>hi){ hi=pos; if(q==1&&tp[pos]==0) break;}
      if(pos<2||pos>W-3) break;
    }
  }
  printf("n=%d new-ones hist:",n); for(int i=0;i<8;i++) printf(" %ld",hist[i]); printf("  minh=%ld bad=%ld maxnew=%d\n",minh,bad,maxnew);
}
