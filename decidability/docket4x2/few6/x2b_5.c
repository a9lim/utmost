// #5: test whether the second particle's absolute position never decreases from visit to visit. few6.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 4096
#define OFF 1024
static unsigned char tp[W];
static int wr[4][2]={{1,0},{1,0},{0,1},{1,-1}};
static int dr[4][2]={{-1,-1},{1,-1},{1,1},{1,0}};
static int nx[4][2]={{0,1},{2,0},{3,0},{1,-1}};
int xk(int pos,int k){int c=0; for(int i=pos+1;i<W-3;i++) if(tp[i]){c++; if(c==k) return i;} return 1<<29;}
int main(int argc,char**argv){
  int n=atoi(argv[1]); long maxsteps=atol(argv[2]);
  long bad2=0,bad1=0,tot=0; int first=1;
  for(long w=0; w<(1L<<(n-1)); w++){
    memset(tp,0,W);
    for(int i=0;i<n-1;i++) tp[OFF+1+i]=(w>>i)&1;
    tp[OFF+n]=1;
    int pos=OFF,q=1,lo=OFF,hi=OFF+n; long t=0;
    int px2=xk(pos,2), px1=xk(pos,1); int pend=0,pd1=0,pd2=0;
    while(t<maxsteps){
      int x=tp[pos]; if(q==3&&x==1)break;
      tp[pos]=wr[q][x]; pos+=dr[q][x]; q=nx[q][x]; t++;
      if(pos<lo){ lo=pos; if(q==1){ tot++;
          int a2=xk(pos,2), a1=xk(pos,1);
          if(pend){bad2++; if(first){first=0; fprintf(stderr,"live x2 drop w=%ld at visit pos %d: %d -> %d\n",w,pos-OFF,pd1,pd2);}}
          pend=0;
          if(a2<px2){pend=1; pd1=px2-OFF; pd2=a2-OFF;}
          px2=a2; px1=a1;
        } else break; }
      if(pos>hi){hi=pos; if(q==1&&tp[pos]==0)break;}
      if(pos<2||pos>W-3)break;
    }
  }
  printf("n=%d visits=%ld x2-drops-followed-by-a-visit=%ld\n",n,tot,bad2);
}
