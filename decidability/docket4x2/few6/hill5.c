// #5: hill-climb for long visit chains; report max new-region particle count and min (h - p0). few6.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 8192
#define OFF 2048
static unsigned char tp[W], prev[W];
static int wr[4][2]={{1,0},{1,0},{0,1},{1,-1}};
static int dr[4][2]={{-1,-1},{1,-1},{1,1},{1,0}};
static int nx[4][2]={{0,1},{2,0},{3,0},{1,-1}};
int maxnew_g, minh_g=1<<30;
int chain(unsigned char*wd,int n,long maxsteps,int*maxnew,int*minh){
  memset(tp,0,W); for(int i=0;i<n;i++) tp[OFF+1+i]=wd[i];
  int pos=OFF,q=1,lo=OFF,hi=OFF+n; long t=0; int v=0; *maxnew=0; *minh=1<<30;
  memcpy(prev,tp,W);
  while(t<maxsteps){
    int x=tp[pos]; if(q==3&&x==1)break;
    tp[pos]=wr[q][x]; pos+=dr[q][x]; q=nx[q][x]; t++;
    if(pos<lo){ lo=pos; if(q==1){ v++;
        int c=0; for(int k=pos+1;k<OFF;k++) c+=tp[k]; if(c>*maxnew)*maxnew=c;
        int h=-1; for(int k=W-3;k>=0;k--) if(tp[k]!=prev[k]){h=k;break;}
        if(h-OFF<*minh)*minh=h-OFF;
        memcpy(prev,tp,W);
      } else break; }
    if(pos>hi){hi=pos; if(q==1&&tp[pos]==0)break;}
    if(pos<2||pos>W-3)break;
  }
  return v;
}
int main(int argc,char**argv){
  int n=atoi(argv[1]); int iters=atoi(argv[2]); srand(atoi(argv[3]));
  unsigned char wd[4096],best[4096]; int bv=-1,mn,mh,gmax=0,gminh=1<<30;
  for(int r=0;r<iters;r++){
    for(int i=0;i<n;i++) wd[i]=rand()%2; wd[n-1]=1;
    int v=chain(wd,n,2000000,&mn,&mh);
    for(int it=0;it<3000;it++){
      unsigned char w2[4096]; memcpy(w2,wd,n);
      int k=1+rand()%3; for(int j=0;j<k;j++){int p=rand()%(n-1); w2[p]^=1;}
      int m2,h2; int v2=chain(w2,n,2000000,&m2,&h2);
      if(m2>gmax){gmax=m2; printf("NEW new-region max %d (v=%d): ",m2,v2); for(int i=0;i<n;i++)printf("%d",w2[i]); printf("\n"); fflush(stdout);}
      if(h2<gminh){gminh=h2; printf("min h-p0 %d (v=%d)\n",h2,v2); fflush(stdout);}
      if(v2>=v){memcpy(wd,w2,n);v=v2;}
    }
    if(v>bv){bv=v; memcpy(best,wd,n); printf("best v=%d: ",v); for(int i=0;i<n;i++)printf("%d",wd[i]); printf("\n"); fflush(stdout);}
  }
}
