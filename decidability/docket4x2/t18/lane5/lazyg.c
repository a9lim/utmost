// T17 from Can S as, S lazy (|S| <= LS): over halting runs, canonical points of growth rounds.
// Reports max (p_g - p_{g-1}) over consecutive growth rounds (G') and max p_g - R0 (G).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[4][2]={{1,0},{0,-1},{0,1},{1,0}};
static const int D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}};
static const int Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
#define TL 1024
int LS; long F; int hi0; int worstd=-100000, worstp=-100000; long nodes=0; int o; long runs3=0, pairs=0;
typedef struct {int hq[8],hs[8],nh; int ng; int lastcan; int gc[16];} H;
char curS[256];
void dfs(unsigned char*t,int pos,int q,int fr,int mx,long steps,H h){
 nodes++;
 while(steps<F){
  if(pos<fr){ if(o-3-pos>=LS){ fr=pos; } else { unsigned char t2[TL]; memcpy(t2,t,TL); t2[pos]=1; curS[o-3-pos]='1'; dfs(t2,pos,q,pos,mx,steps,h); t[pos]=0; curS[o-3-pos]='0'; fr=pos; continue; } }
  int c=t[pos];
  if(q==2&&c==1&&h.nh==8&&h.hq[0]==0&&h.hs[0]==1&&h.hq[1]==1&&h.hs[1]==0&&h.hq[2]==2&&h.hs[2]==1) h.lastcan=pos;
  int w=W[q][c];
  if(w<0){ if(h.ng>=3) runs3++;
    for(int g=1;g<h.ng;g++){ int pg=h.gc[g]; if(pg-hi0>worstp){worstp=pg-hi0; printf("G: p-R0 %d (g=%d) S=",worstp,g); for(int i=0;i<=o-3-fr&&i<LS;i++)putchar(curS[i]); printf("\n");fflush(stdout);}
      if(g>=2){pairs++; int d=h.gc[g]-h.gc[g-1]; if(d>worstd){worstd=d; printf("G': diff %d (g=%d)\n",d,g);fflush(stdout);}}}
    return;}
  if(h.nh==8){memmove(h.hq,h.hq+1,7*sizeof(int));memmove(h.hs,h.hs+1,7*sizeof(int));h.nh=7;}
  h.hq[h.nh]=q;h.hs[h.nh]=c;h.nh++;
  t[pos]=w;int d=D[q][c];q=Q[q][c];pos+=d;steps++;
  if(pos>mx){ if(q==0 && h.ng<16){ h.gc[h.ng++]=h.lastcan; } mx=pos;}
  if(pos<3||pos>TL-3)return;
  if(pos<o-3-LS-2)return;
 }
}
int main(int argc,char**argv){LS=atoi(argv[1]);F=atol(argv[2]);int n=argc-3;int a[64];for(int i=0;i<n;i++)a[i]=atoi(argv[3+i]);
 unsigned char t[TL];memset(t,0,TL);o=TL/2+200;int x=o;for(int i=0;i<n;i++){for(int k=0;k<a[i];k++)t[x++]=1;if(i<n-1)x++;}
 hi0=x-1; H h; memset(&h,0,sizeof h); h.lastcan=o;
 dfs(t,o,2,o-2,hi0,0,h); printf("final: max p_g-R0 %d, max diff %d, pairs %ld, runs with 3 growths %ld, nodes %ld\n",worstp,worstd,pairs,runs3,nodes);}
