// Lazy DFS over S for Can S [runs]; checks (H4) at every halting leaf.
// (H4): for growth rounds G1<G2<..., each interval (G_i, G_{i+1}] contains a round r with d_r < min{d_s : G1 <= s < r}.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 400
#define SZ 640
static int W[4][2]={{1,0},{0,0},{0,1},{1,0}}, D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}}, Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
typedef struct { unsigned char t[SZ], snap[SZ]; int pos,q,hi,lo,nset; long st; int hq[8],hs[8]; long hc; int recd,ng,grew,recsince,bad; int mind, worst; int gm[8]; } St;
int LS, hi0, q0; int gworst=-1000; unsigned char wS[SZ]; int wSn=0, wng=0; long whist[80]; long fuel; long nodes=0, leaves=0, viol=0, multi=0; int maxg=0; long gcount[20];
unsigned char Sbuf[SZ];
static void endround(St*s,int ishalt){
  int d=1<<30; for(int i=s->lo;i<=s->hi;i++) if(s->t[i]!=s->snap[i]){d=i;break;}
  int isrec=(s->ng>=1)&&(d<s->recd);
  if(d<s->mind) s->mind=d;
  if(s->grew){ if(s->ng>=1){ int m=s->mind-hi0; if(m>s->worst) s->worst=m; if(s->ng<8) s->gm[s->ng]=m; } s->mind=1<<30; }
  if(s->grew){ if(s->ng>=1 && !(s->recsince||isrec)) s->bad=1; s->ng++; s->recsince=0; }
  else if(isrec) s->recsince=1;
  if(s->ng>=1 && d<s->recd) s->recd=d;
  memcpy(s->snap,s->t,SZ); s->grew=0;
}
void dfs(St*s){
  nodes++;
  while(s->st<fuel){
    int pos=s->pos;
    int idx=q0-3-pos;
    if(idx>=s->nset){
      if(idx>=LS) return;
      for(int v=0;v<2;v++){ St*c=malloc(sizeof(St)); *c=*s; c->t[pos]=v; c->snap[pos]=v; Sbuf[idx]=v; c->nset=idx+1; dfs(c); free(c);} 
      return;
    }
    int x=s->t[pos];
    int iscan=0;
    if(s->q==2&&x==1&&s->hc>=8){
      int i8=(s->hc-8)&7,i7=(s->hc-7)&7,i6=(s->hc-6)&7;
      if(s->hq[i8]==0&&s->hs[i8]==1&&s->hq[i7]==1&&s->hs[i7]==0&&s->hq[i6]==2&&s->hs[i6]==1) iscan=1;
    }
    int ishalt=(s->q==1&&x==1);
    if(iscan||ishalt) endround(s,ishalt);
    if(ishalt){ if(s->ng>=3){ printf("3g: gaps(min d - R0):"); for(int i=1;i<s->ng;i++) printf(" %d",s->gm[i]); printf("  S="); for(int i=0;i<s->nset;i++)printf("%d",Sbuf[i]); printf("\n"); } if(s->ng>=2){ int r=s->worst+60; if(r<0)r=0; if(r>79)r=79; whist[r]++; if(s->worst>gworst){gworst=s->worst; wSn=s->nset; memcpy(wS,Sbuf,s->nset); wng=s->ng;} } leaves++; gcount[s->ng<19?s->ng:19]++; if(s->ng>=2) multi++; if(s->ng>maxg){maxg=s->ng; printf("maxg %d S=",maxg);for(int i=0;i<s->nset;i++)printf("%d",Sbuf[i]);printf("\n");fflush(stdout);} if(s->bad){viol++; if(viol<=5){printf("VIOL S=");for(int i=0;i<s->nset;i++)printf("%d",Sbuf[i]);printf(" ng=%d\n",s->ng);}} return; }
    int nq=Q[s->q][x]; s->t[pos]=W[s->q][x]; s->hq[s->hc&7]=s->q; s->hs[s->hc&7]=x; s->hc++;
    s->pos+=D[s->q][x]; s->q=nq; s->st++;
    if(s->pos>s->hi){ s->hi=s->pos; s->grew=1; }
    if(s->pos<s->lo) s->lo=s->pos;
    if(s->pos>SZ-4) return;
    if(s->hi-hi0>40) return;
  }
}
int main(int argc,char**argv){
  LS=atoi(argv[1]); fuel=atol(argv[2]);
  St*s=calloc(1,sizeof(St)); q0=OFF;
  int p=q0; for(int i=3;i<argc;i++){ int r=atoi(argv[i]); for(int k=0;k<r;k++) s->t[p++]=1; if(i<argc-1) p++; }
  hi0=p-1; s->hi=hi0; s->lo=q0-3-LS; s->pos=q0; s->q=2; s->nset=0; s->recd=1<<30; s->recsince=0; s->mind=1<<30; s->worst=-1000;
  memcpy(s->snap,s->t,SZ);
  dfs(s);
  printf("L*: max over multi-growth halting runs of max over growth gaps of (min d in gap - R0): %d (ng=%d) S=",gworst,wng); for(int i=0;i<wSn;i++)printf("%d",wS[i]); printf("\n  hist:"); for(int i=0;i<80;i++) if(whist[i]) printf(" %d:%ld",i-60,whist[i]); printf("\n");
  printf("nodes %ld leaves %ld multi %ld viol %ld maxg %d  by growths:",nodes,leaves,multi,viol,maxg);
  for(int i=0;i<6;i++) printf(" %ld",gcount[i]); printf("\n");
}
