// Lazy DFS: T17 from Can S [r...] ; S cells (nearest first) chosen when first read; |S| <= LS.
// Reports the max right overshoot among halting runs, and prints S for each new record (and all with >= target).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OFF 512
#define SZ 1024
static int W[4][2]={{1,0},{0,0},{0,1},{1,0}}, D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}}, Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
typedef struct { unsigned char t[SZ]; int pos,q,hi,nset; long st; } St;
int LS, hi0, q0, target; long fuel; long nodes=0; int best=-1; long nfound=0;
unsigned char Sbuf[SZ];
void dfs(St*s){
  nodes++;
  while(s->st<fuel){
    int pos=s->pos;
    int idx=q0-3-pos; // S index if pos is in S region
    if(idx>=s->nset){ // reading an unset S cell (any cell left of the set part)
      if(idx>=LS) return; // left part exhausted: treat as blank beyond -> A on blank never halts (escape); prune
      // branch on cells idx = nset .. : set exactly the cell being read (cells between are skipped only if pos jumps; head moves 1 step so idx==nset)
      for(int v=0;v<2;v++){ St c=*s; c.t[pos]=v; Sbuf[idx]=v; c.nset=idx+1; dfs(&c); }
      return;
    }
    int x=s->t[pos];
    if(s->q==1&&x==1){ int ov=s->hi-hi0; if(ov>best){best=ov; printf("new best ov=%d |S|=%d S=",ov,s->nset); for(int i=0;i<s->nset;i++)printf("%d",Sbuf[i]); printf(" steps=%ld\n",s->st); fflush(stdout);} if(ov>=target){nfound++;} return; }
    int nq=Q[s->q][x]; s->t[pos]=W[s->q][x]; s->pos+=D[s->q][x]; s->q=nq; s->st++;
    if(s->pos>s->hi) s->hi=s->pos;
    if(s->pos>SZ-4) return;
    if(s->hi-hi0>40) return;
  }
}
int main(int argc,char**argv){
  LS=atoi(argv[1]); fuel=atol(argv[2]); target=atoi(argv[3]);
  St s; memset(&s,0,sizeof s); q0=OFF;
  int p=q0; for(int i=4;i<argc;i++){ int r=atoi(argv[i]); for(int k=0;k<r;k++) s.t[p++]=1; if(i<argc-1) p++; }
  hi0=p-1; s.hi=hi0; s.pos=q0; s.q=2; s.nset=0;
  // canonical cells q0-1,q0-2 = 0 already
  dfs(&s);
  printf("nodes %ld best %d nfound(>=target) %ld\n",nodes,best,nfound);
}
