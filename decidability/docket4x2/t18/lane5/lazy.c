// T17 from Can S as with S chosen lazily (DFS on each first read of a cell of S); max right
// overshoot over halting runs with |S| <= LS.  usage: lazy LS FUEL a1 .. an
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[4][2]={{1,0},{0,-1},{0,1},{1,0}};
static const int D[4][2]={{-1,-1},{-1,0},{1,1},{-1,1}};
static const int Q[4][2]={{0,1},{2,-1},{0,3},{3,2}};
#define TL 1024
int LS; long F; int hi0; int best=-1; long nodes=0; int o;
char bestS[256]; char curS[256];
void dfs(unsigned char*t,int pos,int q,int fr,int mx,long steps){
 nodes++;
 while(steps<F){
  if(pos<fr){ // reading an unknown cell: branch (pos == fr-1)
   if(o-3-pos>=LS){ // beyond allowed S: treat as blank forever (S ends) -> continue with blank
     fr=pos; /* blank */ }
   else {
    unsigned char t2[TL];
    memcpy(t2,t,TL); t2[pos]=1; curS[o-3-pos]='1'; dfs(t2,pos,q,pos,mx,steps);
    t[pos]=0; curS[o-3-pos]='0'; fr=pos; continue; }
  }
  int c=t[pos];int w=W[q][c];
  if(w<0){int ov=mx-hi0; if(ov>best){best=ov; int n=o-3-fr+1; if(n>LS)n=LS; memcpy(bestS,curS,n); bestS[n]=0; printf("best %d S=%s nodes %ld\n",ov,bestS,nodes); fflush(stdout);} return;}
  t[pos]=w;int d=D[q][c];q=Q[q][c];pos+=d;steps++;if(pos>mx)mx=pos;
  if(pos<3||pos>TL-3)return;
  if(pos<o-3-LS-2)return; // walked past the S budget: escape
 }
}
int main(int argc,char**argv){LS=atoi(argv[1]);F=atol(argv[2]);int n=argc-3;int a[64];for(int i=0;i<n;i++)a[i]=atoi(argv[3+i]);
 unsigned char t[TL];memset(t,0,TL);o=TL/2+200;int x=o;for(int i=0;i<n;i++){for(int k=0;k<a[i];k++)t[x++]=1;if(i<n-1)x++;}
 hi0=x-1; dfs(t,o,2,o-2,hi0,0); printf("final best %d nodes %ld\n",best,nodes);}
