// generic lazy DFS: start state q0 at cell 0, cells in [-BL, BR-1] chosen on first read, blank
// outside.  Max overshoot right (past BR-1) and left (past -BL) over halting runs.
// usage: lz SPEC q0 BL BR FUEL [NODECAP]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2],D[4][2],Q[4][2],H[4][2];
void parse(const char*s){int q=0,k=0;for(const char*p=s;*p;){if(*p=='_'){p++;continue;}
 int sym=k%2; if(p[0]=='-'){H[q][sym]=1;} else {H[q][sym]=0;W[q][sym]=p[0]-'0';D[q][sym]=p[1]=='R'?1:-1;Q[q][sym]=p[2]-'A';}
 p+=3;k++;if(k%2==0)q++;}}
#define TL 2048
int BL,BR; long F; int bestR=-1,bestL=-1; long nodes=0,cap; int o=TL/2;
char known[TL];
char wr[TL],wl[TL];
void report(unsigned char*t){}
void dfs(unsigned char*t,char*kn,int pos,int q,int mx,int mn,long steps){
 nodes++; if(nodes>cap) return;
 while(steps<F){
  int rel=pos-o;
  if(rel>=-BL && rel<BR && !kn[pos]){
    unsigned char t2[TL]; char k2[TL];
    memcpy(t2,t,TL); memcpy(k2,kn,TL); t2[pos]=1; k2[pos]=1; dfs(t2,k2,pos,q,mx,mn,steps);
    t[pos]=0; kn[pos]=1; continue; }
  int c=t[pos];
  if(H[q][c]){int r=mx-(o+BR-1), l=(o-BL)-mn; if(r>bestR){bestR=r;printf("R %d L %d word ",r,l);for(int i=o-BL;i<o+BR;i++)putchar(kn[i]?'0'+t[i]:'.');printf(" nodes %ld\n",nodes);fflush(stdout);} if(l>bestL){bestL=l;printf("L %d R %d nodes %ld\n",l,r,nodes);fflush(stdout);} return;}
  t[pos]=W[q][c];int d=D[q][c];q=Q[q][c];pos+=d;steps++;if(pos>mx)mx=pos;if(pos<mn)mn=pos;
  if(pos<3||pos>TL-3)return;
 }
}
int main(int argc,char**argv){parse(argv[1]);int q0=atoi(argv[2]);BL=atoi(argv[3]);BR=atoi(argv[4]);F=atol(argv[5]);cap=argc>6?atol(argv[6]):2000000000L;
 unsigned char t[TL];char kn[TL];memset(t,0,TL);memset(kn,0,TL);
 dfs(t,kn,o,q0,o,o,0); printf("final R %d L %d nodes %ld\n",bestR,bestL,nodes);}
