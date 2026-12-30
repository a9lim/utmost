// generic lex-monotone scan: for each transition (q,s), offset k in -3..3, side L/R,
// check monotonicity (inc/dec) of the half-tape word across consecutive occurrences.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 1024
#define O 400
int T[8][2][3]; int nst;
int tape[N];
// snapshots per (q,s,k,side): store a copy
#define NK 7
int *snap[8][2][NK][2]; int snaplen[8][2][NK][2]; int has[8][2][NK][2];
long viol[8][2][NK][2][2]; long occ[8][2];
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
// compare words: L side: cells [0, x) read left to right, prefix smaller -> return -1,0,1
int cmpL(int *a,int la,int *b,int lb){ int l=la<lb?la:lb; for(int i=0;i<l;i++){ if(a[i]!=b[i]) return a[i]<b[i]?-1:1;} return la<lb?-1:(la>lb?1:0);}
int main(int argc,char**argv){
  char *spec=argv[1]; int runs=atoi(argv[2]); int steps=atoi(argv[3]); int span=atoi(argv[4]);
  nst=(strlen(spec)+1)/7;
  for(int q=0;q<nst;q++) for(int s=0;s<2;s++){ char *a=spec+7*q+3*s; if(a[0]=='-'||a[2]=='Z'){T[q][s][0]=-1;} else {T[q][s][0]=a[0]-'0'; T[q][s][1]=a[1]=='R'?1:-1; T[q][s][2]=a[2]-'A';}}
  for(int q=0;q<nst;q++)for(int s=0;s<2;s++)for(int k=0;k<NK;k++)for(int d=0;d<2;d++){snap[q][s][k][d]=malloc(sizeof(int)*N);}
  int buf[N];
  for(int r=0;r<runs;r++){
    memset(tape,0,sizeof tape);
    for(int i=0;i<span;i++) tape[O+i]=xr()&1;
    int p=O+(xr()%span), q=xr()%nst;
    memset(has,0,sizeof has);
    for(int t=0;t<steps;t++){
      if(p<10||p>N-10) break;
      int s=tape[p];
      if(T[q][s][0]<0) break;
      occ[q][s]++;
      for(int k=0;k<NK;k++){ int x=p+k-3;
        // L word: cells [0,x)
        // R word: cells (x, N) read from right: buf[i]=tape[N-1-i], length N-1-x
        for(int d=0;d<2;d++){
          int len; int *w;
          if(d==0){ w=tape; len=x; }
          else { len=N-1-x; for(int i=0;i<len;i++) buf[i]=tape[N-1-i]; w=buf; }
          if(has[q][s][k][d]){
            int c=cmpL(snap[q][s][k][d],snaplen[q][s][k][d],w,len);
            if(c>=0) viol[q][s][k][d][0]++;   // not increasing
            if(c<=0) viol[q][s][k][d][1]++;   // not decreasing
          }
          memcpy(snap[q][s][k][d],w,sizeof(int)*len); snaplen[q][s][k][d]=len; has[q][s][k][d]=1;
        }
      }
      int w=T[q][s][0],dd=T[q][s][1],nq=T[q][s][2];
      tape[p]=w; p+=dd; q=nq;
    }
  }
  for(int q=0;q<nst;q++)for(int s=0;s<2;s++){ if(T[q][s][0]<0||!occ[q][s]) continue;
    for(int k=0;k<NK;k++)for(int d=0;d<2;d++)for(int dir=0;dir<2;dir++)
      if(viol[q][s][k][d][dir]==0) printf("%c%d off %+d side %c %s  (occ %ld)\n",'A'+q,s,k-3,d?'R':'L',dir?"dec":"inc",occ[q][s]);
  }
}
