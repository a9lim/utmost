// Check a candidate measure on all call edges (parent visit at cell p in state q on the word from p,
// child visit at p+1 in state q' on the word from p+1, at the moment of the call) for M2 right visits.
// measure: coefficients for len, #01, #10, #11, isB, w0 (front cell), w1 (second cell); words padded with one blank.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXT 4096
static unsigned char t[MAXT]; static int hi;  // hi: index bound for last1 search
static double co[16]; static int nco;
static long nedges, nbad; static int maxbadprint=20;
static int last1(){ while(hi>0 && !t[hi]) hi--; return hi; }
static void feats(int p, double*f){
  int L=last1(); int len = (L>=p)? L-p+1 : 0;
  int c01=0,c10=0,c11=0;
  for(int i=p;i<=L;i++){ int a=t[i], b=t[i+1]; if(!a&&b)c01++; if(a&&!b)c10++; if(a&&b)c11++; }
  f[0]=len; f[1]=c01; f[2]=c10; f[3]=c11; f[5]=t[p]; f[6]=t[p+1]; f[7]=t[p+2];
}
static double mu(int p,int q){ double f[8]; feats(p,f); f[4]=(q==1); double s=0; for(int i=0;i<8;i++) s+=co[i]*f[i]; return s; }
static void pw(int p){ int L=last1(); for(int i=p;i<=L;i++) putchar('0'+t[i]); }
// states A0 B1 C2 D3. returns state, or -1 escape, -2 halt
static int V(int q,int p){
  // visit at cell p entered from the left in state q
  while(1){
    if(p>=MAXT-4){ fprintf(stderr,"overflow\n"); exit(1); }
    int c=t[p];
    if(q==1||q==2){ int L=last1(); if(p>L) return -1; }
    if(q==0){ if(c==0) return -2; t[p]=1; return 1; }
    if(q==2&&c==1){ t[p]=0; return 2; }
    if(q==3){ if(c==0){ t[p]=1; if(p>hi)hi=p; return 0;} t[p]=0; return 3; }
    int q2;
    if(q==1&&c==0){ t[p]=0; q2=2; }
    else if(q==1&&c==1){ t[p]=1; q2=3; }
    else { t[p]=1; q2=1; } // C0
    if(q2==1||q2==2){
      // edge: parent (q, word from p) -> child (q2, word from p+1). parent's measure uses the tape before this cell write? use the state at the call: parent word as it was at the start of this cell's step
      nedges++;
      double mc=mu(p+1,q2);
      // parent's measure at the parent's call time is stored on stack; approximate: we pass it in via global stack
      extern double pstack[]; extern int sp;
      if(!(mc < pstack[sp-1])){ nbad++; if(nbad<=maxbadprint){ printf("bad edge: child %c ",'A'+q2); pw(p+1); printf(" mu %.2f >= parent mu %.2f\n",mc,pstack[sp-1]); } }
      extern double pstack[]; pstack[sp++]=mc;
      int r=V(q2,p+1);
      sp--;
      if(r<0) return r;
      q=r;
    } else {
      int r=V(q2,p+1);
      if(r<0) return r;
      q=r;
    }
  }
}
double pstack[100000]; int sp=0;
int main(int argc,char**argv){
  int N0=atoi(argv[1]),N1=atoi(argv[2]); nco=argc-3; for(int i=0;i<nco;i++) co[i]=atof(argv[3+i]);
  for(int n=N0;n<=N1;n++){
    for(unsigned long w=(1UL<<(n-1)); w<(1UL<<n); w++){
      for(int q0=1;q0<=2;q0++){
        memset(t,0,n+64); for(int i=0;i<n;i++) t[1+i]=(w>>i)&1; hi=n+2;
        sp=0; pstack[sp++]=mu(1,q0);
        V(q0,1);
      }
    }
    printf("n=%d edges %ld bad %ld\n",n,nedges,nbad); fflush(stdout);
  }
}
