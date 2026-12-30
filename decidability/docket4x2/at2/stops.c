/* Exhaustive check of NestedAT2.Stops: for every word w of length L (all 2^L, 101s and leading
   zeros included), iterate the frontier map (machine simulation, blank left) until the run halts,
   the head reaches cell -1 (edge: 'stop'), or the frontier word is in the cycler family
   Sigma* CF_j (T|g0..g5)*. Reports counts and the worst visit count; prints any word that
   exceeds the visit cap.
   Usage: stops L0 L1 cap            every word of L0..L1 cells
          stops L0 L1 cap N seed     N random words, lengths uniform in L0..L1 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXT (1<<22)
static unsigned char tape[MAXT];
static const char *CF[10]={"11111100000001000100111","1111000110001111100100001","111100000000000001001001001",
"11000110001000000011111110011","1100011000100000001111100011001","110000000000111100001111000100111",
"11000000000011110000000111100100001","1100000000001100011111110001001001001","110000000000000000000000000010011110011",
"11000000000000000000000000001001100011001"};
static const char *BL[7]={"00100","00111111100","00111110","0011100000","001000111100","001000110","00100000000"};
static int cfl[10],bll[7];
static int endswith(int n,const char*s,int l){ if(n<l) return 0; for(int i=0;i<l;i++) if(tape[n-l+i]!=(s[i]-'0')) return 0; return 1;}
static int pf(int n){ /* recursive strip */
  for(int j=0;j<10;j++) if(endswith(n,CF[j],cfl[j])) return 1;
  for(int b=0;b<7;b++) if(endswith(n,BL[b],bll[b]) && pf(n-bll[b])) return 1;
  return 0;
}
/* run from D on frontier cell n (blank right); return new frontier, -1 halt, -2 edge, -3 overflow */
static long long steps; static int maxpos=0;
static int visit(int n){
  int pos=n, q=3, hi=n; /* hi: first cell of all-blank region */
  int first=1;
  for(;;){
    if(pos<0) return -2;
    if(pos>=MAXT-2) return -3;
    if(q==3 && !first && pos>=hi && tape[pos]==0) return pos;
    first=0;
    int s=tape[pos]; int w,d,nq;
    switch(q*2+s){
      case 0: w=1;d=-1;nq=0;break; case 1: w=0;d=-1;nq=1;break;
      case 2: w=1;d=-1;nq=2;break; case 3: w=0;d=1;nq=3;break;
      case 4: w=0;d=-1;nq=0;break; case 5: return -1;
      case 6: w=0;d=1;nq=1;break; default: w=1;d=1;nq=3;break;
    }
    tape[pos]=w; if(w && pos>=hi) hi=pos+1;
    if(pos>maxpos) maxpos=pos;
    pos+=d; q=nq; steps++;
  }
}
static int run(int L,int cap,int *visits){ /* the word is in tape[0..L) */
  int n=L, k, res=-9;
  if(pf(n)) { *visits=0; return 2; }   /* already in the family: Stops needs a step, but the */
  for(k=1;k<=cap;k++){                 /* first step stays in it (pf_step) */
    int r=visit(n);
    if(r<0){ res=r; break; }
    n=r;
    if(pf(n)){ res=1; break; }
  }
  *visits=k; return res;
}
int main(int argc,char**argv){
  int L0=atoi(argv[1]), L1=atoi(argv[2]), cap=atoi(argv[3]);
  for(int j=0;j<10;j++) cfl[j]=strlen(CF[j]); for(int b=0;b<7;b++) bll[b]=strlen(BL[b]);
  if(argc>5){
    long long N=atoll(argv[4]); srand(atoi(argv[5]));
    long long cnt[4]={0}; int worst=0;
    for(long long it=0;it<N;it++){
      int L=L0+rand()%(L1-L0+1);
      memset(tape,0,(maxpos>L?maxpos:L)+64); maxpos=0;
      static unsigned char w0[4096];
      for(int i=0;i<L;i++) tape[i]=w0[i]=rand()&1;
      int k, res=run(L,cap,&k);
      if(res==-1) cnt[0]++; else if(res==-2) cnt[1]++; else if(res>=1) cnt[2]++;
      else { printf("CAP L=%d w=",L); for(int i=0;i<L;i++) putchar('0'+w0[i]); printf(" res=%d\n",res); fflush(stdout); cnt[3]++; }
      if(res!=-9 && k>worst) worst=k;
    }
    printf("random L=%d..%d N=%lld halt=%lld edge=%lld family=%lld capped=%lld worst=%d\n",
           L0,L1,N,cnt[0],cnt[1],cnt[2],cnt[3],worst);
    return 0;
  }
  for(int L=L0;L<=L1;L++){
    long long cnt[4]={0}; int worst=0; long long worstw=0;
    for(long long x=0;x<(1LL<<L);x++){
      memset(tape,0,(maxpos>L?maxpos:L)+64); maxpos=0;
      for(int i=0;i<L;i++) tape[i]=(x>>(L-1-i))&1;
      int k, res=run(L,cap,&k);
      if(res==-1) cnt[0]++; else if(res==-2) cnt[1]++; else if(res==1) cnt[2]++;
      else if(res==2) cnt[3]++;
      else { printf("CAP L=%d w=",L); for(int i=0;i<L;i++) putchar('0'+((x>>(L-1-i))&1)); printf(" res=%d\n",res); fflush(stdout); }
      if(res!=-9 && k>worst){ worst=k; worstw=x; }
    }
    printf("L=%d halt=%lld edge=%lld family=%lld startin=%lld worst=%d (",L,cnt[0],cnt[1],cnt[2],cnt[3],worst);
    for(int i=0;i<L;i++) putchar('0'+((worstw>>(L-1-i))&1)); printf(")\n"); fflush(stdout);
  }
}
