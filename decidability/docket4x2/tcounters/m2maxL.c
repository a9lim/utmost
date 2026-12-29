// M2 right visits in B and C on every word of n cells: most cells past the far end the visit ever writes a 1 on. Usage: m2maxL N0 N1 SHARDS SHARD (hash-sharded; run SHARDS copies). Loops for ever if some visit does not end, so finishing is also a termination census.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  int N0=atoi(argv[1]), N1=atoi(argv[2]); unsigned long SH=atoi(argv[3]), SI=atoi(argv[4]);
  int tw[4][2]={{-1,1},{0,1},{1,0},{1,0}}, td[4][2]={{0,-1},{1,1},{1,-1},{-1,-1}}, tq[4][2]={{-1,1},{2,3},{1,2},{0,3}};
  static unsigned char tape[4096];
  for(int n=N0;n<=N1;n++){
    int mg=-99; unsigned long bw=0; int bq=0; int mgret=-99;
    int byones[64]; for(int i=0;i<64;i++) byones[i]=-99;
    for(unsigned long w=(1UL<<(n-1)); w<(1UL<<n); w++){ if((((w*0x9E3779B97F4A7C15UL)>>40)%SH)!=SI) continue;
      int ones=__builtin_popcountl(w);
      for(int q0=1;q0<=2;q0++){
        memset(tape,0,n+200);
        for(int i=0;i<n;i++) tape[1+i]=(w>>i)&1;
        int pos=1,q=q0,hi=n; long st=0; int res=-1; int maxpos=n;
        while(1){
          int c=tape[pos];
          if(q==0&&c==0){res=-2;break;}
          tape[pos]=tw[q][c]; int d=td[q][c]; q=tq[q][c];
          if(tape[pos] && pos>maxpos) maxpos=pos;
          pos+=d; st++;
          if(pos<1){res=q;break;}
          if(pos>hi) hi=pos;
          if((q==1||q==2)){ int allz=1; for(int k=pos;k<=hi+1;k++) if(tape[k]){allz=0;break;} if(allz){res=-3;break;} }
        }
        int g=maxpos-n;
        if(g>mg){mg=g;bw=w;bq=q0;}
        if(g>byones[ones]) byones[ones]=g;
      }
    }
    printf("n=%d max in-visit growth %d (q%d w=",n,mg,bq);
    for(int i=0;i<n;i++) putchar('0'+((bw>>i)&1));
    printf(")  by #ones:");
    for(int i=1;i<=n;i++) printf(" %d",byones[i]);
    printf("\n"); fflush(stdout);
  }
}
