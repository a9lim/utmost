// M2 right visits: max growth and max steps over all words of n cells (last cell 1), visits in B and C.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// states A0 B1 C2 D3
static int W[4][2], Dd[4][2], Q[4][2];
int main(int argc,char**argv){
  int N0=atoi(argv[1]), N1=atoi(argv[2]);
  // A0 halt; A1 1L B; B0 0R C; B1 1R D; C0 1R B; C1 0L C; D0 1L A; D1 0L D
  int tw[4][2]={{-1,1},{0,1},{1,0},{1,0}}, td[4][2]={{0,-1},{1,1},{1,-1},{-1,-1}}, tq[4][2]={{-1,1},{2,3},{1,2},{0,3}};
  static unsigned char tape[4096];
  for(int n=N0;n<=N1;n++){
    int mg[4]={-99,-99,-99,-99}; long ms=0; long cnt[4]={0}; long esc=0, halt=0, fuel=0;
    unsigned long best=0; int bestq=0;
    for(unsigned long w=(1UL<<(n-1)); w<(1UL<<n); w++){
      for(int q0=1;q0<=2;q0++){
        memset(tape,0,n+200);
        for(int i=0;i<n;i++) tape[1+i]=(w>>i)&1;
        int pos=1,q=q0,hi=n; long st=0; int res=-1;
        while(1){
          int c=tape[pos];
          if(q==0&&c==0){res=-2;break;}
          tape[pos]=tw[q][c]; int d=td[q][c]; q=tq[q][c]; pos+=d; st++;
          if(pos<1){res=q;break;}
          if(pos>hi){ // beyond all ones? check if all blank to the right
            hi=pos;
          }
          if((q==1||q==2)){ int allz=1; for(int k=pos;k<=hi+1;k++) if(tape[k]){allz=0;break;} if(allz){res=-3;break;} }
          if(pos>n+150||st>100000000){res=-4;break;}
        }
        if(res==-3){esc++;continue;} if(res==-2){halt++;continue;} if(res==-4){fuel++;continue;}
        int len=0; for(int k=n+199;k>=1;k--) if(tape[k]){len=k;break;}
        int g=len-n; if(g>mg[q0]){mg[q0]=g; if(q0==1||1){}}
        if(st>ms){ms=st;best=w;bestq=q0;}
      }
    }
    printf("n=%d maxgrowth B %d C %d  maxsteps %ld (q%d w=",n,mg[1],mg[2],ms,bestq);
    for(int i=0;i<n;i++) putchar('0'+((best>>i)&1));
    printf(") esc %ld halt %ld fuel %ld\n",esc,halt,fuel); fflush(stdout);
  }
}
