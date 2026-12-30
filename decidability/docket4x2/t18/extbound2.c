#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 1024
#define OFF 400
int c[N];
int run(int mode,int p,int lo,int hi,int *el,int *er){
  int mn=lo,mx=hi; long s=0;
  for(;;){
    s++; if(s>10000000){return 9;}
    if(mode==0){ if(p>mx){*el=lo-mn;*er=mx-hi;return 2;}
      int a=c[p],b=c[p+1];
      if(a==0){c[p+1]=1-b; if(c[p+1]&&p+1>mx)mx=p+1; p+=2;}
      else if(b==1){c[p]=0;c[p+1]=0;p-=1;}
      else {c[p+1]=1; if(p+1>mx)mx=p+1; mode=1;p-=1;}
    } else { if(p<mn){*el=lo-mn;*er=mx-hi;return 1;}
      if(c[p]==0){c[p]=1; if(p<mn)mn=p; p-=1;}
      else if(c[p-1]==1){*el=lo-mn;*er=mx-hi;return 0;}
      else if(c[p-2]==1){c[p-1]=1;c[p]=0;p-=3;}
      else {c[p-1]=1; if(p-1<mn)mn=p-1; c[p]=0; mode=0;}
    }
  }
}
int main(int argc,char**argv){
  int Lmax=atoi(argv[1]);
  for(int L=1;L<=Lmax;L++){
    int b00=-99,bz=-99,bzr=-99,bzr2=-99; unsigned w00=0;
    for(unsigned w=0; w<(1u<<L); w++){
      if(!(w&1) || !(w>>(L-1)&1)) continue;
      int n00=0,nz=0,nzr=0,nzr2=0;
      for(int i=0;i<L;i++){int b=(w>>i)&1; if(!b)nz++; if(i+1<L && !b && !((w>>(i+1))&1)) n00++;
        if(!b && (i==0||((w>>(i-1))&1))){ int k=i; while(k<L && !((w>>k)&1)) k++; nzr++; if(k-i>=2) nzr2++; }}
      for(int mode=0;mode<2;mode++) for(int p=-2;p<=L+1;p++){
        memset(c,0,sizeof c);
        for(int i=0;i<L;i++){c[OFF+i]=(w>>i)&1;}
        int el,er; int r=run(mode,OFF+p,OFF,OFF+L-1,&el,&er);
        if(r==9){printf("NONTERM\n");continue;}
        if(el-n00>b00){b00=el-n00;w00=w;}
        if(el-nz>bz)bz=el-nz;
        if(el-nzr>bzr)bzr=el-nzr;
        if(el-nzr2>bzr2)bzr2=el-nzr2;
      }
    }
    printf("L=%2d max(left-#00)=%d max(left-#0)=%d max(left-#0runs)=%d max(left-#0runs>=2)=%d  w=",L,b00,bz,bzr,bzr2);
    for(int i=0;i<L;i++)putchar('0'+((w00>>i)&1)); printf("\n"); fflush(stdout);
  }
}
