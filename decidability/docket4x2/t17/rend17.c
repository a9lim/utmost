#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 2048
#define OFF 900
int c[N];
long cnt[20][1<<10];
int run(int mode,int p,int lo,int hi){
  int mn=lo,mx=hi; long s=0; int g=0;
  for(;;){
    s++; if(s>5000000)return 9;
    if(mode==0){
      if(p<mn)return 1;
      if(c[p]==0){c[p]=1; if(p>mx){mx=p;} p--; }
      else if(c[p-1]==1)return 0;
      else if(c[p-2]==0){c[p-2]=1;c[p-1]=1;c[p]=0; if(p-2<mn)mn=p-2; p-=3;}
      else {c[p-2]=0; mode=1; p++;}
    } else {
      if(p>mx)return 2;
      if(p==mx && c[p]==1 && c[p-2]==0 && c[p-3]==1)return 3;
      if(c[p]==0){c[p-1]=0;c[p]=1; p++;}
      else if(c[p+1]==0){ c[p]=0; mode=0; 
         if(p==mx){ // right growth event: record c[p-3..p] before? record window after fills: p-7..p+2 (as will be) 
            g++; int key=0; for(int k=0;k<10;k++) key|=c[p-7+k]<<k; if(g<20) cnt[g][key]++; }
         p+=2;}
      else {c[p]=0; p+=2;}
    }
  }
}
int main(int argc,char**argv){
  int Lmax=atoi(argv[1]);
  for(int L=1;L<=Lmax;L++)
    for(unsigned w=0; w<(1u<<L); w++){
      if(!(w&1) || !(w>>(L-1)&1)) continue;
      for(int mode=0;mode<2;mode++) for(int p=-1;p<=L+1;p++){
        if(mode==1 && (p<1 || !((w>>(p-1))&1))) continue;
        memset(c,0,sizeof c);
        for(int i=0;i<L;i++){c[OFF+i]=(w>>i)&1;}
        run(mode,OFF+p,OFF,OFF+L-1);
      }
    }
  for(int g=1;g<20;g++){ int any=0; for(int k=0;k<(1<<10);k++) if(cnt[g][k]){ if(!any)printf("growth #%d (cells p-7..p+2 at D2a, before fills):",g); any=1; printf(" ");for(int i=0;i<10;i++)putchar('0'+((k>>i)&1)); printf("(%ld)",cnt[g][k]);} if(any)printf("\n");}
}
