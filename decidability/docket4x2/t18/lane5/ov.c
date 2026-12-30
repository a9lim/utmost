// overshoot of halting runs of a (4,2) TM. usage: ov SPEC L N SEED FUEL
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2],D[4][2],Q[4][2],H[4][2];
void parse(const char*s){int q=0,k=0;for(const char*p=s;*p;){if(*p=='_'){p++;continue;}
 int sym=k%2; if(p[0]=='-'){H[q][sym]=1;} else {H[q][sym]=0;W[q][sym]=p[0]-'0';D[q][sym]=p[1]=='R'?1:-1;Q[q][sym]=p[2]-'A';}
 p+=3;k++;if(k%2==0)q++;}}
#define TL 20000
unsigned char t[TL];
unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int argc,char**argv){parse(argv[1]);int L=atoi(argv[2]);long N=atol(argv[3]);rs^=atol(argv[4])*2654435761ULL;long F=atol(argv[5]);
 long hist[64]={0},histl[64]={0}; long nh=0;
 for(long it=0;it<N;it++){memset(t,0,sizeof t);int o=TL/2;int len=1+xr()%L;for(int i=0;i<len;i++)t[o+i]=xr()&1;
  int pos=o+xr()%len,q=xr()%4;int lo=o,hi=o+len-1;int mx=hi,mn=lo;int halted=0;
  for(long s=0;s<F;s++){int c=t[pos];if(H[q][c]){halted=1;break;}t[pos]=W[q][c];int d=D[q][c];q=Q[q][c];pos+=d;if(pos>mx)mx=pos;if(pos<mn)mn=pos;if(pos<2||pos>TL-3)break;}
  if(halted){nh++;int r=mx-hi;int l=lo-mn;if(r>63)r=63;if(l>63)l=63;hist[r]++;histl[l]++;}}
 printf("halting %ld\nright:",nh);for(int i=0;i<64;i++)if(hist[i])printf(" %d:%ld",i,hist[i]);printf("\nleft:");for(int i=0;i<64;i++)if(histl[i])printf(" %d:%ld",i,histl[i]);printf("\n");}
