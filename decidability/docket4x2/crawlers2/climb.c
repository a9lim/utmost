// Hill-climb words to maximize right (or left) overshoot of a halting run.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2],D[4][2],N[4][2],H[4][2];
void parse(const char*s){int q=0,k=0;for(const char*p=s;*p;){if(*p=='_'){p++;continue;}
 if(p[0]=='-'||p[2]=='Z'){H[q][k]=1;}else{H[q][k]=0;W[q][k]=p[0]-'0';D[q][k]=p[1]=='R'?1:-1;N[q][k]=p[2]-'A';}
 p+=3;k++;if(k==2){k=0;q++;}}}
#define SZ 65536
#define OFF 32768
static unsigned char tape[SZ];
static unsigned long long rs=88172645463325252ULL;
unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int L,side;long lim;
int eval(unsigned char*w,int q0,int p0){
   memset(tape+OFF-3000,0,L+6000);
   for(int i=0;i<L;i++)tape[OFF+i]=w[i];
   int q=q0,p=OFF+p0,lo=p,hi=p;long t;
   for(t=0;t<lim;t++){int s=tape[p];if(H[q][s]){int ol=OFF-lo;if(ol<0)ol=0;int orr=hi-(OFF+L-1);if(orr<0)orr=0;return side?orr:ol;}
    tape[p]=W[q][s];p+=D[q][s];q=N[q][s];if(p<lo)lo=p;if(p>hi)hi=p;
    if(p<OFF-2500||p>OFF+L+2500)return -1;}
   return -1;}
int main(int argc,char**argv){parse(argv[1]);L=atoi(argv[2]);side=atoi(argv[3]);int restarts=atoi(argv[4]);lim=atol(argv[5]);rs+=atoi(argv[6]);
 unsigned char w[4096],b[4096];int best=-1;
 for(int r=0;r<restarts;r++){
   for(int i=0;i<L;i++)w[i]=xr()&1;int q=xr()%4,p=xr()%L;int v=eval(w,q,p);
   for(int it=0;it<3000;it++){memcpy(b,w,L);int nq=q,np=p;int k=1+xr()%3;for(int j=0;j<k;j++)b[xr()%L]^=1;if(xr()%10==0)nq=xr()%4;if(xr()%10==0)np=xr()%L;
     int v2=eval(b,nq,np);if(v2>=v){v=v2;memcpy(w,b,L);q=nq;p=np;}}
   if(v>best){best=v;printf("best %d q%c p%d ",v,'A'+q,p);for(int i=0;i<L;i++)putchar('0'+w[i]);printf("\n");fflush(stdout);}
 }}
