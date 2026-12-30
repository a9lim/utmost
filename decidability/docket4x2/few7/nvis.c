// count returns from visit word: PRE=0000100 then word bits. usage: nvis U Z  (prefix length U, suffix length Z)
// prints for each prefix u (len<=U) the vector of n(u z) over all z of len Z (as hash), number of distinct classes
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int Wt[4][2]={{-1,0},{1,0},{1,0},{0,1}};
int Dd[4][2]={{0,-1},{1,-1},{1,1},{-1,-1}};
int Nx[4][2]={{-1,1},{2,3},{1,2},{2,0}};
#define OFF 512
#define SZ 1024
static unsigned char tape[SZ];
int nret(const unsigned char*w,int n,long maxsteps){
  memset(tape,0,SZ);
  const char*pre="0000100";
  for(int i=0;i<7;i++) tape[OFF+i]=pre[i]-'0';
  for(int i=0;i<n;i++) tape[OFF+7+i]=w[i];
  int len=7+n; int q=2,p=OFF,lo=OFF; int nv=0;
  for(long t=0;t<maxsteps;t++){
    int x=tape[p];
    if(t>0&&q==2&&x==0&&p<=lo&&tape[p+1]==0&&tape[p+2]==0&&tape[p+3]==0&&tape[p+4]==1&&tape[p+5]==0&&tape[p+6]==0) nv++;
    if(Wt[q][x]<0) return nv;
    tape[p]=Wt[q][x]; p+=Dd[q][x]; q=Nx[q][x];
    if(p<lo) lo=p;
    if(p>=OFF+len+1) return nv+100; // escape marker
    if(p<20) return nv+200;
  }
  return -1;
}
int main(int argc,char**argv){
  int U=atoi(argv[1]), Z=atoi(argv[2]);
  unsigned char w[64];
  // classes: map vector -> id
  int nz=1<<Z; int *vec=malloc(sizeof(int)*nz);
  #define MAXC 100000
  static unsigned long long hashes[MAXC]; int nc=0;
  for(int u=0;u<=U;u++){
    int ncl_before=nc;
    for(long b=0;b<(1L<<u);b++){
      for(int i=0;i<u;i++) w[i]=(b>>i)&1;
      unsigned long long h=1469598103934665603ULL;
      for(int z=0;z<nz;z++){
        for(int i=0;i<Z;i++) w[u+i]=(z>>i)&1;
        int r=nret(w,u+Z,2000000);
        h=(h^(unsigned long long)(r+7))*1099511628211ULL;
      }
      int found=0; for(int c=0;c<nc;c++) if(hashes[c]==h){found=1;break;}
      if(!found && nc<MAXC) hashes[nc++]=h;
    }
    printf("prefix len %d: classes so far %d (new %d)\n",u,nc,nc-ncl_before); fflush(stdout);
  }
}
