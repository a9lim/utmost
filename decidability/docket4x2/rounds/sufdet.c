// For R-empty starts (B on last cell of L, then 0 1), check whether rv (right visits) is determined
// by the last k cells of L, over all L of length n.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 8192
static unsigned char x[W];
int runL(long w,int n,int*lvp){
  memset(x+W/2-300,0,600+n); int off=W/2;
  for(int i=0;i<n-1;i++) x[off+i]=(w>>i)&1;
  x[off+n-1]=1; x[off+n]=0; x[off+n+1]=1;
  int lo=off, hi=off+n+1, b=off+n-1, rv=0, lv=0;
  while(1){
    int r=b; while(x[r]) r--;
    if(r<lo) {lv++; lo=r-1;}
    x[r]=1; x[r-1]^=1;
    int k=1; while(x[r+2*k]) k++;
    int p=r+2*k;
    for(int j=r+1;j<p;j+=2) x[j]^=1;
    x[p]=1; if(p>hi){hi=p; rv++;}
    if(x[p-1]) break;
    b=p-2;
  }
  *lvp=lv; return rv;
}
int main(int argc,char**argv){
  int n=atoi(argv[1]), k=atoi(argv[2]);
  // table indexed by suffix (last k cells, the last forced 1): store min/max rv, only for runs with lv==0
  int S=1<<(k-1); int *mn=malloc(S*sizeof(int)),*mx=malloc(S*sizeof(int));
  for(int s=0;s<S;s++){mn[s]=99;mx[s]=-1;}
  for(long w=0; w<(1L<<(n-1)); w++){
    int lv; int rv=runL(w,n,&lv);
    if(lv) continue;
    int s=(int)(w>>(n-k)) & (S-1);
    if(rv<mn[s])mn[s]=rv; if(rv>mx[s])mx[s]=rv;
  }
  int bad=0, maxrv=0;
  for(int s=0;s<S;s++){ if(mx[s]>=0 && mn[s]!=mx[s]) bad++; if(mx[s]>maxrv) maxrv=mx[s]; }
  printf("n=%d k=%d suffixes not determining rv (lv=0 runs): %d of %d; max rv %d\n",n,k,bad,S,maxrv);
}
