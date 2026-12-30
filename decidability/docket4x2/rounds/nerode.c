// Myhill-Nerode estimate for F(L) = number of right visits (R-empty start, B on last cell of L which is 1)
// Left automaton reads L from the far end. Classes of prefixes p (len <= P) by vector F(p s) for all s of len <= S
// with s nonempty ending in 1 (B cell is 1). Also prefix p can be anything (leading zeros = blank).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W 8192
static unsigned char x[W];
static int runL(const unsigned char *L, int n){
  int off=W/2; memset(x+off-600,0,1200+n);
  for(int i=0;i<n;i++) x[off+i]=L[i];
  x[off+n]=0; x[off+n+1]=1;
  int hi=off+n+1, b=off+n-1, rv=0;
  while(1){
    int r=b; while(x[r]) r--;
    x[r]=1; x[r-1]^=1;
    int k=1; while(x[r+2*k]) k++;
    int p=r+2*k;
    for(int j=r+1;j<p;j+=2) x[j]^=1;
    x[p]=1; if(p>hi){hi=p; rv++;}
    if(x[p-1]) break;
    b=p-2;
  }
  return rv;
}
int main(int argc,char**argv){
  int P=atoi(argv[1]), S=atoi(argv[2]);
  // enumerate suffixes: all words of length 1..S ending in 1
  int ns=0; static unsigned char sw[1<<16][20]; static int sl[1<<16];
  for(int len=1;len<=S;len++) for(int w=0;w<(1<<(len-1));w++){ for(int i=0;i<len-1;i++) sw[ns][i]=(w>>i)&1; sw[ns][len-1]=1; sl[ns]=len; ns++; }
  // prefixes: all words of length exactly P (leading zeros model shorter prefixes)
  int np=1<<P; unsigned char *vec=malloc((size_t)np*ns);
  unsigned char L[64];
  for(int pw=0;pw<np;pw++){
    for(int i=0;i<P;i++) L[i]=(pw>>(P-1-i))&1;
    for(int s=0;s<ns;s++){ memcpy(L+P,sw[s],sl[s]); vec[(size_t)pw*ns+s]=runL(L,P+sl[s]); }
  }
  // count distinct vectors
  int *cls=malloc(np*sizeof(int)); int nc=0; int *rep=malloc(np*sizeof(int));
  for(int pw=0;pw<np;pw++){
    int f=-1; for(int c=0;c<nc;c++) if(!memcmp(vec+(size_t)rep[c]*ns, vec+(size_t)pw*ns, ns)){f=c;break;}
    if(f<0){rep[nc]=pw;f=nc++;} cls[pw]=f;
  }
  printf("P=%d S=%d: %d classes of prefixes\n",P,S,nc);
}
