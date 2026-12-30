// for each Z: run from (Z,B,1101) until the first further growth; record min stack height h before it.
// gadget X = Z[h:], top T = stack[h:] at growth. Print distinct T (with an example X).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXL (1<<16)
static char S[MAXL]; static int sp; static char R[2*MAXL]; static int rs,re;
int runZ(const char*Z,int nz,int*minh,char*T,int*tn){
  sp=0; for(int i=0;i<nz;i++) S[sp++]=Z[i]; *minh=nz;
  rs=MAXL; re=MAXL; R[re++]=1;R[re++]=1;R[re++]=0;R[re++]=1;
  int mode=1; char q='B';
  for(long t=0;t<100000000L;t++){
    if(mode==0){ int len=re-rs;
      if(len==0) return 3;
      if(len==4&&R[rs]==1&&R[rs+1]==1&&R[rs+2]==0&&R[rs+3]==1) return 4;
      if(R[rs]==0){S[sp++]=0;rs++;continue;}
      if(len>=2&&R[rs+1]==1){S[sp++]=1;rs+=2;continue;}
      if(len==1){ *tn=sp-*minh; memcpy(T,S+*minh,*tn); return 9; }
      rs+=2; R[--rs]=1;R[--rs]=0;R[--rs]=1;R[--rs]=1; mode=1;q='B';continue;
    } else {
      if(sp==0) return q=='A'?0:(q=='B'?1:2);
      char f=S[--sp]; if(sp<*minh)*minh=sp;
      if(f==0){ if(q=='A'){q='B';R[--rs]=0;} else if(q=='B'){q='C';R[--rs]=1;} else {q='B';R[--rs]=1;} }
      else { if(q=='A'){q='B';R[--rs]=1;R[--rs]=1;} else if(q=='B'){q='A';R[--rs]=1;R[--rs]=0;} else {S[sp++]=0;rs++;mode=0;} }
    }
  }
  return 5;
}
int main(int argc,char**argv){
  int n=atoi(argv[1]); char Z[64],T[4096]; int tn,mh;
  for(int k=0;k<=n;k++) for(long m=0;m<(1L<<k);m++){
    for(int i=0;i<k;i++) Z[i]=(m>>i)&1;
    int o=runZ(Z,k,&mh,T,&tn);
    if(o==9 && mh>0){ // gadget with untouched prefix of length mh
      printf("X=");for(int i=mh;i<k;i++)putchar(Z[i]?'b':'a'); printf(" T=");for(int i=0;i<tn;i++)putchar(T[i]?'b':'a'); printf("\n");
    }
  }
}
