// lazy DFS over unknown frames below a known stack. args: T(bottom-first, may be '-') q0 w0 D maxreport
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXL 8192
typedef struct { char S[MAXL]; int sp; char R[2*MAXL]; int rs,re; int mode; char q; char Y[64]; int ny; } St;
static St st[80]; // DFS stack by depth
long found=0, deep=0, cut=0; int D, maxrep;
void report(St*s){ found++; if(found<=maxrep){ printf("growth: Y1(top-first)="); for(int i=0;i<s->ny;i++) putchar(s->Y[i]?'b':'a'); printf(" T'="); for(int i=0;i<s->sp;i++) putchar(s->S[i]?'b':'a'); printf("\n"); fflush(stdout);} }
void run(int d){
  St*s=&st[d];
  for(long t=0;t<100000000L;t++){
    if(s->mode==0){ int len=s->re-s->rs; char*R=s->R; int rs=s->rs;
      if(len==0){cut++;return;}
      if(len==4&&R[rs]==1&&R[rs+1]==1&&R[rs+2]==0&&R[rs+3]==1){cut++;return;}
      if(R[rs]==0){s->S[s->sp++]=0;s->rs++;continue;}
      if(len>=2&&R[rs+1]==1){s->S[s->sp++]=1;s->rs+=2;continue;}
      if(len==1){report(s);return;}
      s->rs+=2; R[--s->rs]=1;R[--s->rs]=0;R[--s->rs]=1;R[--s->rs]=1; s->mode=1;s->q='B';continue;
    } else {
      if(s->sp==0){
        if(s->ny>=D){deep++;return;}
        for(int f=0;f<2;f++){ St*n=&st[d+1]; memcpy(n,s,sizeof(St)); n->S[0]=f; n->sp=1; n->Y[n->ny++]=f; run(d+1);} return;
      }
      char f=s->S[--s->sp]; char*R=s->R;
      if(f==0){ if(s->q=='A'){s->q='B';R[--s->rs]=0;} else if(s->q=='B'){s->q='C';R[--s->rs]=1;} else {s->q='B';R[--s->rs]=1;} }
      else { if(s->q=='A'){s->q='B';R[--s->rs]=1;R[--s->rs]=1;} else if(s->q=='B'){s->q='A';R[--s->rs]=1;R[--s->rs]=0;} else {s->S[s->sp++]=0;s->rs++;s->mode=0;} }
      if(s->rs<8){fprintf(stderr,"ovf\n");exit(1);}
    }
  }
}
int main(int argc,char**argv){
  const char*T=argv[1]; char q0=argv[2][0]; const char*w0=argv[3]; D=atoi(argv[4]); maxrep=argc>5?atoi(argv[5]):10;
  St*s=&st[0]; s->sp=0; if(T[0]!='-') for(int i=0;T[i];i++) s->S[s->sp++]=T[i]=='b';
  s->rs=MAXL; s->re=MAXL; int L=strlen(w0); for(int i=0;i<L;i++) s->R[s->re++]=w0[i]-'0'; s->rs=MAXL; // R[rs..re)
  // fix: R from rs=MAXL, re=MAXL+L
  s->mode=(q0=='P')?0:1; s->q=q0; s->ny=0;
  run(0);
  printf("found %ld deep %ld cut %ld\n",found,deep,cut);
}
