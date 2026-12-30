// tmat SPEC K MAXSTEPS : for each (q,s) print rows: q s L R T, L,R words of len<=K (near end first, far cell 1),
// T = steps to halt or to reach a blank-beyond sweeper (state that only moves away over blanks forever); -1 if unresolved.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[8][2],Dd[8][2],Q[8][2],H[8][2],m, SR[8], SLf[8];
#define TL 400000
unsigned char tape[TL];
long sim(int q,int s,unsigned lw,int ll,unsigned rw,int rl,long MS){
  int base=TL/2;
  for(int i=0;i<ll;i++) tape[base-1-i]=(lw>>i)&1;
  tape[base]=s; for(int i=0;i<rl;i++) tape[base+1+i]=(rw>>i)&1;
  int pos=base, st=q, lo=base-ll, hi=base+rl, vlo=lo, vhi=hi; long t=0, res=-1;
  while(hi>=lo && tape[hi]==0) hi--; while(lo<=hi && tape[lo]==0) lo++; if(lo>hi){lo=base;hi=base-1;}
  for(t=0;t<MS;t++){
    int x=tape[pos];
    if(H[st][x]){res=t;break;}
    if(pos>hi && SR[st]){res=t;break;}
    if(pos<lo && SLf[st]){res=t;break;}
    tape[pos]=W[st][x]; if(W[st][x]){ if(pos>hi) hi=pos; if(pos<lo) lo=pos;} else { if(pos==hi) while(hi>vlo-2 && tape[hi]==0) hi--; if(pos==lo) while(lo<vhi+2 && tape[lo]==0) lo++; } int d=Dd[st][x]; st=Q[st][x]; pos+=d;
    if(pos>vhi) vhi=pos; if(pos<vlo) vlo=pos;
    if(pos<2||pos>TL-3) break;
  }
  for(int i=vlo-1;i<=vhi+1;i++) tape[i]=0;
  return res;
}
int main(int argc,char**argv){
  char*s=argv[1]; int K=atoi(argv[2]); long MS=atol(argv[3]);
  m=(strlen(s)+1)/7;
  for(int q=0;q<m;q++)for(int x=0;x<2;x++){char*a=s+7*q+3*x; if(a[0]=='-'||a[2]=='Z'){H[q][x]=1;}else{H[q][x]=0;W[q][x]=a[0]-'0';Dd[q][x]=a[1]=='L'?-1:1;Q[q][x]=a[2]-'A';}}
  for(int q=0;q<m;q++){ for(int dir=-1;dir<=1;dir+=2){ int st=q, ok=1; for(int k=0;k<=m;k++){ if(H[st][0]||Dd[st][0]!=dir){ok=0;break;} st=Q[st][0]; } if(dir==1)SR[q]=ok; else SLf[q]=ok; } }
  fprintf(stderr,"SR:"); for(int q=0;q<m;q++) if(SR[q]) fprintf(stderr,"%c",'A'+q); fprintf(stderr," SL:"); for(int q=0;q<m;q++) if(SLf[q]) fprintf(stderr,"%c",'A'+q); fprintf(stderr,"\n");
  for(int q=0;q<m;q++) for(int sy=0;sy<2;sy++)
  for(int ll=0;ll<=K;ll++) for(unsigned lw=(ll?1u<<(ll-1):0); lw<(1u<<ll) || (ll==0&&lw==0); lw++){
    for(int rl=0;rl<=K;rl++) for(unsigned rw=(rl?1u<<(rl-1):0); rw<(1u<<rl) || (rl==0&&rw==0); rw++){
      long T=sim(q,sy,lw,ll,rw,rl,MS);
      printf("%d %d %u %d %u %d %ld\n",q,sy,lw,ll,rw,rl,T);
      if(rl==0) break;
    }
    if(ll==0) break;
  }
}
