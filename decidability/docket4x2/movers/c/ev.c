/* ev.c: max visits per run to B on a blank beyond the support (right: blank right half; left: blank left
 * half), over every start of L cells, all states and head positions. ./ev SPEC CAP L... */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[4][2],D[4][2],N[4][2],H[4][2];
int main(int argc,char**argv){
  char*s=argv[1]; int cap=atoi(argv[2]);
  for(int q=0;q<4;q++)for(int x=0;x<2;x++){char*c=s+q*7+x*3; if(c[0]=='-'){H[q][x]=1;continue;} H[q][x]=0;W[q][x]=c[0]-'0';D[q][x]=c[1]=='R'?1:-1;N[q][x]=c[2]-'A';}
  int n=2*cap+64; unsigned char*tape=malloc(n);
  for(int a=3;a<argc;a++){int L=atoi(argv[a]); int hR=0,hL=0,cR=0,cL=0,cT=0,hT=0,lastv=0; long nh=0,nc=0; char wR[64]="",wL[64]="",wT[64]="";
    for(long bits=0;bits<(1L<<L);bits++)for(int h=0;h<L;h++)for(int q0=0;q0<4;q0++){
      memset(tape,0,n); int off=cap+32; int lo=n,hi=-1;
      for(int i=0;i<L;i++){tape[off+i]=(bits>>i)&1; if(tape[off+i]){if(off+i<lo)lo=off+i; if(off+i>hi)hi=off+i;}}
      int pos=off+h,q=q0,vR=0,vL=0,lv=0,t,halted=0;
      for(t=0;t<cap;t++){int x=tape[pos];
        if(x==0&&q==1){ if(pos>hi){vR++;lv=t;} if(pos<lo){vL++;lv=t;} }
        if(H[q][x]){halted=1;break;}
        int w=W[q][x]; tape[pos]=w;
        if(w){if(pos>hi)hi=pos; if(pos<lo)lo=pos;}
        else if(pos==hi||pos==lo){lo=n;hi=-1;for(int i=0;i<n;i++)if(tape[i]){if(i<lo)lo=i;hi=i;}}
        pos+=D[q][x]; q=N[q][x]; if(pos<1||pos>=n-1){break;}
      }
      char buf[64]; int k=0; buf[k++]='A'+q0; buf[k++]=':'; for(int i=0;i<L;i++){if(i==h)buf[k++]='[';buf[k++]='0'+((bits>>i)&1);if(i==h)buf[k++]=']';} buf[k]=0;
      if(halted){nh++; if(vR>hR){hR=vR;strcpy(wR,buf);} if(vL>hL){hL=vL;strcpy(wL,buf);} if(vR+vL>hT){hT=vR+vL;}}
      else {nc++; if(vR>cR)cR=vR; if(vL>cL)cL=vL; if(vR+vL>cT){cT=vR+vL;strcpy(wT,buf);} if(lv>lastv)lastv=lv;}
    }
    printf("L=%d halt %ld: R %d (%s) L %d (%s) total %d | capped %ld: R %d L %d total %d (%s) last visit %d\n",L,nh,hR,wR,hL,wL,hT,nc,cR,cL,cT,wT,lastv); fflush(stdout);
  }
}
