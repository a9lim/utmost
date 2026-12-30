// #5 two-stack model in C: shapes of final stacks for passes k>=1, live vs dying. few6.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 4096
typedef struct { char s[64]; long c[2]; } Shape;
Shape sh[20000]; int nsh=0;
static char st[N]; int sp; // stack tokens 'S','M'
static unsigned char w[N]; int wl; // right word, w[0] = head cell; stored reversed? use deque: array with start index
static unsigned char buf[3*N]; int ws, we; // w = buf[ws..we)
static char fin[N]; int finl; int havefin;
void rl(char*out,char*s,int n){ int i=0,o=0; while(i<n){int j=i; while(j<n&&s[j]==s[i]) j++; if(j-i>1) o+=sprintf(out+o,"%c%d ",s[i],j-i); else o+=sprintf(out+o,"%c ",s[i]); i=j; if(o>50) break;} out[o]=0; }
int addshape(char*s){ for(int i=0;i<nsh;i++) if(!strcmp(sh[i].s,s)) return i; if(nsh<20000){strcpy(sh[nsh].s,s); sh[nsh].c[0]=sh[nsh].c[1]=0; return nsh++;} return -1;}
static inline int W(int i){ return (ws+i<we)? buf[ws+i] : 0; }
int main(int argc,char**argv){
  int n=atoi(argv[1]);
  for(long word=0; word<(1L<<(n-1)); word++){
    sp=0; ws=N; we=N; buf[we++]=0; for(int i=0;i<n-1;i++) buf[we++]=(word>>i)&1; buf[we++]=1;
    int state=0; int s=0; // state 0=R,1=L ; s 0=A 1=B
    int prevshape=-1; int visits=0; long steps=0;
    while(steps<1000000){
      steps++;
      if(state==0){
        int x1=W(1),x2=W(2),x3=W(3);
        // closed checks
        int anyone=0; for(int i=ws;i<we;i++) if(buf[i]){anyone=1;break;}
        if(!anyone) break;
        if(x1==0&&x2==0&&x3==0){ st[sp++]='S'; ws+=3; if(ws>=we){ws=N;we=N;buf[we++]=0;} continue; }
        if(x1==0&&x2==0&&x3==1){ st[sp++]='M'; ws+=1; buf[ws]=0;buf[ws+1]=0;buf[ws+2]=0; continue; }
        if(x1==0&&x2==1) break; // halt
        // glider to infinity: w = 0 1 then blank, top S
        if(x1==1&&x2==0){ int rest=0; for(int i=ws+3;i<we;i++) if(buf[i]){rest=1;break;} if(!rest&&sp>0&&st[sp-1]=='S') break; }
        // record candidate final stack
        memcpy(fin,st,sp); finl=sp; havefin=1;
        if(x1==1&&x2==0){ state=1; s=0; buf[ws]=0;buf[ws+1]=0;buf[ws+2]=1; ws--; ws++; }
        else { state=1; s=1; buf[ws]=0;buf[ws+1]=0;buf[ws+2]=0; }
        continue;
      } else {
        if(sp==0){
          if(s==1){ // visit
            if(prevshape>=0) sh[prevshape].c[1]++;
            prevshape=-1;
            if(visits>=1 && havefin){ char tmp[128]; rl(tmp,fin,finl); prevshape=addshape(tmp); }
            visits++;
            havefin=0;
            ws--; buf[ws]=0; // new head cell
            state=0; continue;
          }
          break; // closed A
        }
        char tok=st[sp-1];
        if(s==0&&tok=='S'){ st[sp-1]='M'; ws-=2; buf[ws]=0; buf[ws+1]=0; state=0; havefin=0; continue; }
        sp--;
        if(tok=='S'){ ws-=3; buf[ws]=0;buf[ws+1]=1;buf[ws+2]=0; }
        else { ws--; buf[ws]=0; s^=1; }
        if(ws<10){ break; }
      }
    }
    if(prevshape>=0) sh[prevshape].c[0]++;
  }
  // print shapes sorted by live count
  for(int r=0;r<60;r++){ int bi=-1; long bc=-1; for(int i=0;i<nsh;i++){ long c=sh[i].c[1]*1000000+sh[i].c[0]; if(c>bc){bc=c;bi=i;} } if(bi<0||bc<=0)break; printf("%-50s live %ld dying %ld\n",sh[bi].s,sh[bi].c[1],sh[bi].c[0]); sh[bi].c[0]=sh[bi].c[1]=-1; }
}
