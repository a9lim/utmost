/* dcheck SPEC AUTFILE [marks]
 * AUTFILE: "kL kR\n" then kL lines "d0 d1" (left automaton, state 0 = blank half-tape, d[0][0]=0),
 * then kR lines "d0 d1". marks: string like "B:L,D:R" meaning state B at left frontier (a==0,s==0),
 * state D at right frontier (b==0, s==0). Default "B:L,D:R".
 * Builds the Descent class graph, finds bad SCCs, prints one cycle through a marked class
 * (as classes with shortest representative words), or g's max if finite.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int W_[8][2], Dm[8][2], Q_[8][2], H_[8][2], NQ;
static void parse(const char *s){ int q=0,k=0; for(const char*p=s;*p;){ if(*p=='_'){q++;k=0;p++;continue;}
  if(p[0]=='-') H_[q][k]=1; else {H_[q][k]=0;W_[q][k]=p[0]-'0';Dm[q][k]=p[1]=='L'?0:1;Q_[q][k]=p[2]-'A';} k++; p+=3;} NQ=q+1; }
int kL,kR,*dL,*dR;
static char **repL,**repR;
static char **reps(int k,int *d,int leftside){ /* BFS shortest words; left: words in tape order far..near */
  char **r=calloc(k,sizeof(char*)); int *qu=malloc(k*sizeof(int)); int h=0,t=0; r[0]=strdup(""); qu[t++]=0;
  while(h<t){int s=qu[h++]; for(int x=0;x<2;x++){int n=d[2*s+x]; if(!r[n]){ size_t L=strlen(r[s]); char*w=malloc(L+2);
    if(leftside){memcpy(w,r[s],L); w[L]='0'+x; w[L+1]=0;} else {w[0]='0'+x; memcpy(w+1,r[s],L+1);} r[n]=w; qu[t++]=n;}}}
  for(int i=0;i<k;i++) if(!r[i]) r[i]=strdup("?"); return r; }
int main(int argc,char**argv){
  parse(argv[1]); FILE*f=fopen(argv[2],"r"); if(fscanf(f,"%d %d",&kL,&kR)!=2) return 2;
  dL=malloc(2*kL*sizeof(int)); dR=malloc(2*kR*sizeof(int));
  for(int i=0;i<2*kL;i++) if(fscanf(f,"%d",&dL[i])!=1) return 2;
  for(int i=0;i<2*kR;i++) if(fscanf(f,"%d",&dR[i])!=1) return 2;
  fclose(f);
  const char *marks = argc>3? argv[3] : "B:L,D:R";
  int mkL[8]={0},mkR[8]={0};
  for(const char*p=marks;*p;){ int q=p[0]-'A'; char side=p[2]; if(side=='L') mkL[q]=1; else mkR[q]=1; p+=3; if(*p==',')p++; }
  repL=reps(kL,dL,1); repR=reps(kR,dR,0);
  long NC=(long)kL*NQ*2*kR;
#define CID(a,q,s,b) ((((long)(a)*NQ+(q))*2+(s))*kR+(b))
  long *deg=calloc(NC+1,sizeof(long)); long ne=0;
  for(int q=0;q<NQ;q++)for(int s=0;s<2;s++){ if(H_[q][s])continue;
    if(Dm[q][s]){for(int a=0;a<kL;a++)for(int bp=0;bp<kR;bp++)for(int x=0;x<2;x++){deg[CID(a,q,s,dR[2*bp+x])]++;ne++;}}
    else{for(int ap=0;ap<kL;ap++)for(int x=0;x<2;x++)for(int b=0;b<kR;b++){deg[CID(dL[2*ap+x],q,s,b)]++;ne++;}}}
  long *off=calloc(NC+1,sizeof(long)); for(long c=0;c<NC;c++) off[c+1]=off[c]+deg[c];
  int *tgt=malloc(ne*sizeof(int)); long *fill=calloc(NC,sizeof(long));
  for(int q=0;q<NQ;q++)for(int s=0;s<2;s++){ if(H_[q][s])continue; int w=W_[q][s],q2=Q_[q][s];
    if(Dm[q][s]){for(int a=0;a<kL;a++)for(int bp=0;bp<kR;bp++)for(int x=0;x<2;x++){long src=CID(a,q,s,dR[2*bp+x]); tgt[off[src]+fill[src]++]=(int)CID(dL[2*a+w],q2,x,bp);}}
    else{for(int ap=0;ap<kL;ap++)for(int x=0;x<2;x++)for(int b=0;b<kR;b++){long src=CID(dL[2*ap+x],q,s,b); tgt[off[src]+fill[src]++]=(int)CID(ap,q2,x,dR[2*b+w]);}}}
  char *mk=calloc(NC,1);
  for(int a=0;a<kL;a++)for(int q=0;q<NQ;q++)for(int s=0;s<2;s++)for(int b=0;b<kR;b++)
    mk[CID(a,q,s,b)]=(s==0)&&((a==0&&mkL[q])||(b==0&&mkR[q]));
  int *idx=malloc(NC*sizeof(int)),*low=malloc(NC*sizeof(int)),*comp=malloc(NC*sizeof(int)); char*on=calloc(NC,1);
  for(long c=0;c<NC;c++) idx[c]=-1; int *stk=malloc(NC*sizeof(int)); long sp=0; int*cs=malloc(NC*sizeof(int)); long*ce=malloc(NC*sizeof(long)); long csp=0; int counter=0,ncomp=0;
  for(long r=0;r<NC;r++){ if(idx[r]>=0)continue; cs[csp]=(int)r;ce[csp]=off[r];csp++; idx[r]=low[r]=counter++; stk[sp++]=(int)r; on[r]=1;
    while(csp){int v=cs[csp-1]; if(ce[csp-1]<off[v+1]){int w=tgt[ce[csp-1]++]; if(idx[w]<0){idx[w]=low[w]=counter++;stk[sp++]=w;on[w]=1;cs[csp]=w;ce[csp]=off[w];csp++;} else if(on[w]&&idx[w]<low[v]) low[v]=idx[w];}
      else{csp--; if(csp){int u=cs[csp-1]; if(low[v]<low[u]) low[u]=low[v];} if(low[v]==idx[v]){int w; do{w=stk[--sp];on[w]=0;comp[w]=ncomp;}while(w!=v); ncomp++;}}}}
  long *csize=calloc(ncomp,sizeof(long)); char*cmark=calloc(ncomp,1),*cloop=calloc(ncomp,1);
  for(long c=0;c<NC;c++){csize[comp[c]]++; if(mk[c]) cmark[comp[c]]=1; for(long e=off[c];e<off[c+1];e++) if(tgt[e]==c) cloop[comp[c]]=1;}
  long bad=0,badcls=0; int firstbad=-1;
  for(int k=0;k<ncomp;k++) if(cmark[k]&&(csize[k]>1||cloop[k])){bad++;badcls+=csize[k]; if(firstbad<0||csize[k]<csize[firstbad]) firstbad=k;}
  printf("%d x %d side states, %ld classes, %ld edges, %ld bad components (%ld classes)\n",kL,kR,NC,ne,bad,badcls);
  if(bad){
    /* find a marked class in firstbad, BFS within the component back to itself */
    long m0=-1; for(long c=0;c<NC;c++) if(comp[c]==firstbad&&mk[c]){m0=c;break;}
    long *par=malloc(NC*sizeof(long)); for(long c=0;c<NC;c++) par[c]=-2;
    long *qu=malloc(NC*sizeof(long)); long h=0,t=0; qu[t++]=m0; par[m0]=-1; long hit=-1;
    while(h<t&&hit<0){long v=qu[h++]; for(long e=off[v];e<off[v+1];e++){long w=tgt[e]; if(comp[w]!=firstbad) continue; if(w==m0){hit=v;break;} if(par[w]==-2){par[w]=v;qu[t++]=w;}}}
    /* reconstruct path m0 -> ... -> hit -> m0 */
    long path[100000]; int pl=0; for(long v=hit; v!=-1; v=par[v]) path[pl++]=v;
    printf("cycle of %d classes through a marked class (component of %ld):\n",pl,csize[firstbad]);
    for(int i=pl-1;i>=0;i--){long c=path[i]; int b=c%kR, s=(c/kR)%2, q=(c/kR/2)%NQ, a=c/kR/2/NQ;
      printf("  %c %s %c:%s[%d]%s\n", mk[c]?'*':' ', "", 'A'+q, repL[a], s, repR[b]); if(pl-i>60 && i>5){printf("  ...\n"); i=5;}}
    return 1;
  }
  printf("no bad cycle\n"); return 0;
}
