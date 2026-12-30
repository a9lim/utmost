#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// delta system: d[0..], j. returns phases list
#define MAXL 4096
static int buf[2][MAXL];
int run(int *d0,int n,int j,int *ph,int *nph){
  int *d=buf[0],*e=buf[1]; int len=n; memcpy(d,d0,n*sizeof(int));
  for(int i=n;i<MAXL;i++) d[i]=0;
  int z=0; *nph=0;
  for(long it=0;it<100000;it++){
    int c=0; while(c<len && d[c]==0) c++;
    if(c>=len) return -2; // all zero
    // window c+3
    int need=c+3; while(len<need){d[len++]=0;}
    int a=d[c+1],ee=d[c+2];
    if(c%2==0){
      int k=0; for(int i=0;i<c;i++) e[k++]=1; e[k++]=a; e[k++]=1-ee;
      for(int i=c+3;i<len;i++) e[k++]=d[i];
      len=k; int*t=d;d=e;e=t; j++; z++;
    } else {
      if(j%2==1){ ph[(*nph)++]=-z-1000; return 0;}
      if(len+j>MAXL-10) return -3;
      int k=0; for(int i=0;i<j-2;i++) e[k++]=1; e[k++]=0;e[k++]=0; for(int i=0;i<c+1;i++) e[k++]=1; e[k++]=a; e[k++]=1-ee;
      for(int i=c+3;i<len;i++) e[k++]=d[i];
      len=k; int*t=d;d=e;e=t; ph[(*nph)++]=z; z=0; j=1;
    }
    while(len>0 && d[len-1]==0) len--;
  }
  return -1;
}
int main(int argc,char**argv){
  int N=atoi(argv[1]); int J0=argc>2?atoi(argv[2]):1;
  int d[64], ph[1000], nph;
  long viol=0, tot=0; int maxph=0;
  for(int n=1;n<=N;n++) for(long m=0;m<(1L<<(n-1));m++){
    int w=1; for(int i=0;i<n-1;i++){d[i]=(m>>i)&1; w+=d[i];} d[n-1]=1;
    if(w%2==0) continue;
    for(int j=J0;j<=(argc>3?atoi(argv[3]):J0);j++){
    int r=run(d,n,j,ph,&nph); tot++;
    if(r!=0){printf("nonhalt r=%d n=%d m=%ld\n",r,n,m); continue;}
    if(nph>maxph) maxph=nph;
    // hypothesis: after first phase>=7 (not last), the sequence alternates 5, L with L increasing
    int first=-1; for(int i=0;i<nph-1;i++) if(ph[i]>=7){first=i;break;}
    int bad=0;
    if(first>=0){ int last=ph[first];
      for(int i=first+1;i<nph-1;i++){
        if(((i-first)%2)==1){ if(ph[i]!=5) bad=1;}
        else { if(ph[i]<=last) bad=2; last=ph[i]; }
      }
    }
    if(bad){ viol++; if(viol<20){printf("viol%d j=%d d=",bad,j); for(int i=0;i<n;i++)printf("%d",d[i]); printf(" :"); for(int i=0;i<nph;i++)printf(" %d",ph[i]); printf("\n");}}
    }
  }
  printf("tot %ld viol %ld maxph %d\n",tot,viol,maxph);
}
