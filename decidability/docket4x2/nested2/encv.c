/* Exact visit counts for the A member's encoded rule (enc.py), compressed: item = value (!= 1)
   or a neutral block of k slots of 1 (stored as -k). Reads words (space-separated values, one per
   line) on stdin, prints the count of D visits to closure, or H<count> / CAP.
   usage: encv [cap] < words */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXI 4096
static long it[MAXI]; static int ni;
static long sz(long v){ return v < 0 ? -v : 1; }
static void ins(int i, long v){ memmove(it+i+1, it+i, (ni-i)*sizeof(long)); it[i]=v; ni++; }
static void del(int i){ memmove(it+i, it+i+1, (ni-i-1)*sizeof(long)); ni--; }
static void app1(void){ if (ni && it[ni-1] < 0) it[ni-1]--; else it[ni++] = -1; }
static void norm(void){ for (int i=0;i+1<ni;){ if (it[i]<0 && it[i+1]<0){ it[i]+=it[i+1]; del(i+1);} else i++; } }
/* returns 0 step, 1 halt, 2 closed */
static int step(void){
  long N=0; for (int i=0;i<ni;i++) N+=sz(it[i]);
  long pos=N; int pi=-1;
  for (int i=ni-1;i>=0;i--){ pos-=sz(it[i]); if (it[i]<0) continue;
    if (pos%2==0){ if (it[i]>=2){ pi=i; break; } } else { if (it[i]==0) return 1; } }
  if (pi<0) return 2;
  long x=it[pi]-2;
  if (x>0){ it[pi]= (x==1)? -1 : x; ins(pi+1,2); app1(); norm(); return 0; }
  if (pos==0){ del(pi); app1(); norm(); return 0; }
  if (it[pi-1]<0){ it[pi-1]++; it[pi]=4; if (it[pi-1]==0) del(pi-1); }
  else { it[pi-1]+=3; del(pi); }
  app1(); norm(); return 0;
}
int main(int argc,char**argv){
  long cap = argc>1 ? atol(argv[1]) : 1000000000L;
  char line[4096];
  while (fgets(line,sizeof line,stdin)){
    ni=0; char*p=line; char*e;
    for(;;){ long v=strtol(p,&e,10); if(e==p) break; p=e; if (v==1){ if(ni&&it[ni-1]<0) it[ni-1]--; else it[ni++]=-1; } else it[ni++]=v; }
    if(!ni) continue;
    long n=0; int r=0;
    while(n<cap){ r=step(); if(r) break; n++; if (ni>MAXI-8){ r=3; break; } }
    if (r==2) printf("%ld\n",n); else if (r==1) printf("H%ld\n",n); else printf("CAP\n");
    fflush(stdout);
  }
}
