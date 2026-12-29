#!/usr/bin/env python3
"""Survey of `runsides.py`'s run-parse ranks over the open holes (`4x2-easy.md` §6).

    runsides_survey.py OUT TIMELIMIT BUDGET_CPU_S THREADS CONFIG...

CONFIG is `name:LSPEC:RSPEC` (`runsides.py`'s `--L`, `--R`). Every hole of
`../data/4x2-holes-left.tsv` is tried with every config, over evtc's closed set (cached in
`$RUNSIDES_CLOSED`, default a temporary directory), each `utmost rank --sweep` at nice 12 with
TIMELIMIT seconds. One row per try is appended to OUT as it finishes, and tries already in OUT
are skipped, so a run can be stopped and resumed. No new try starts once the children have used
BUDGET_CPU_S seconds of CPU.
"""
import os, sys, subprocess, time, resource, tempfile
from concurrent.futures import ThreadPoolExecutor
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.join(HERE,'..','..')
sys.path.insert(0, HERE)
from runsides import auto
U=os.path.join(REPO,'target','release','utmost')
HOLES=os.environ.get('RUNSIDES_HOLES',os.path.join(REPO,'decidability','data','4x2-holes-left.tsv'))
CL=os.environ.get('RUNSIDES_CLOSED') or tempfile.mkdtemp()
os.makedirs(CL,exist_ok=True)
out=sys.argv[1]; tl=sys.argv[2]; budget=float(sys.argv[3]); threads=int(sys.argv[4]); cfgs=[c.split(':') for c in sys.argv[5:]]
skip=set()
holes=[l.rstrip('\n').split('\t') for l in open(HOLES) if l.strip() and not l.startswith('#')]
holes=[(h[0],h[1] if len(h)>1 else '') for h in holes if h[0] not in skip]
done=set()
if os.path.exists(out):
    for l in open(out):
        if l.startswith('machine'): continue
        f=l.split('\t'); done.add((f[0],f[2]))
else:
    open(out,'w').write('machine\tgroup\tconfig\tL\tR\tresult\tlevels\tseconds\tnote\n')
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN); return r.ru_utime+r.ru_stime
def closed(m):
    p=os.path.join(CL,m+'.txt')
    if not os.path.exists(p):
        r=subprocess.run(['nice','-n','12',sys.executable,os.path.join(HERE,'evtc.py'),m],capture_output=True,text=True)
        if r.returncode!=0 or not r.stdout.strip(): return None
        open(p,'w').write(r.stdout)
    return p
def one(m,g,name,L,R):
    c=closed(m)
    if c is None: return (m,g,name,L,R,'no-evtc','','','')
    kl,dl=auto(L); kr,dr=auto(R)
    fd,sides=tempfile.mkstemp(suffix='.txt'); os.write(fd,('%d\t%d\t%s\t%s\n'%(kl,kr,','.join(map(str,dl)),','.join(map(str,dr)))).encode()); os.close(fd)
    t=time.time()
    try:
        r=subprocess.run(['nice','-n','12',U,'rank',m,'--sweep','--threads','1','--time-limit',tl,'--closed','@'+c],
                         env=dict(os.environ,UTMOST_RANK_SIDES=sides),capture_output=True,text=True,timeout=float(tl)+20)
        dt=time.time()-t
        last=(r.stdout.strip().split('\n') or [''])[-1]
        err=[l for l in r.stderr.strip().split('\n') if l.startswith('error') or 'left with no strict' in l or 'NO RANK' in l]
        if r.returncode==0:
            lev=last.split(' levels')[0].split()[-1] if ' levels' in last else ''
            return (m,g,name,L,R,'RANK',lev,'%.1f'%dt,last[:120])
        return (m,g,name,L,R,'none','','%.1f'%dt,(last or ' '.join(err))[:120])
    except subprocess.TimeoutExpired:
        return (m,g,name,L,R,'timeout','','%.1f'%(time.time()-t),'')
    finally:
        os.unlink(sides)
start=cpu()
jobs=[(m,g,n,L,R) for (n,L,R) in cfgs for (m,g) in holes if (m,n) not in done]
print(len(jobs),'tries',flush=True)
with ThreadPoolExecutor(threads) as ex:
    futs=[]
    it=iter(jobs)
    pending=set()
    import concurrent.futures as cf
    def submit():
        try: j=next(it)
        except StopIteration: return False
        pending.add(ex.submit(one,*j)); return True
    for _ in range(threads): submit()
    while pending:
        d,_=cf.wait(pending,return_when=cf.FIRST_COMPLETED)
        for f in d:
            pending.discard(f); row=f.result()
            open(out,'a').write('\t'.join(row)+'\n')
            if row[5]=='RANK': print('HIT',row,flush=True)
            used=cpu()-start
            if used<budget: submit()
    print('cpu used %.0f s'%(cpu()-start),flush=True)
