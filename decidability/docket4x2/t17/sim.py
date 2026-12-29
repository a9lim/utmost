import sys, random
def parse(spec):
    rows = spec.split('_')
    T = {}
    for q,row in enumerate(rows):
        for s in range(2):
            a = row[3*s:3*s+3]
            if a in ('---','1Z?') or a[2]=='Z' or a[0]=='-':
                T[(q,s)] = None
            else:
                T[(q,s)] = (int(a[0]), 1 if a[1]=='R' else -1, ord(a[2])-65)
    return T
T18='1LA0LB_0LC---_0RD0RA_1RC0RC'
T17='1LA0LB_0LC---_0RA1RD_1LD0RC'
def run(T, tape, q, pos, maxsteps=10**6, trace=None):
    tape = dict(tape)
    for step in range(maxsteps):
        s = tape.get(pos,0)
        a = T[(q,s)]
        if trace is not None: trace.append((step,q,pos,dict(tape)))
        if a is None: return ('halt', step, tape, q, pos)
        w,d,nq = a
        tape[pos]=w; pos+=d; q=nq
    return ('run', maxsteps, tape, q, pos)
def show(tape, q, pos, lo, hi):
    s=''
    for i in range(lo,hi+1):
        c = str(tape.get(i,0))
        if i==pos: s += '['+c+']'
        else: s+= ' '+c+' ' if False else c
    return 'ABCD'[q]+': '+s
