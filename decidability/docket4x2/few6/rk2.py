import subprocess,sys
U='/Users/a9lim/Work/utmost/target/release/utmost'; M='---0LB_1RC1LC_0RD0LD_1LA1RD'
def ok(keep):
    E='B:[0]011(%s).*' % '|'.join(keep)
    r=subprocess.run([U,'rank',M,'--sweep','--exempt',E,'--closed','@c1.txt'],capture_output=True,text=True,timeout=600)
    out=(r.stdout+r.stderr).strip().splitlines()
    full=r.stdout+r.stderr; last=[l for l in out if 'rank found' in l or 'error' in l]; last=last[-1] if last else ''
    return 'rank found and checked' in full, last[:70]
base=['01101010','01101101','1010101','10110101','10110110']
tries=[('1010101',['10101011']),('1010101',['10101010','10101011']),('01101010',['0110101011']),('01101010',['011010101']),('10110101',['1011010101']),('01101101',['011011010101','011011011010','011011011011']),('10110110',['101101101010','101101101101']),('10110101',[]),('10110110',[])]
for cl,rep in tries:
    keep=[x for x in base if x!=cl]+rep
    print(cl,'->',rep,ok(keep)); sys.stdout.flush()
