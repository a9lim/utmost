#!/usr/bin/env python3
"""eiter.py: iterate the run-level map E (emap.py) and print the states."""
import sys
from emap import E
def show(st): return ' '.join(f'{r}' + ('.'*(s-1) if s>1 else '') for r,s in st)
def run(st, cap=10**6, verbose=True):
    ext=0; n=0
    while n<cap:
        if verbose: print(n, ext, show(st))
        a=E(st)
        if a[0]!='next': return a[0], n, ext
        st=a[1]; ext+=a[2]; n+=1
    return 'cap', n, ext
if __name__=='__main__':
    st=[tuple(map(int,x.split(','))) for x in sys.argv[1:]]
    print(run(st))
