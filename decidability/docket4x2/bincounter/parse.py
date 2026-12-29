#!/usr/bin/env python3
"""parse.py: parse a frontier tape (string of 0/1, head just right of it) into W, g0, digits, gaps, tail.

Tail is '11110' (memory (1,0)) or '1100' (memory (0,0)) or other.
Digits read from the right: gap 0^g (g >= 1), digit 11011 (0) or 111111 (1).
"""
import re
def parse(s):
    s=s.lstrip('0')
    for tail in ('11110','1100'):
        if s.endswith(tail):
            body=s[:-len(tail)]; break
    else:
        return None
    digs=[]; gaps=[]
    while True:
        m=re.search(r'(11011|111111)(0+)$', body)
        if not m: break
        # make sure digit is delimited on the left by 0 or start
        start=m.start(1)
        if start>0 and body[start-1]=='1': break
        digs.append(0 if m.group(1)=='11011' else 1); gaps.append(len(m.group(2)))
        body=body[:start]
    # remaining body: W followed by g0 zeros
    m=re.search(r'(0*)$', body); g0=len(m.group(1)); W=body[:len(body)-g0]
    return W, g0, digs[::-1], gaps[::-1], tail
if __name__=='__main__':
    import sys; print(parse(sys.argv[1]))
