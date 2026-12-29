import sys, itertools, collections
from h1lib import tapeQ, until_lv, Qof, prefix_len, blocks
def z00(Q): return sum(1 for i in range(len(Q)-1) if Q[i:i+2]=='00')
def odd1(Q): return sum(1 for z,o in blocks(Q.rstrip('0')) if o%2)
