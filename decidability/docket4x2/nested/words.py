import m1
def val(w): return sum(x<<i for i,x in enumerate(w))
def word(n):
    w=[]
    while n: w.append(n&1); n>>=1
    return w
def s(n): return ''.join(map(str,word(n))) if n is not None else 'H'
def E(w):
    m1.cnt[0]=0; r=m1.D(2*val(w)); return None if r is None else word(r)
def D(w):
    m1.cnt[0]=0; r=m1.D(val(w)); return None if r is None else word(r)
def A(w):
    m1.cnt[0]=0; r=m1.A(val(w)); return None if r is None else word(r)
def B(w):
    return word(m1.B(val(w)))
def phi(w): return [1-(w[0] if w else 0)]+list(w)
def top(w): return w[0] if w else 0
