from hand import *
c = Cert(open(sys.argv[1]).read())
FL = std_feats(c.kl, c.n, c.dl, {'part', 'part2'}); FR = std_feats(c.kr, c.n, c.dr, {'part', 'part2'})
def w(cl):
    a, q, s, b = c.decode(cl)
    R = {('1', 'twoU0'): 1, ('1', 'twoM0'): 1}
    if q == 1 and a == 1 and s == 0 and b == 0:
        L = {('twoU1', '1'): 1}
    else:
        L = {('twoU1', '1'): 1, ('twoM1', '1'): 1}
    L.update(R); return L
lev = hand_level(c, FL, FR, w)
report(c, lev, c.transitions())
