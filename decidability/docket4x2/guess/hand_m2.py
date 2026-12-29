from hand import *
c = Cert(open(sys.argv[1]).read())
FL = std_feats(c.kl, c.n, c.dl, {'part', 'part2'}); FR = std_feats(c.kr, c.n, c.dr, {'part', 'part2'})
def w(cl):
    a, q, s, b = c.decode(cl)
    if q == 1 and a == int(sys.argv[2]):
        return {('twoU1', '1'): 1, ('1', 'upto0'): 1}
    return {('upto1', '1'): 1, ('1', 'upto0'): 1}
lev = hand_level(c, FL, FR, w)
report(c, lev, c.transitions())
