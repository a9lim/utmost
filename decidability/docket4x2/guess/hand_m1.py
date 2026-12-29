from hand import *
c = Cert(open(sys.argv[1]).read())
FL = std_feats(c.kl, c.n, c.dl, {'part'}); FR = std_feats(c.kr, c.n, c.dr, {'part'})
lev = hand_level(c, FL, FR, lambda cl: {('upto1', '1'): 1, ('1', 'upto0'): 1})
report(c, lev, c.transitions())
