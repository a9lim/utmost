import random
CH=[0,1,1,2,2,3,3,4,5,6,7,8,9,10,11,13]
def rgaps(n, first_min=1):
    gs=[random.choice(CH) for _ in range(n)]
    while gs[0]<first_min: gs[0]=random.choice(CH)
    return gs
def tape_of(gs):
    s='1'
    for g in gs: s='1'+'0'*g+s
    return [int(c) for c in s]
