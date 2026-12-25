"""The shuttle ("zipper") design: 17 instructions in 4 states and 5 symbols do index, copy and
program restoration; the demo shows where it stops being a macro-step."""
from tm import TM, Run
# u/l: unit class, left-conducting / right-conducting.  M/m: marker class, same two types.  t: blank.
T = TM.parse("PUSW", "ulMmt", """
P: u>lLP M>mLP l>uRU m>MRS t>-
U: l>uRU m>MRU t>lLP u>lLP M>-
S: l>uRS m>MRS t>mLP u>lLP M>MRW
W: u>uRW M>MRW t>tLP l>-   m>-
""", 't')
print(T.count(), 'instructions')
prog = 'tmllm'          # read leftwards from its right end: m | l l m | t
queue = 'uMuM'          # address 1, address 1
r = Run(T, list(prog+queue), len(prog), 'S')
res = r.run(100000)
print(res, 'after', r.steps, 'steps in state', r.state, 'reading', r.get(r.head))
print(r.show())
print('uses', {k:v for k,v in sorted(r.uses.items())})
