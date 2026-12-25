"""Tiny TM lab: named symbols, named states, trace at chosen events. Not an enumerator."""
import sys

class TM:
    def __init__(self, states, symbols, rules, blank):
        # rules: dict (state, sym) -> (write, dir, next) ; missing = halt
        self.states, self.symbols, self.rules, self.blank = states, symbols, rules, blank

    @staticmethod
    def parse(states, symbols, text, blank):
        """text: lines 'A: g>bLA b>gLA ...' entries sym>write dir state"""
        rules = {}
        for line in text.strip().splitlines():
            line = line.split('#')[0].strip()
            if not line: continue
            st, rest = line.split(':')
            st = st.strip()
            for ent in rest.split():
                r, act = ent.split('>')
                if act == '-': continue
                w, d, n = act[0], act[1], act[2]
                assert st in states and n in states and r in symbols and w in symbols and d in 'LR', ent
                assert (st, r) not in rules, (st, r)
                rules[(st, r)] = (w, d, n)
        return TM(states, symbols, rules, blank)

    def count(self):
        return len(self.rules)

    def table(self):
        out = []
        for s in self.states:
            out.append(s + ': ' + ' '.join(f"{y}>{''.join(self.rules[(s,y)]) if (s,y) in self.rules else '-'}" for y in self.symbols))
        return '\n'.join(out)

class Run:
    def __init__(self, tm, tape, head, state):
        self.tm = tm
        self.tape = dict(enumerate(tape))
        self.head, self.state, self.steps = head, state, 0
        self.halted = False
        self.uses = {}

    def get(self, i):
        return self.tape.get(i, self.tm.blank)

    def step(self):
        key = (self.state, self.get(self.head))
        r = self.tm.rules.get(key)
        self.uses[key] = self.uses.get(key, 0) + 1
        if r is None:
            self.halted = True
            return False
        w, d, n = r
        self.tape[self.head] = w
        self.head += 1 if d == 'R' else -1
        self.state = n
        self.steps += 1
        return True

    def show(self, lo=None, hi=None):
        ks = [k for k, v in self.tape.items() if v != self.tm.blank] + [self.head]
        lo = min(ks) if lo is None else lo
        hi = max(ks) if hi is None else hi
        s = ''
        for i in range(lo, hi + 1):
            ch = self.get(i)
            s += f'[{ch}]' if i == self.head else ch
        return f'{self.state} {s}'

    def run(self, fuel, stop=None, trace=False):
        """run until halt, fuel, or stop(self, key) true after a step with key=(state,sym) just applied"""
        for _ in range(fuel):
            key = (self.state, self.get(self.head))
            if trace: print(self.steps, self.show())
            if not self.step():
                return 'halt'
            if stop and stop(self, key):
                return 'stop'
        return 'fuel'
