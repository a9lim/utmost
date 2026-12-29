import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23, strip
def free11(l):
    return all(not (l[i] == 1 and l[i+1] == 1) for i in range(len(l) - 1))
def inQ(L):  # at an A-visit on a slot: L 11-free
    return free11(L)
if __name__ == "__main__":
  random.seed(3)
  worst = {}
  for trial in range(100000):
      n = random.randint(1, 30)
      L = [random.randint(0, 1) for _ in range(n)]
      R = [0] + [random.randint(0, 1) for _ in range(random.randint(0, 30))]
      k = 0; L0, R0 = L, R
      while True:
          if inQ(L): fate = 'Q'; break
          m = cycle23(L, R)
          if m[0] != 'A': fate = m[0]; break
          L, R = m[1], m[2]; k += 1
          if k > 10000: fate = 'long'; break
      key = (n, fate)
      if k > worst.get(key, (-1,))[0]:
          worst[key] = (k, L0, R0)
  for key in sorted(worst):
      k, L0, R0 = worst[key]
      print(key, k, ''.join(map(str, reversed(L0))) + '[0]' + ''.join(map(str, R0)))
