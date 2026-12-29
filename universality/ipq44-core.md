# IPQ44's open core: universal, decidable, or Collatz-hard?

Started 2026-12-28. Lane: settle (or narrow) whether the integrating parity
queue that every register-driven `(4, 4)` table runs
([`4x4-design.md`](4x4-design.md) section 2) is universal or has a decidable
halting problem. Background and the decided part: [`4x4-3x5.md`](4x4-3x5.md)
sections 0 to 6. Scripts: [`scripts/ipq44/`](scripts/ipq44/) (and the older
[`scripts/lab44/`](scripts/lab44/)).

Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

    IPQ44 = 1LB1LA2LB3LA_2RC2LB1LA3LD_0LA1RC2RC3RC_---3RC3RC3LD
    push    q <- T q ++ tok pi,  pi = parity q,  tok 0 = [0, 1], tok 1 = [1]
    delete  q <- q.tail, halt on []
    program: any cyclic word over {P, D} of length 2^K

## Log

### 1. The read as a function of the history [ran]

From the particle form (`4x4-3x5.md` 1c, 3), with `h_0, h_1, ...` the reads
so far, newest first, and `n` the length when the push reads:

    pi = #{k >= 0 : m_k >= 0 and (k + h_k) & m_k = 0}  mod 2,
    m_k = n - 1 - 3k + (h_0 + ... + h_(k-1))

(particle `k` is the one made `k` pushes ago; `m_k` its depth, `k + h_k`
its clock; `m_k` falls by 2 or 3 per step, so the live ones are a prefix).
Checked against the list form from the empty queue, 400 random programs of
length 2 to 32, 12 periods (`scripts/ipq44/sim.py`). The program only
enters through `n`.

### 2. A queue is a word of future reads [ran]

Two exact facts (`scripts/ipq44/turnover.py`, and an exhaustive check over
every queue of length up to 11 on 200 random programs and phases):

- **Seeds.** At phase `phi`, the initial cell at front index `i` is a
  particle `(i, 0)`, lit at command `k` (`t` pushes before it) iff
  `(i - k) & t = 0` and alive iff `i >= k`. So the read of the push at
  command `k` contains `q_k` with coefficient 1 and otherwise only cells
  behind it: the map from queues to the word `w` of reads of the pushes
  among the next `n` commands is triangular with unit diagonal. **Every
  word `w` is the window of exactly `2^(deletes in the window)` queues, and
  the whole future depends only on `(phi, n, w)`.** The other cells (the
  ones at delete positions) are invisible: they never change a read.
- **Turnover.** From any command `s` with length `n_s`, the length at
  command `s + n_s` is `3p - |w|`, `p` the number of pushes in the window
  and `|w|` its number of 1-reads (each push adds `2 - pi`, each delete
  takes one, and `n_s = p + d`). No halt can happen inside a window (the
  length falls at most one per command), so the chain of turnovers
  `s_(i+1) = s_i + n_(s_i)` from the start passes through every halt, and a
  halt is a window with no push followed by a delete.

So IPQ44's system is a self-describing tag system: the state is a queue of
future reads, a push consumes the front read and the queue's far end grows
by `3 - pi` commands whose reads are fixed by the formula of section 1 (a
global Pascal sum over the window), and per turnover

    n_(i+1) = 3 p(phi_i, n_i) - |w_i|,   p(phi, n) = n P / 2^K + O(1).

That is a Collatz-shaped map: the length is multiplied each turnover by
about `(3 - mu_i) P / 2^K`, `mu_i` the window's read density, and random
reads (`mu = 1/2`) make `log n` a random walk with drift
`log(2.5 P / 2^K)`. The draining end (`2.5 P < 2^K`) contracts by a factor
per turnover and reaches short lengths in `O(log n)` turnovers, which is
the linear drain of `4x4-3x5.md` 2 seen per turnover. The first window is
free (any `w`), so a queue of length `n` can always grow by about
`n (2P - D) / 2^K` in its first turnover (greedy all-zero seeds,
`greedy.py`: `n/8` for `P = 6, D = 10`); what is in question is the later
windows, which are determined.

