# One state, and one symbol

Two class theorems, each for infinitely many classes at once, in the sense of
`DecidedBy` (one computable decider for every machine of the class, every start
state and every finite-support tape):

| Class | Theorem | Decider | Module |
|---|---|---|---|
| `(m, 1)`, every `m` | `Utmost.OneSymbol.decidedBy` | `OneSymbol.decide` | `lean/Decidability/OneSymbol.lean` |
| `(1, n)`, every `n ≥ 1` | `Utmost.OneState.decidedBy` | `OneState.decide` | `lean/Decidability/OneState.lean` |

Both lie outside the rectangle of the frontier table, so no cell of it moves.
The one-state result is Hermann's (1968). His paper was not consulted: the
argument below was worked out for the formalization, and how close it is to
his is not known here.

`OneState.decide_restrict` is the form a larger class uses: a state `q` of any
machine `M` from which no transition leads to another state is decided by the
one-state decider on `OneState.restrict M q`.

## One symbol

The tape never changes, so each state either halts or names its successor. A
machine that has not halted within `m` steps has been in some state twice and
repeats itself from there. The decider follows the states for `m` steps.

## One state

Write `w s` for the symbol the machine writes on reading `s`, and call `s` a
left, right or halting symbol after what the machine does on it.

**1. Cells are independent.** What happens at a cell depends on its symbol
alone. A cell that starts on `s` holds `s`, `w s`, `w (w s)`, … on its
successive visits, and sends the head left, right, or halts accordingly. Call
this sequence the cell's *walk*. It runs over at most `n` symbols, so it is
eventually periodic.

**2. A half-tape answers by counting.** Take all cells from some cell
rightwards. When the head enters them from the left, one of three things
happens: they hand the head back, they halt, or they keep the head for ever
without halting. Nothing outside them matters while the head is inside, and
what they do on the next entry depends only on what they have become. So all
there is to know about a half-tape is its *response*:

- `inf`: it hands the head back every time; or
- `fin k halt` / `fin k keep`: it hands the head back `k` times, and on entry
  `k + 1` it halts, or keeps the head.

**3. A cell on top of a half-tape.** Let a cell on `s` sit on a half-tape with
response `ρ`. A left move of the cell's walk hands the head back to the left.
A right move enters the half-tape below, and the walk goes on when that hands
the head back. So the response of the two together is read off the walk:

| Below | The walk ends | Response of the cell and the half-tape |
|---|---|---|
| `fin b o` | on a halting symbol, after `l` left moves and at most `b` right moves | `fin l halt` |
| `fin b o` | on right move `b + 1`, after `l` left moves | `fin l o` |
| `fin b o` | never (so it makes at most `b` right moves, then only left moves) | `inf` |
| `inf` | on a halting symbol, after `l` left moves | `fin l halt` |
| `inf` | never, with infinitely many left moves | `inf` |
| `inf` | never, with `l` left moves in all | `fin l keep` |

In the last row the cell ends up sending the head right for ever into a
half-tape that always sends it back.

**4. The blank half-tape** is a blank cell on top of a blank half-tape, so its
response solves `ρ = cell(blank, ρ)`, and the table alone does not say which
solution is right. Argue directly. Follow the walk of the blank symbol and
count its left moves `l` and right moves `r` so far. The half-tape below the
first cell is itself a blank half-tape, entered `r` times so far. A further
right move asks it for return `r + 1`.

- If `r < l`, the blank half-tape has already been seen to make `l` returns
  (the top cell has just made them), so the one below makes return `r + 1`.
  This is an induction on the number of returns.
- If `r = l`, the cell asks the half-tape below for return `l + 1` while it is
  itself in the middle of return `l + 1`. The one below is in the same position
  and asks the one below it. The head moves ever deeper and nothing halts.

So the walk of the blank symbol is run with the counter `l - r`: a left move
raises it, a right move lowers it and is refused at zero. The response is
`fin l halt` if the walk reaches a halting symbol after `l` left moves,
`fin l keep` if a right move is refused after `l` left moves, and `inf` if
neither happens. In the last case `r ≤ l` throughout, so left moves never stop.

The simplest cases: if the blank symbol halts the response is `fin 0 halt`, and
if it moves right the response is `fin 0 keep`, the head running off to the
right.

**5. The whole tape** is two half-tapes entered in turn: the head cell with
everything to its right, entered first, and the cells to the left of the head,
which are a right half-tape of the mirrored machine. If both respond `inf` the
machine never halts. Otherwise the one whose returns run out first decides: with
responses `fin k o` on the right and `fin k' o'` on the left, the right side is
entered for the `(k + 1)`-st time after `k` returns of the left, so the outcome
is `o` if `k ≤ k'` and `o'` otherwise.

**6. Cutting the walks off.** Each walk above is a walk over at most `n`
symbols with one counter that every move changes by a fixed amount (`+1`, `0`,
or `-1` with refusal at zero), and dies on a halting symbol or a refusal. Among
the first `n + 1` positions some symbol occurs twice. If the counter is no lower
the second time, the stretch between repeats for ever, since a higher counter
only helps. If it is lower by `d ≥ 1`, every repetition lowers it by `d` again,
and from a counter that started at `a` and is at most `a + n` at the first
occurrence the walk is dead within `n + (a + n + 1)·n` steps. So a walk alive
after that many steps never dies.

One more question is left in the last two rows of the table: does a walk that
never dies make infinitely many left moves? Visits `n` to `2n` of a cell lie on
the cycle its symbols end up in and cover it at least once, so there are
infinitely many left moves exactly when one of those visits is a left move, and
otherwise all left moves come among the first `n` visits.

## How the Lean proof is laid out

`lean/Decidability/OneState.lean`, in this order:

- The decider: `cellResp` (the table), `blankResp`, `resp` (a half-tape, cell by
  cell from the far end), `first`, `decide`. It depends on no axioms.
- Counter walks: `crun_forever` is the cut-off of step 6, by
  `Utmost.exists_repeat` (`lean/Utmost/Pigeonhole.lean`).
- `Sem M r ρ`: the half-tape `r` answers as `ρ` says, stated about runs of the
  machine with an arbitrary left context. `Forever` is given by a set of
  half-tapes closed under handing the head back, and "keeps the head" by
  `not_halts_of_progress`: a set of running configurations each of which leads
  back into the set in at least one step contains nothing that halts.
- `cellResp_sem`: step 3. `blankResp_sem`: step 4, where `BSt M k t` describes
  the blank half-tape after `k` returns and `bst_ret` is the induction.
- `first_sem`: step 5. `decidedBy`: the theorem.

`#print axioms`: `OneState.decidedBy` uses `propext`, `Classical.choice`,
`Quot.sound`; `OneSymbol.decidedBy` uses `propext`, `Quot.sound`; neither
decider uses any axiom.

## Three machines

Traces from `utmost run`, responses from `#eval`. They illustrate the three
kinds of response and are not part of the proof.

- `1LA0RA2RA`, blank writes `1` and moves left, `1` writes `0` and moves right,
  `2` always moves right. The blank half-tape responds `inf`. Started on a `2`,
  the head enters it again and again and goes one cell deeper each time: after
  `10^2`, `10^4`, `10^6` steps the head has reached cell `10`, `100`, `1000`.
  It never halts and never stops coming back.
- `1LA2RA2RA3RA`, a blank cell moves left once and right ever after. The blank
  half-tape responds `fin 1 keep`. Started on a `3`, the head comes back once
  and then drifts right, three visits to a cell: at cell `34` after `100`
  steps and `3334` after `10^4`.
- `---2LA3LA1RA4RA`, blank halts and a cell cycles through left, left, right.
  A block of `k` ones responds `fin (2^(k+1) - 2) halt`: each cell doubles the
  count below it. Started on a `4` followed by `k` ones the machine halts after
  `7`, `20`, `49`, `110`, `235`, `488` steps for `k = 1 … 6` and `8156` for
  `k = 10`. So halting times, and with them the decider's work, can be
  exponential in the length of the tape.
