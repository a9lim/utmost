import Utmost.Decidability
import Utmost.Symmetry
import Utmost.Simulation
import Utmost.Pigeonhole

/-!
# One state: every class `(1, n)` is decidable

The result is Hermann's (1968). The argument below was worked out for this
file and is not taken from his paper. `decidability/one-state.md` has it at
more length, with an example.

**Cells are independent.** With one state, what happens at a cell depends on
the symbol there and on nothing else. A cell that starts on `s` holds, on its
visits, the symbols `s`, `w s`, `w (w s)`, … where `w` is the symbol written,
and each of them sends the head left, sends it right, or halts. That sequence
is the cell's *walk*.

**Half-tapes answer by counting.** Take the cells from some cell rightwards.
Entered from the left, they hand the head back, or halt, or keep it for ever.
What happens on the next entry depends only on what they have become, so the
whole of their behaviour is one of: they hand the head back every time
(`Resp.inf`), or they hand it back `k` times and then halt or then keep it
(`Resp.fin k true`, `Resp.fin k false`).

**A cell on top of a half-tape.** A left move of the cell's walk hands the head
back; a right move enters the half-tape below, which uses up one of its
returns. So the response of the cell and the half-tape together is read off
the walk with a counter for the returns still available below (`cellResp`):
the number of left moves before the walk halts or asks for a return that is
not there, or `inf` if neither ever happens.

**The blank half-tape** is a blank cell on top of a blank half-tape, so its
response is a fixed point of the above. Solved directly (`blankResp`): the
half-tape below has made as many returns as the cell has made right moves, and
it can make one more exactly when that number is smaller than the number of
returns the cell has itself completed, which is its number of left moves. The
counter is the difference, raised by a left move and lowered by a right one.

**The whole tape** is two half-tapes entered in turn, the right one (with the
head cell on top) first, and the one whose returns run out first decides
(`first`). The left side is the right side of the mirrored machine.

**Why the walks can be cut off.** A walk moves over at most `n` symbols with a
counter that each move changes by a fixed amount. If it is alive after
`fuel n a` steps it has come back to a symbol with a counter no lower than
before, and then it repeats that stretch for ever (`crun_forever`). Whether a
walk that never dies makes infinitely many left moves is read off visits `n`
to `2n`, which lie on the cycle the cell ends up in (`unb_of_window`,
`cntL_of_window`).

`decidedBy` is the class theorem, for every `n` at once. The decider's work can
be exponential in the length of the tape, as the numbers of returns can be.
-/

namespace Utmost
namespace OneState

variable {n : Nat}

/-! ## The decider -/

/-- The state. -/
def q0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩

/-- What the machine does on reading `s`: the symbol written and the direction,
    or `none` for a halt. With one state there is nothing else to a transition. -/
def kind (M : TM 1 n) (s : Fin n) : Option (Fin n × Dir) :=
  match M.trans q0 s with
  | .halt => none
  | .step w d _ => some (w, d)

/-- How a half-tape answers being entered again and again: it hands the head
    back every time, or it hands it back `k` times and on the next entry either
    halts (`true`) or keeps the head for ever without halting (`false`). -/
inductive Resp where
  | inf
  | fin (k : Nat) (halts : Bool)
  deriving DecidableEq, Repr

/-- What a move does to the counter of a walk. -/
inductive Eff where
  | up
  | keep
  | down

/-- The counter after a move, or `none` if the move is not allowed: `down`
    needs something to take. -/
def Eff.app : Eff → Nat → Option Nat
  | .up, a => some (a + 1)
  | .keep, a => some a
  | .down, a => if a = 0 then none else some (a - 1)

/-- One step of the walk of a cell through its successive symbols, with a
    counter that left moves change by `eL` and right moves by `eR`. The walk
    dies on a halting symbol and on a move that the counter does not allow. -/
def cstep (M : TM 1 n) (eL eR : Eff) (s : Fin n) (a : Nat) : Option (Fin n × Nat) :=
  match kind M s with
  | none => none
  | some (w, .L) =>
    match eL.app a with
    | none => none
    | some a' => some (w, a')
  | some (w, .R) =>
    match eR.app a with
    | none => none
    | some a' => some (w, a')

/-- `k` steps of the walk, or `none` if it dies on the way. -/
def crun (M : TM 1 n) (eL eR : Eff) : Nat → Fin n → Nat → Option (Fin n × Nat)
  | 0, s, a => some (s, a)
  | k + 1, s, a =>
    match cstep M eL eR s a with
    | none => none
    | some (s', a') => crun M eL eR k s' a'

/-- The next symbol of a cell, with a halting symbol left where it is. -/
def nx (M : TM 1 n) (s : Fin n) : Fin n :=
  match kind M s with
  | none => s
  | some (w, _) => w

/-- `1` if the cell moves the head left on `s`. -/
def isL (M : TM 1 n) (s : Fin n) : Nat :=
  match kind M s with
  | some (_, .L) => 1
  | some (_, .R) => 0
  | none => 0

/-- Left moves among the first `k` visits of a cell that starts on `s`. -/
def cntL (M : TM 1 n) : Nat → Fin n → Nat
  | 0, _ => 0
  | k + 1, s => isL M s + cntL M k (nx M s)

/-- Walk until death, for at most `k` steps: the number of left moves made and
    the symbol and counter the walk dies on. `none` if it is still alive after
    `k` steps. -/
def cdie (M : TM 1 n) (eL eR : Eff) : Nat → Fin n → Nat → Option (Nat × Fin n × Nat)
  | 0, _, _ => none
  | k + 1, s, a =>
    match cstep M eL eR s a with
    | none => some (0, s, a)
    | some (s', a') =>
      match cdie M eL eR k s' a' with
      | none => none
      | some (l, x) => some (isL M s + l, x)

/-- Steps after which a walk from counter `a` that is still alive never dies. -/
def fuel (n a : Nat) : Nat := n + (a + n + 1) * n

/-- The response of a cell holding `s` on top of a half-tape with response `ρ`.

    Below a half-tape with `b` returns left, the counter is `b`, kept by a left
    move and lowered by a right one. The walk dies on a halting symbol, and
    then the cell halts, or on a right move with no return left, and then the
    half-tape below does what it does after its last return. A walk that never
    dies makes only finitely many right moves, so the cell hands the head back
    for ever.

    Below a half-tape that always returns, nothing is counted and the walk
    dies only on a halting symbol. If it never dies, the cell hands the head
    back for ever when its left moves go on, and otherwise as often as it moves
    left before it settles into moving right for good. -/
def cellResp (M : TM 1 n) (s : Fin n) : Resp → Resp
  | .fin b o =>
    match cdie M .keep .down (fuel n b) s b with
    | some (l, s', _) =>
      .fin l (match kind M s' with
        | none => true
        | some _ => o)
    | none => .inf
  | .inf =>
    match cdie M .keep .keep (fuel n 0) s 0 with
    | some (l, _) => .fin l true
    | none => if cntL M (n + n) s = cntL M n s then .fin (cntL M n s) false else .inf

/-- The response of the blank half-tape: the walk of the blank symbol with a
    counter raised by a left move and lowered by a right one. It dies on a
    halting symbol, and then the half-tape halts, or on a right move at counter
    zero, and then the half-tape keeps the head: each cell asks the next for a
    return that the next can give only by asking the one after it. -/
def blankResp [NeZero n] (M : TM 1 n) : Resp :=
  match cdie M .up .down (fuel n 0) (blank n) 0 with
  | some (l, s', _) =>
    .fin l (match kind M s' with
      | none => true
      | some _ => false)
  | none => .inf

/-- The response of a right half-tape, nearest cell first. -/
def resp [NeZero n] (M : TM 1 n) : List (Fin n) → Resp
  | [] => blankResp M
  | s :: t => cellResp M s (resp M t)

/-- Two half-tapes entered in turn, the first one first: whether the one that
    first keeps the head halts. -/
def first : Resp → Resp → Bool
  | .fin k o, .fin k' o' => if k ≤ k' then o else o'
  | .fin _ o, .inf => o
  | .inf, .fin _ o' => o'
  | .inf, .inf => false

/-- The decider. The head cell and everything right of it form one half-tape,
    and the cells left of the head form the other, seen in a mirror. -/
def decide [NeZero n] (M : TM 1 n) (_ : Fin 1) (t : Tape n) : Bool :=
  first (resp M (t.head :: t.right)) (resp M.reflect t.left)

/-! ## Counter walks

The facts about walks that the cut-off needs: a walk from a higher counter does
what the walk from a lower one does (`crun_add`), two walks from one symbol
change their counters by the same amount (`crun_diff`), and so a walk that
outlives `fuel` never dies (`crun_forever`). -/

theorem Eff.app_add {e : Eff} {a a' : Nat} (h : e.app a = some a') (d : Nat) :
    e.app (a + d) = some (a' + d) := by
  cases e <;> simp only [Eff.app] at h ⊢
  · simp only [Option.some.injEq] at h ⊢; omega
  · simp only [Option.some.injEq] at h ⊢; omega
  · split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h
      rw [if_neg (by omega)]
      simp only [Option.some.injEq]; omega

theorem Eff.app_diff {e : Eff} {a a' b b' : Nat} (h : e.app a = some a')
    (h' : e.app b = some b') : a' + b = b' + a := by
  cases e <;> simp only [Eff.app] at h h'
  · simp only [Option.some.injEq] at h h'; omega
  · simp only [Option.some.injEq] at h h'; omega
  · split at h
    · exact absurd h (by simp)
    · split at h'
      · exact absurd h' (by simp)
      · simp only [Option.some.injEq] at h h'; omega

theorem Eff.app_le {e : Eff} {a a' : Nat} (h : e.app a = some a') : a' ≤ a + 1 := by
  cases e <;> simp only [Eff.app] at h
  · simp only [Option.some.injEq] at h; omega
  · simp only [Option.some.injEq] at h; omega
  · split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h; omega

/-- A step of the walk that does not die was a left or a right move. -/
theorem cstep_some {M : TM 1 n} {eL eR : Eff} {s s' : Fin n} {a a' : Nat}
    (h : cstep M eL eR s a = some (s', a')) :
    (kind M s = some (s', .L) ∧ eL.app a = some a') ∨
    (kind M s = some (s', .R) ∧ eR.app a = some a') := by
  unfold cstep at h
  cases hk : kind M s with
  | none => rw [hk] at h; exact absurd h (by simp)
  | some wd =>
    obtain ⟨w, d⟩ := wd
    rw [hk] at h
    cases d with
    | L =>
      simp only at h
      cases he : eL.app a with
      | none => rw [he] at h; exact absurd h (by simp)
      | some b =>
        rw [he] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inl ⟨by rw [h.1], by rw [h.2]⟩
    | R =>
      simp only at h
      cases he : eR.app a with
      | none => rw [he] at h; exact absurd h (by simp)
      | some b =>
        rw [he] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inr ⟨by rw [h.1], by rw [h.2]⟩

theorem cstep_left {M : TM 1 n} {eL : Eff} (eR : Eff) {s w : Fin n} {a a' : Nat}
    (hk : kind M s = some (w, .L)) (he : eL.app a = some a') :
    cstep M eL eR s a = some (w, a') := by
  unfold cstep; rw [hk]; simp only [he]

theorem cstep_right {M : TM 1 n} (eL : Eff) {eR : Eff} {s w : Fin n} {a a' : Nat}
    (hk : kind M s = some (w, .R)) (he : eR.app a = some a') :
    cstep M eL eR s a = some (w, a') := by
  unfold cstep; rw [hk]; simp only [he]

/-- More in the counter changes nothing but the counter. -/
theorem cstep_add {M : TM 1 n} {eL eR : Eff} {s s' : Fin n} {a a' : Nat}
    (h : cstep M eL eR s a = some (s', a')) (d : Nat) :
    cstep M eL eR s (a + d) = some (s', a' + d) := by
  rcases cstep_some h with ⟨hk, he⟩ | ⟨hk, he⟩
  · exact cstep_left eR hk (Eff.app_add he d)
  · exact cstep_right eL hk (Eff.app_add he d)

/-- From one symbol, two walks move alike and change their counters alike. -/
theorem cstep_diff {M : TM 1 n} {eL eR : Eff} {s s' s'' : Fin n} {a a' b b' : Nat}
    (h : cstep M eL eR s a = some (s', a')) (h' : cstep M eL eR s b = some (s'', b')) :
    s'' = s' ∧ a' + b = b' + a := by
  rcases cstep_some h with ⟨hk, he⟩ | ⟨hk, he⟩ <;>
    rcases cstep_some h' with ⟨hk', he'⟩ | ⟨hk', he'⟩ <;>
    rw [hk] at hk' <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at hk'
  · exact ⟨hk'.1.symm, Eff.app_diff he he'⟩
  · exact ⟨hk'.1.symm, Eff.app_diff he he'⟩

theorem cstep_le {M : TM 1 n} {eL eR : Eff} {s s' : Fin n} {a a' : Nat}
    (h : cstep M eL eR s a = some (s', a')) : a' ≤ a + 1 := by
  rcases cstep_some h with ⟨_, he⟩ | ⟨_, he⟩ <;> exact Eff.app_le he

theorem cstep_nx {M : TM 1 n} {eL eR : Eff} {s s' : Fin n} {a a' : Nat}
    (h : cstep M eL eR s a = some (s', a')) : s' = nx M s := by
  unfold nx
  rcases cstep_some h with ⟨hk, _⟩ | ⟨hk, _⟩ <;> rw [hk]

theorem crun_succ {M : TM 1 n} {eL eR : Eff} {s s' : Fin n} {a a' : Nat}
    (h : cstep M eL eR s a = some (s', a')) (k : Nat) :
    crun M eL eR (k + 1) s a = crun M eL eR k s' a' := by
  simp only [crun, h]

theorem crun_succ_none {M : TM 1 n} {eL eR : Eff} {s : Fin n} {a : Nat}
    (h : cstep M eL eR s a = none) (k : Nat) :
    crun M eL eR (k + 1) s a = none := by
  simp only [crun, h]

theorem crun_add_some {M : TM 1 n} {eL eR : Eff} :
    ∀ {j : Nat} {s s' : Fin n} {a a' : Nat}, crun M eL eR j s a = some (s', a') →
      ∀ k, crun M eL eR (j + k) s a = crun M eL eR k s' a' := by
  intro j
  induction j with
  | zero =>
    intro s s' a a' h k
    simp only [crun, Option.some.injEq, Prod.mk.injEq] at h
    rw [Nat.zero_add, h.1, h.2]
  | succ j ih =>
    intro s s' a a' h k
    cases hc : cstep M eL eR s a with
    | none => rw [crun_succ_none hc] at h; exact absurd h (by simp)
    | some x =>
      obtain ⟨s1, a1⟩ := x
      rw [crun_succ hc] at h
      rw [Nat.succ_add, crun_succ hc]
      exact ih h k

theorem crun_add_none {M : TM 1 n} {eL eR : Eff} :
    ∀ {j : Nat} {s : Fin n} {a : Nat}, crun M eL eR j s a = none →
      ∀ k, crun M eL eR (j + k) s a = none := by
  intro j
  induction j with
  | zero => intro s a h; exact absurd h (by simp [crun])
  | succ j ih =>
    intro s a h k
    cases hc : cstep M eL eR s a with
    | none => rw [Nat.succ_add, crun_succ_none hc]
    | some x =>
      obtain ⟨s1, a1⟩ := x
      rw [crun_succ hc] at h
      rw [Nat.succ_add, crun_succ hc]
      exact ih h k

/-- A walk alive at step `k` was alive at every earlier step. -/
theorem crun_alive {M : TM 1 n} {eL eR : Eff} {k : Nat} {s : Fin n} {a : Nat}
    (h : crun M eL eR k s a ≠ none) {j : Nat} (hjk : j ≤ k) :
    ∃ s' a', crun M eL eR j s a = some (s', a') := by
  cases hc : crun M eL eR j s a with
  | none =>
    have := crun_add_none hc (k - j)
    rw [Nat.add_sub_cancel' hjk] at this
    exact absurd this h
  | some x => exact ⟨x.1, x.2, rfl⟩

theorem crun_last {M : TM 1 n} {eL eR : Eff} {j : Nat} {s s' : Fin n} {a a' : Nat}
    (h : crun M eL eR j s a = some (s', a')) :
    crun M eL eR (j + 1) s a = cstep M eL eR s' a' := by
  rw [crun_add_some h 1]
  cases hc : cstep M eL eR s' a' with
  | none => exact crun_succ_none hc 0
  | some x => rw [crun_succ hc]; rfl

theorem crun_add {M : TM 1 n} {eL eR : Eff} :
    ∀ {k : Nat} {s s' : Fin n} {a a' : Nat}, crun M eL eR k s a = some (s', a') →
      ∀ d, crun M eL eR k s (a + d) = some (s', a' + d) := by
  intro k
  induction k with
  | zero =>
    intro s s' a a' h d
    simp only [crun, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by rw [h.2]⟩
  | succ k ih =>
    intro s s' a a' h d
    cases hc : cstep M eL eR s a with
    | none => rw [crun_succ_none hc] at h; exact absurd h (by simp)
    | some x =>
      obtain ⟨s1, a1⟩ := x
      rw [crun_succ hc] at h
      rw [crun_succ (cstep_add hc d)]
      exact ih h d

theorem crun_diff {M : TM 1 n} {eL eR : Eff} :
    ∀ {k : Nat} {s s' s'' : Fin n} {a a' b b' : Nat}, crun M eL eR k s a = some (s', a') →
      crun M eL eR k s b = some (s'', b') → s'' = s' ∧ a' + b = b' + a := by
  intro k
  induction k with
  | zero =>
    intro s s' s'' a a' b b' h h'
    simp only [crun, Option.some.injEq, Prod.mk.injEq] at h h'
    exact ⟨by rw [← h.1, ← h'.1], by omega⟩
  | succ k ih =>
    intro s s' s'' a a' b b' h h'
    cases hc : cstep M eL eR s a with
    | none => rw [crun_succ_none hc] at h; exact absurd h (by simp)
    | some x =>
      obtain ⟨s1, a1⟩ := x
      cases hc' : cstep M eL eR s b with
      | none => rw [crun_succ_none hc'] at h'; exact absurd h' (by simp)
      | some y =>
        obtain ⟨s2, b1⟩ := y
        rw [crun_succ hc] at h
        rw [crun_succ hc'] at h'
        obtain ⟨hs, hab⟩ := cstep_diff hc hc'
        subst hs
        obtain ⟨hs', hab'⟩ := ih h h'
        exact ⟨hs', by omega⟩

theorem crun_le {M : TM 1 n} {eL eR : Eff} :
    ∀ {k : Nat} {s s' : Fin n} {a a' : Nat}, crun M eL eR k s a = some (s', a') →
      a' ≤ a + k := by
  intro k
  induction k with
  | zero =>
    intro s s' a a' h
    simp only [crun, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | succ k ih =>
    intro s s' a a' h
    cases hc : cstep M eL eR s a with
    | none => rw [crun_succ_none hc] at h; exact absurd h (by simp)
    | some x =>
      obtain ⟨s1, a1⟩ := x
      rw [crun_succ hc] at h
      have := ih h
      have := cstep_le hc
      omega

/-- **A walk that is alive after `fuel n a` steps never dies.** Within the first
    `n` steps a symbol comes up twice. If the counter is no lower the second
    time, the stretch between repeats for ever. If it is lower, each repetition
    lowers it by as much again, and the walk would be dead by now. -/
theorem crun_forever (M : TM 1 n) (eL eR : Eff) (s : Fin n) (a : Nat)
    (h : crun M eL eR (fuel n a) s a ≠ none) : ∀ k, crun M eL eR k s a ≠ none := by
  obtain ⟨i, j, hij, hjn, hrep⟩ := exists_repeat
    (fun i => match crun M eL eR i s a with
      | some x => x.1
      | none => s)
  have hn : n ≤ fuel n a := Nat.le_add_right _ _
  obtain ⟨x, ai, hi⟩ := crun_alive h (j := i) (by omega)
  obtain ⟨y, aj, hj⟩ := crun_alive h (j := j) (by omega)
  simp only [hi, hj] at hrep
  subst hrep
  have hp : crun M eL eR (j - i) x ai = some (x, aj) := by
    rw [← crun_add_some hi, Nat.add_sub_cancel' (Nat.le_of_lt hij)]
    exact hj
  by_cases hle : ai ≤ aj
  · have grow : ∀ m, ∃ k b, m ≤ k ∧ ai ≤ b ∧ crun M eL eR k x ai = some (x, b) := by
      intro m
      induction m with
      | zero => exact ⟨0, ai, Nat.le_refl _, Nat.le_refl _, rfl⟩
      | succ m ih =>
        obtain ⟨k, b, hk, hb, hc⟩ := ih
        refine ⟨k + (j - i), aj + (b - ai), by omega, by omega, ?_⟩
        rw [crun_add_some hc]
        have := crun_add hp (b - ai)
        rwa [Nat.add_sub_cancel' hb] at this
    intro k hk
    obtain ⟨k', b, hk', _, hc⟩ := grow k
    have h1 : crun M eL eR (i + k') s a = some (x, b) := by rw [crun_add_some hi]; exact hc
    have h2 := crun_add_none hk (i + k' - k)
    rw [Nat.add_sub_cancel' (by omega), h1] at h2
    exact absurd h2 (by simp)
  · have die : ∀ b, crun M eL eR ((b + 1) * (j - i)) x b = none := by
      intro b
      induction b using Nat.strongRecOn with
      | _ b ih =>
        rw [Nat.succ_mul, Nat.add_comm]
        cases hc : crun M eL eR (j - i) x b with
        | none => exact crun_add_none hc _
        | some z =>
          obtain ⟨z, b'⟩ := z
          obtain ⟨hz, hb⟩ := crun_diff hp hc
          subst hz
          rw [crun_add_some hc]
          have hlt : b' + 1 ≤ b := by omega
          have := crun_add_none (ih b' (by omega)) (b * (j - i) - (b' + 1) * (j - i))
          rwa [Nat.add_sub_cancel' (Nat.mul_le_mul_right _ hlt)] at this
    have hdead : crun M eL eR (i + (ai + 1) * (j - i)) s a = none := by
      rw [crun_add_some hi]
      exact die ai
    have hai := crun_le hi
    have hbound : i + (ai + 1) * (j - i) ≤ fuel n a := by
      have : (ai + 1) * (j - i) ≤ (a + n + 1) * n :=
        Nat.mul_le_mul (by omega) (by omega)
      unfold fuel
      omega
    have := crun_add_none hdead (fuel n a - (i + (ai + 1) * (j - i)))
    rw [Nat.add_sub_cancel' hbound] at this
    exact absurd this h

/-! ## Counting left moves -/

theorem Eff.down_app_some {a a' : Nat} (h : Eff.down.app a = some a') : a = a' + 1 := by
  simp only [Eff.app] at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h; omega

theorem Eff.down_app_none {a : Nat} (h : Eff.down.app a = none) : a = 0 := by
  simp only [Eff.app] at h
  split at h
  · assumption
  · exact absurd h (by simp)

theorem isL_left {M : TM 1 n} {s w : Fin n} (h : kind M s = some (w, .L)) : isL M s = 1 := by
  unfold isL; rw [h]

theorem isL_right {M : TM 1 n} {s w : Fin n} (h : kind M s = some (w, .R)) : isL M s = 0 := by
  unfold isL; rw [h]

theorem isL_le (M : TM 1 n) (s : Fin n) : isL M s ≤ 1 := by
  unfold isL
  split <;> omega

theorem nx_of_kind {M : TM 1 n} {s w : Fin n} {d : Dir} (h : kind M s = some (w, d)) :
    nx M s = w := by
  unfold nx; rw [h]

theorem cntL_succ_left {M : TM 1 n} {s w : Fin n} (h : kind M s = some (w, .L)) (k : Nat) :
    cntL M (k + 1) s = cntL M k w + 1 := by
  simp only [cntL, isL_left h, nx_of_kind h]; omega

theorem cntL_succ_right {M : TM 1 n} {s w : Fin n} (h : kind M s = some (w, .R)) (k : Nat) :
    cntL M (k + 1) s = cntL M k w := by
  simp only [cntL, isL_right h, nx_of_kind h]; omega

theorem cntL_add (M : TM 1 n) (j k : Nat) (s : Fin n) :
    cntL M (j + k) s = cntL M j s + cntL M k (iter (nx M) j s) := by
  induction j generalizing s with
  | zero => simp only [Nat.zero_add, cntL, iter]
  | succ j ih =>
    rw [Nat.succ_add]
    simp only [cntL, iter, ih, Nat.add_assoc]

theorem cntL_mono (M : TM 1 n) {j k : Nat} (hjk : j ≤ k) (s : Fin n) :
    cntL M j s ≤ cntL M k s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [cntL_add]
  exact Nat.le_add_right _ _

/-- The symbols of a walk are the successive symbols of the cell. -/
theorem crun_iter {M : TM 1 n} {eL eR : Eff} :
    ∀ {k : Nat} {s s' : Fin n} {a a' : Nat}, crun M eL eR k s a = some (s', a') →
      s' = iter (nx M) k s := by
  intro k
  induction k with
  | zero =>
    intro s s' a a' h
    simp only [crun, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  | succ k ih =>
    intro s s' a a' h
    cases hc : cstep M eL eR s a with
    | none => rw [crun_succ_none hc] at h; exact absurd h (by simp)
    | some x =>
      obtain ⟨s1, a1⟩ := x
      rw [crun_succ hc] at h
      rw [ih h, cstep_nx hc]
      rfl

/-- The count after one more step of a walk. -/
theorem cntL_last {M : TM 1 n} {eL eR : Eff} {j : Nat} {s s' : Fin n} {a a' : Nat}
    (h : crun M eL eR j s a = some (s', a')) : cntL M (j + 1) s = cntL M j s + isL M s' := by
  rw [cntL_add, ← crun_iter h]
  simp only [cntL, Nat.add_zero]

/-- With left moves raising the counter and right moves lowering it, the
    counter is the number of left moves less the number of right moves. -/
theorem crun_updown {M : TM 1 n} :
    ∀ {k : Nat} {s s' : Fin n} {a a' : Nat}, crun M .up .down k s a = some (s', a') →
      a' + k = a + 2 * cntL M k s := by
  intro k
  induction k with
  | zero =>
    intro s s' a a' h
    simp only [crun, Option.some.injEq, Prod.mk.injEq] at h
    simp only [cntL]; omega
  | succ k ih =>
    intro s s' a a' h
    cases hc : cstep M .up .down s a with
    | none => rw [crun_succ_none hc] at h; exact absurd h (by simp)
    | some x =>
      obtain ⟨s1, a1⟩ := x
      rw [crun_succ hc] at h
      have := ih h
      rcases cstep_some hc with ⟨hk, he⟩ | ⟨hk, he⟩
      · simp only [Eff.app, Option.some.injEq] at he
        rw [cntL_succ_left hk]; omega
      · have := Eff.down_app_some he
        rw [cntL_succ_right hk]; omega

theorem cdie_some {M : TM 1 n} {eL eR : Eff} :
    ∀ {k : Nat} {s : Fin n} {a l : Nat} {s' : Fin n} {a' : Nat},
      cdie M eL eR k s a = some (l, s', a') →
      ∃ J, crun M eL eR J s a = some (s', a') ∧ cstep M eL eR s' a' = none ∧
        cntL M J s = l := by
  intro k
  induction k with
  | zero => intro s a l s' a' h; exact absurd h (by simp [cdie])
  | succ k ih =>
    intro s a l s' a' h
    cases hc : cstep M eL eR s a with
    | none =>
      simp only [cdie, hc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨0, rfl, hc, rfl⟩
    | some x =>
      obtain ⟨s1, a1⟩ := x
      cases hd : cdie M eL eR k s1 a1 with
      | none => simp only [cdie, hc, hd] at h; exact absurd h (by simp)
      | some y =>
        obtain ⟨l1, s2, a2⟩ := y
        simp only [cdie, hc, hd, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨J, hJ, hdead, hl⟩ := ih hd
        refine ⟨J + 1, by rw [crun_succ hc]; exact hJ, hdead, ?_⟩
        simp only [cntL, ← cstep_nx hc, hl]

theorem cdie_none {M : TM 1 n} {eL eR : Eff} :
    ∀ {k : Nat} {s : Fin n} {a : Nat}, cdie M eL eR k s a = none →
      crun M eL eR k s a ≠ none := by
  intro k
  induction k with
  | zero => intro s a _; simp [crun]
  | succ k ih =>
    intro s a h
    cases hc : cstep M eL eR s a with
    | none => simp only [cdie, hc] at h; exact absurd h (by simp)
    | some x =>
      obtain ⟨s1, a1⟩ := x
      cases hd : cdie M eL eR k s1 a1 with
      | none => rw [crun_succ hc]; exact ih hd
      | some y => simp only [cdie, hc, hd] at h; exact absurd h (by simp)

/-- A walk that never dies. -/
def Alive (M : TM 1 n) (eL eR : Eff) (s : Fin n) (a : Nat) : Prop :=
  ∀ k, crun M eL eR k s a ≠ none

theorem Alive.step {M : TM 1 n} {eL eR : Eff} {s : Fin n} {a : Nat}
    (h : Alive M eL eR s a) :
    ∃ s' a', cstep M eL eR s a = some (s', a') ∧ Alive M eL eR s' a' := by
  cases hc : cstep M eL eR s a with
  | none => exact absurd (crun_succ_none hc 0) (h 1)
  | some x =>
    obtain ⟨s1, a1⟩ := x
    exact ⟨s1, a1, rfl, fun k => by rw [← crun_succ hc]; exact h (k + 1)⟩

/-! ## The cycle a cell ends up in -/

/-- After `n` visits a cell is on a symbol it will hold again. -/
theorem orbit_loop (M : TM 1 n) (s : Fin n) :
    ∃ p, 0 < p ∧ p ≤ n ∧ iter (nx M) p (iter (nx M) n s) = iter (nx M) n s := by
  obtain ⟨i, j, hij, hjn, hrep⟩ := exists_repeat (fun i => iter (nx M) i s)
  refine ⟨j - i, by omega, by omega, ?_⟩
  rw [← iter_add]
  have h1 : n + (j - i) = j + (n - i) := by omega
  rw [h1, iter_add, ← hrep, ← iter_add]
  congr 1
  omega

/-- The cell moves the head left arbitrarily often. -/
def Unb (M : TM 1 n) (s : Fin n) : Prop :=
  ∀ B, ∃ k, B ≤ cntL M k s

theorem Unb.nx {M : TM 1 n} {s : Fin n} (h : Unb M s) : Unb M (nx M s) := by
  intro B
  obtain ⟨k, hk⟩ := h (B + 1)
  cases k with
  | zero => simp only [cntL] at hk; exact absurd hk (by omega)
  | succ k =>
    have := isL_le M s
    simp only [cntL] at hk
    exact ⟨k, by omega⟩

/-- A cell on a cycle with a left move on it moves the head left arbitrarily often. -/
theorem unb_of_loop {M : TM 1 n} {x : Fin n} {p m : Nat} (hp : 0 < p)
    (hloop : iter (nx M) p x = x) (hm : 1 ≤ cntL M m x) : Unb M x := by
  have loops : ∀ m, ∃ q, m ≤ q ∧ iter (nx M) q x = x := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.le_refl _, rfl⟩
    | succ m ih =>
      obtain ⟨q, hq, hx⟩ := ih
      exact ⟨q + p, by omega, by rw [iter_add, hx, hloop]⟩
  obtain ⟨q, hq, hx⟩ := loops m
  have hqpos : 1 ≤ cntL M q x := Nat.le_trans hm (cntL_mono M hq x)
  intro B
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨q + k, by rw [cntL_add, hx]; omega⟩

/-- A cell on a cycle with no left move on it never moves the head left. -/
theorem cntL_zero_of_loop {M : TM 1 n} {x : Fin n} {p : Nat} (hp : 0 < p)
    (hloop : iter (nx M) p x = x) (hp0 : cntL M p x = 0) : ∀ k, cntL M k x = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    by_cases hk : k ≤ p
    · have := cntL_mono M hk x
      omega
    · have h1 := cntL_add M p (k - p) x
      rw [Nat.add_sub_cancel' (by omega), hloop, hp0, ih (k - p) (by omega)] at h1
      exact h1

/-- A left move between visits `n` and `2n` is on the cycle, so it comes back. -/
theorem unb_of_window (M : TM 1 n) (s : Fin n) (h : cntL M (n + n) s ≠ cntL M n s) :
    Unb M s := by
  obtain ⟨p, hp, hpn, hloop⟩ := orbit_loop M s
  rw [cntL_add] at h
  have hx : Unb M (iter (nx M) n s) := unb_of_loop (m := n) hp hloop (by omega)
  intro B
  obtain ⟨k, hk⟩ := hx B
  exact ⟨n + k, by rw [cntL_add]; omega⟩

/-- No left move between visits `n` and `2n` means none on the cycle, so none later. -/
theorem cntL_of_window (M : TM 1 n) (s : Fin n) (h : cntL M (n + n) s = cntL M n s) :
    ∀ k, cntL M (n + k) s = cntL M n s := by
  obtain ⟨p, hp, hpn, hloop⟩ := orbit_loop M s
  rw [cntL_add] at h
  have hp0 : cntL M p (iter (nx M) n s) = 0 := by
    have := cntL_mono M hpn (iter (nx M) n s)
    omega
  intro k
  rw [cntL_add, cntL_zero_of_loop hp hloop hp0 k]
  rfl

/-! ## What the decider computes, on the machine itself

From here on the statements are about runs of the machine. `entR C r` is the
configuration with the head on the first cell of the right half-tape `r` and
the cells `C` to its left; `ExcR`, `HaltR` and `DivR` say what entering `r`
leads to, whatever `C` is, and `Sem M r ρ` says that `r` answers as `ρ` does. -/

section Semantics

variable [NeZero n]

/-! ## Runs -/

theorem isHalted_run_of_le {m n : Nat} [NeZero n] (M : TM m n) {j k : Nat} (c : Config m n)
    (h : (run M j c).isHalted = true) (hjk : j ≤ k) : (run M k c).isHalted = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [run_add]
  cases hc : run M j c with
  | halted t => rw [run_halted]; rfl
  | running q t => rw [hc] at h; exact absurd h Bool.false_ne_true

/-- Halting does not depend on where along the run one starts to look. -/
theorem halts_run_iff {m n : Nat} [NeZero n] (M : TM m n) (k : Nat) (c : Config m n) :
    Halts M (run M k c) ↔ Halts M c := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨k + j, by rw [run_add]; exact hj⟩
  · rintro ⟨j, hj⟩
    by_cases hjk : j ≤ k
    · exact ⟨0, isHalted_run_of_le M c hj hjk⟩
    · refine ⟨j - k, ?_⟩
      rw [← run_add, Nat.add_sub_cancel' (by omega)]
      exact hj

/-- A set of running configurations, each of which leads back into the set in
    at least one step, contains no configuration that halts. -/
theorem not_halts_of_progress {m n : Nat} [NeZero n] (M : TM m n) (P : Config m n → Prop)
    (hrun : ∀ c, P c → c.isHalted = false)
    (hstep : ∀ c, P c → ∃ k, P (run M (k + 1) c)) :
    ∀ c, P c → ¬ Halts M c := by
  intro c hc ⟨K, hK⟩
  induction K using Nat.strongRecOn generalizing c with
  | _ K ih =>
    obtain ⟨k, hk⟩ := hstep c hc
    by_cases h : K ≤ k + 1
    · have := isHalted_run_of_le M c hK h
      rw [hrun _ hk] at this
      exact Bool.false_ne_true this
    · refine ih (K - (k + 1)) (by omega) _ hk ?_
      rw [← run_add, Nat.add_sub_cancel' (by omega)]
      exact hK

/-! ## One cell -/

theorem state_eq (q : Fin 1) : q = q0 := Fin.ext (by have := q.isLt; show q.val = 0; omega)

theorem step_cell (M : TM 1 n) (q : Fin 1) (l : List (Fin n)) (s : Fin n) (r : List (Fin n)) :
    step M (.running q ⟨l, s, r⟩) =
      match kind M s with
      | none => .halted ⟨l, s, r⟩
      | some (w, d) => .running q0 (Tape.move d ⟨l, w, r⟩) := by
  rw [state_eq q]
  simp only [step, kind]
  cases M.trans q0 s with
  | halt => rfl
  | step w d q' => rw [state_eq q']

/-- The head on the first cell of the right half-tape `r`, with `C` to its left. -/
def entR (C r : List (Fin n)) : Config 1 n :=
  .running q0 ⟨C, r.headD (blank n), r.tail⟩

/-- The head on the first cell of the left half-tape `C`, with `r` to its right. -/
def entL (C r : List (Fin n)) : Config 1 n :=
  .running q0 ⟨C.tail, C.headD (blank n), r⟩

theorem step_halt (M : TM 1 n) {s : Fin n} (h : kind M s = none) (C t : List (Fin n)) :
    step M (entR C (s :: t)) = .halted ⟨C, s, t⟩ := by
  show step M (.running q0 ⟨C, s, t⟩) = _
  rw [step_cell, h]

theorem step_left (M : TM 1 n) {s w : Fin n} (h : kind M s = some (w, .L))
    (C t : List (Fin n)) : step M (entR C (s :: t)) = entL C (w :: t) := by
  show step M (.running q0 ⟨C, s, t⟩) = _
  rw [step_cell, h]
  cases C <;> rfl

theorem step_right (M : TM 1 n) {s w : Fin n} (h : kind M s = some (w, .R))
    (C t : List (Fin n)) : step M (entR C (s :: t)) = entR (w :: C) t := by
  show step M (.running q0 ⟨C, s, t⟩) = _
  rw [step_cell, h]
  cases t <;> rfl

/-! ## What a half-tape does -/

/-- Entered from the left, `r` hands the head back and is left as `r'`. -/
def ExcR (M : TM 1 n) (r r' : List (Fin n)) : Prop :=
  ∀ C, ∃ k, run M (k + 1) (entR C r) = entL C r'

/-- Entered from the left, `r` halts. -/
def HaltR (M : TM 1 n) (r : List (Fin n)) : Prop :=
  ∀ C, Halts M (entR C r)

/-- Entered from the left, `r` never halts. -/
def DivR (M : TM 1 n) (r : List (Fin n)) : Prop :=
  ∀ C, ¬ Halts M (entR C r)

/-- `r` hands the head back however often it is entered. -/
def Forever (M : TM 1 n) (r : List (Fin n)) : Prop :=
  ∃ S : List (Fin n) → Prop, S r ∧ ∀ x, S x → ∃ x', ExcR M x x' ∧ S x'

/-- `r` hands the head back `k` times and then halts (`true`) or never halts. -/
def SemFin (M : TM 1 n) : Nat → Bool → List (Fin n) → Prop
  | 0, true, r => HaltR M r
  | 0, false, r => DivR M r
  | k + 1, o, r => ∃ r', ExcR M r r' ∧ SemFin M k o r'

/-- `r` answers as `ρ` says. -/
def Sem (M : TM 1 n) (r : List (Fin n)) : Resp → Prop
  | .inf => Forever M r
  | .fin k o => SemFin M k o r

/-- Entering `r` leads to entering `r'` with nothing else changed. -/
def Pre (M : TM 1 n) (r r' : List (Fin n)) : Prop :=
  ∀ C, ∃ k, run M k (entR C r) = entR C r'

theorem Pre.refl (M : TM 1 n) (r : List (Fin n)) : Pre M r r := fun _ => ⟨0, rfl⟩

theorem Pre.trans {M : TM 1 n} {r r' r'' : List (Fin n)} (h : Pre M r r') (h' : Pre M r' r'') :
    Pre M r r'' := by
  intro C
  obtain ⟨k, hk⟩ := h C
  obtain ⟨k', hk'⟩ := h' C
  exact ⟨k + k', by rw [run_add, hk, hk']⟩

theorem HaltR.of_pre {M : TM 1 n} {r r' : List (Fin n)} (h : HaltR M r') (hp : Pre M r r') :
    HaltR M r := by
  intro C
  obtain ⟨k, hk⟩ := hp C
  exact (halts_run_iff M k _).mp (hk ▸ h C)

theorem DivR.of_pre {M : TM 1 n} {r r' : List (Fin n)} (h : DivR M r') (hp : Pre M r r') :
    DivR M r := by
  intro C hh
  obtain ⟨k, hk⟩ := hp C
  exact h C (hk ▸ (halts_run_iff M k _).mpr hh)

theorem ExcR.of_pre {M : TM 1 n} {r r' x : List (Fin n)} (h : ExcR M r' x) (hp : Pre M r r') :
    ExcR M r x := by
  intro C
  obtain ⟨k, hk⟩ := hp C
  obtain ⟨k', hk'⟩ := h C
  exact ⟨k + k', by rw [Nat.add_assoc, run_add, hk, hk']⟩

theorem SemFin.of_pre {M : TM 1 n} {r r' : List (Fin n)} {k : Nat} {o : Bool}
    (h : SemFin M k o r') (hp : Pre M r r') : SemFin M k o r := by
  cases k with
  | zero =>
    cases o with
    | true => exact HaltR.of_pre h hp
    | false => exact DivR.of_pre h hp
  | succ k =>
    obtain ⟨x, hx, hs⟩ := h
    exact ⟨x, hx.of_pre hp, hs⟩

theorem Forever.next {M : TM 1 n} {r : List (Fin n)} (h : Forever M r) :
    ∃ r', ExcR M r r' ∧ Forever M r' := by
  obtain ⟨S, hr, hS⟩ := h
  obtain ⟨r', hx, hr'⟩ := hS r hr
  exact ⟨r', hx, S, hr', hS⟩

theorem Forever.of_pre {M : TM 1 n} {r r' : List (Fin n)} (h : Forever M r') (hp : Pre M r r') :
    Forever M r := by
  obtain ⟨S, hr, hS⟩ := h
  refine ⟨fun x => x = r ∨ S x, Or.inl rfl, ?_⟩
  rintro x (rfl | hx)
  · obtain ⟨x', hx', hs⟩ := hS r' hr
    exact ⟨x', hx'.of_pre hp, Or.inr hs⟩
  · obtain ⟨x', hx', hs⟩ := hS x hx
    exact ⟨x', hx', Or.inr hs⟩

theorem haltR_of_halt {M : TM 1 n} {s : Fin n} (h : kind M s = none) (t : List (Fin n)) :
    HaltR M (s :: t) := by
  intro C
  refine ⟨1, ?_⟩
  show (step M (entR C (s :: t))).isHalted = true
  rw [step_halt M h]
  rfl

theorem excR_of_left {M : TM 1 n} {s w : Fin n} (h : kind M s = some (w, .L))
    (t : List (Fin n)) : ExcR M (s :: t) (w :: t) :=
  fun C => ⟨0, step_left M h C t⟩

/-- A right move into a half-tape that hands the head back. -/
theorem run_right {M : TM 1 n} {s w : Fin n} {t t' : List (Fin n)}
    (h : kind M s = some (w, .R)) (hx : ExcR M t t') (C : List (Fin n)) :
    ∃ k, run M (k + 1) (entR C (s :: t)) = entR C (w :: t') := by
  obtain ⟨k, hk⟩ := hx (w :: C)
  refine ⟨k + 1, ?_⟩
  show run M (k + 1) (step M (entR C (s :: t))) = _
  rw [step_right M h, hk]
  rfl

theorem pre_of_right {M : TM 1 n} {s w : Fin n} {t t' : List (Fin n)}
    (h : kind M s = some (w, .R)) (hx : ExcR M t t') : Pre M (s :: t) (w :: t') := by
  intro C
  obtain ⟨k, hk⟩ := run_right h hx C
  exact ⟨k + 1, hk⟩

/-- A right move into a half-tape that keeps the head. -/
theorem semFin_zero_of_right {M : TM 1 n} {s w : Fin n} {t : List (Fin n)} {o : Bool}
    (h : kind M s = some (w, .R)) (ht : SemFin M 0 o t) : SemFin M 0 o (s :: t) := by
  have hstep : ∀ C, run M 1 (entR C (s :: t)) = entR (w :: C) t := fun C => step_right M h C t
  cases o with
  | true =>
    intro C
    exact (halts_run_iff M 1 _).mp (hstep C ▸ ht (w :: C))
  | false =>
    intro C hh
    exact ht (w :: C) (hstep C ▸ (halts_run_iff M 1 _).mpr hh)

/-! ## A cell on top of a half-tape -/

/-- The walk of a cell that dies. The half-tape below it is in a state `T a`
    that depends on the counter; a right move that the counter allows finds it
    handing the head back, and one that the counter forbids finds it keeping
    the head as `o` says. Then the cell and the half-tape together hand the
    head back once for each left move of the walk, and after that halt if the
    walk died on a halting symbol and do as `o` says otherwise. -/
theorem sem_of_death {M : TM 1 n} {eR : Eff} {o : Bool} (T : Nat → List (Fin n) → Prop)
    (hR : ∀ a a' t, eR.app a = some a' → T a t → ∃ t', ExcR M t t' ∧ T a' t')
    (hD : ∀ a t, eR.app a = none → T a t → SemFin M 0 o t) :
    ∀ (J : Nat) (s : Fin n) (a : Nat) (t : List (Fin n)) (s' : Fin n) (a' : Nat),
      crun M .keep eR J s a = some (s', a') → cstep M .keep eR s' a' = none → T a t →
      SemFin M (cntL M J s) (match kind M s' with
        | none => true
        | some _ => o) (s :: t) := by
  intro J
  induction J with
  | zero =>
    intro s a t s' a' h hdead hT
    simp only [crun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hk : kind M s with
    | none => exact haltR_of_halt hk t
    | some wd =>
      obtain ⟨w, d⟩ := wd
      cases d with
      | L => exact absurd (cstep_left eR hk (a' := a) rfl) (by rw [hdead]; simp)
      | R =>
        cases he : eR.app a with
        | none => exact semFin_zero_of_right hk (hD a t he hT)
        | some b => exact absurd (cstep_right .keep hk he) (by rw [hdead]; simp)
  | succ J ih =>
    intro s a t s' a' h hdead hT
    cases hc : cstep M .keep eR s a with
    | none => rw [crun_succ_none hc] at h; exact absurd h (by simp)
    | some x =>
      obtain ⟨s1, a1⟩ := x
      rw [crun_succ hc] at h
      rcases cstep_some hc with ⟨hk, he⟩ | ⟨hk, he⟩
      · simp only [Eff.app, Option.some.injEq] at he
        subst he
        rw [cntL_succ_left hk]
        exact ⟨s1 :: t, excR_of_left hk t, ih s1 a t s' a' h hdead hT⟩
      · rw [cntL_succ_right hk]
        obtain ⟨t', hx, hT'⟩ := hR a a1 t he hT
        exact (ih s1 a1 t' s' a' h hdead hT').of_pre (pre_of_right hk hx)

/-- A walk that never dies, over a half-tape that will hand the head back `a`
    more times: the walk makes at most `a` more right moves, so a left move comes. -/
theorem next_left_fin {M : TM 1 n} {o : Bool} :
    ∀ (a : Nat) (s : Fin n) (t : List (Fin n)), Alive M .keep .down s a → SemFin M a o t →
      ∃ s' a' t', ExcR M (s :: t) (s' :: t') ∧ Alive M .keep .down s' a' ∧
        SemFin M a' o t' := by
  intro a
  induction a with
  | zero =>
    intro s t hal hT
    obtain ⟨s1, a1, hc, hal1⟩ := hal.step
    rcases cstep_some hc with ⟨hk, he⟩ | ⟨hk, he⟩
    · simp only [Eff.app, Option.some.injEq] at he
      subst he
      exact ⟨s1, 0, t, excR_of_left hk t, hal1, hT⟩
    · have := Eff.down_app_some he
      exact absurd this (by omega)
  | succ a ih =>
    intro s t hal hT
    obtain ⟨s1, a1, hc, hal1⟩ := hal.step
    rcases cstep_some hc with ⟨hk, he⟩ | ⟨hk, he⟩
    · simp only [Eff.app, Option.some.injEq] at he
      subst he
      exact ⟨s1, a + 1, t, excR_of_left hk t, hal1, hT⟩
    · have ha := Eff.down_app_some he
      have ha' : a1 = a := by omega
      subst ha'
      obtain ⟨t', hx, hT'⟩ := hT
      obtain ⟨s', a', t'', hx', hal', hT''⟩ := ih s1 t' hal1 hT'
      exact ⟨s', a', t'', hx'.of_pre (pre_of_right hk hx), hal', hT''⟩

theorem forever_cell_fin {M : TM 1 n} {o : Bool} {s : Fin n} {a : Nat} {t : List (Fin n)}
    (hal : Alive M .keep .down s a) (hT : SemFin M a o t) : Forever M (s :: t) := by
  refine ⟨fun x => ∃ s a t, x = s :: t ∧ Alive M .keep .down s a ∧ SemFin M a o t,
    ⟨s, a, t, rfl, hal, hT⟩, ?_⟩
  rintro x ⟨s, a, t, rfl, hal, hT⟩
  obtain ⟨s', a', t', hx, hal', hT'⟩ := next_left_fin a s t hal hT
  exact ⟨s' :: t', hx, s', a', t', rfl, hal', hT'⟩

/-- Over a half-tape that always hands the head back, a cell that will move
    left again does so after finitely many right moves. -/
theorem next_left_inf {M : TM 1 n} :
    ∀ (k : Nat) (s : Fin n) (t : List (Fin n)), 0 < cntL M k s →
      Alive M .keep .keep s 0 → Unb M s → Forever M t →
      ∃ s' t', ExcR M (s :: t) (s' :: t') ∧ Alive M .keep .keep s' 0 ∧ Unb M s' ∧
        Forever M t' := by
  intro k
  induction k with
  | zero => intro s t h; exact absurd h (Nat.lt_irrefl 0)
  | succ k ih =>
    intro s t hpos hal hU hT
    obtain ⟨s1, a1, hc, hal1⟩ := hal.step
    rcases cstep_some hc with ⟨hk, he⟩ | ⟨hk, he⟩
    · simp only [Eff.app, Option.some.injEq] at he
      subst he
      exact ⟨s1, t, excR_of_left hk t, hal1, nx_of_kind hk ▸ hU.nx, hT⟩
    · simp only [Eff.app, Option.some.injEq] at he
      subst he
      rw [cntL_succ_right hk] at hpos
      obtain ⟨t', hx, hT'⟩ := hT.next
      obtain ⟨s', t'', hx', hal', hU', hT''⟩ :=
        ih s1 t' hpos hal1 (nx_of_kind hk ▸ hU.nx) hT'
      exact ⟨s', t'', hx'.of_pre (pre_of_right hk hx), hal', hU', hT''⟩

theorem forever_cell_inf {M : TM 1 n} {s : Fin n} {t : List (Fin n)}
    (hal : Alive M .keep .keep s 0) (hU : Unb M s) (hT : Forever M t) :
    Forever M (s :: t) := by
  refine ⟨fun x => ∃ s t, x = s :: t ∧ Alive M .keep .keep s 0 ∧ Unb M s ∧ Forever M t,
    ⟨s, t, rfl, hal, hU, hT⟩, ?_⟩
  rintro x ⟨s, t, rfl, hal, hU, hT⟩
  obtain ⟨k, hk⟩ := hU 1
  obtain ⟨s', t', hx, hal', hU', hT'⟩ := next_left_inf k s t hk hal hU hT
  exact ⟨s' :: t', hx, s', t', rfl, hal', hU', hT'⟩

/-- Over a half-tape that always hands the head back, a cell that only ever
    moves right keeps the head for ever. -/
theorem div_cell_inf {M : TM 1 n} {s : Fin n} {t : List (Fin n)}
    (hal : Alive M .keep .keep s 0) (h0 : ∀ k, cntL M k s = 0) (hT : Forever M t) :
    DivR M (s :: t) := by
  intro C
  refine not_halts_of_progress M
    (fun c => ∃ C s t, c = entR C (s :: t) ∧ Alive M .keep .keep s 0 ∧
      (∀ k, cntL M k s = 0) ∧ Forever M t) ?_ ?_ _ ⟨C, s, t, rfl, hal, h0, hT⟩
  · rintro c ⟨C, s, t, rfl, -⟩
    rfl
  · rintro c ⟨C, s, t, rfl, hal, h0, hT⟩
    obtain ⟨s1, a1, hc, hal1⟩ := hal.step
    rcases cstep_some hc with ⟨hk, he⟩ | ⟨hk, he⟩
    · have := h0 1
      rw [cntL_succ_left hk] at this
      exact absurd this (by omega)
    · simp only [Eff.app, Option.some.injEq] at he
      subst he
      obtain ⟨t', hx, hT'⟩ := hT.next
      obtain ⟨k, hrun⟩ := run_right hk hx C
      refine ⟨k, C, s1, t', hrun, hal1, fun j => ?_, hT'⟩
      have := h0 (j + 1)
      rwa [cntL_succ_right hk] at this

/-- Over a half-tape that always hands the head back, a cell whose left moves
    all come among its first `j` visits hands the head back once for each and
    then keeps it. -/
theorem semFin_cell_inf {M : TM 1 n} :
    ∀ (j : Nat) (s : Fin n) (t : List (Fin n)), Alive M .keep .keep s 0 →
      (∀ k, cntL M (j + k) s = cntL M j s) → Forever M t →
      SemFin M (cntL M j s) false (s :: t) := by
  intro j
  induction j with
  | zero =>
    intro s t hal h hT
    exact div_cell_inf hal (fun k => by have := h k; rwa [Nat.zero_add] at this) hT
  | succ j ih =>
    intro s t hal h hT
    obtain ⟨s1, a1, hc, hal1⟩ := hal.step
    rcases cstep_some hc with ⟨hk, he⟩ | ⟨hk, he⟩
    · simp only [Eff.app, Option.some.injEq] at he
      subst he
      rw [cntL_succ_left hk]
      refine ⟨s1 :: t, excR_of_left hk t, ih s1 t hal1 (fun k => ?_) hT⟩
      have := h k
      rw [Nat.succ_add, cntL_succ_left hk, cntL_succ_left hk] at this
      omega
    · simp only [Eff.app, Option.some.injEq] at he
      subst he
      rw [cntL_succ_right hk]
      obtain ⟨t', hx, hT'⟩ := hT.next
      refine (ih s1 t' hal1 (fun k => ?_) hT').of_pre (pre_of_right hk hx)
      have := h k
      rwa [Nat.succ_add, cntL_succ_right hk, cntL_succ_right hk] at this

/-- **A cell on top of a half-tape answers as `cellResp` says.** -/
theorem cellResp_sem {M : TM 1 n} {s : Fin n} {t : List (Fin n)} {ρ : Resp}
    (h : Sem M t ρ) : Sem M (s :: t) (cellResp M s ρ) := by
  cases ρ with
  | inf =>
    cases hd : cdie M .keep .keep (fuel n 0) s 0 with
    | none =>
      have hal : Alive M .keep .keep s 0 := crun_forever M _ _ s 0 (cdie_none hd)
      by_cases hw : cntL M (n + n) s = cntL M n s
      · simp only [cellResp, hd, if_pos hw]
        exact semFin_cell_inf n s t hal (cntL_of_window M s hw) h
      · simp only [cellResp, hd, if_neg hw]
        exact forever_cell_inf hal (unb_of_window M s hw) h
    | some x =>
      obtain ⟨l, s', a'⟩ := x
      obtain ⟨J, hJ, hdead, hl⟩ := cdie_some hd
      simp only [cellResp, hd]
      have := sem_of_death (M := M) (eR := .keep) (o := true) (fun _ t => Forever M t)
        (fun _ _ _ _ h => h.next) (fun a t he _ => absurd he (by simp [Eff.app]))
        J s 0 t s' a' hJ hdead h
      rw [hl] at this
      cases hk : kind M s' <;> rw [hk] at this <;> exact this
  | fin b o =>
    cases hd : cdie M .keep .down (fuel n b) s b with
    | none =>
      have hal : Alive M .keep .down s b := crun_forever M _ _ s b (cdie_none hd)
      simp only [cellResp, hd]
      exact forever_cell_fin hal h
    | some x =>
      obtain ⟨l, s', a'⟩ := x
      obtain ⟨J, hJ, hdead, hl⟩ := cdie_some hd
      simp only [cellResp, hd]
      have := sem_of_death (M := M) (eR := .down) (o := o) (fun a t => SemFin M a o t)
        (fun a a' t he hT => by
          have := Eff.down_app_some he
          subst this
          exact hT)
        (fun a t he hT => by
          have := Eff.down_app_none he
          subst this
          exact hT)
        J s b t s' a' hJ hdead h
      rw [hl] at this
      exact this

/-! ## The blank half-tape

The blank half-tape is a blank cell on top of another blank half-tape, so its
walk is the walk of the blank symbol with a counter for the returns it may
still ask of the half-tape below: one more for every return it has made itself
(`up` on a left move), one fewer for every return it has asked for (`down` on a
right move). The half-tape below has made fewer returns than the one above is
about to complete, which is what the induction on the number of returns needs. -/

/-- `BSt M k t`: `t` is the blank half-tape after it has handed the head back
    `k` times. Its first cell holds the symbol the walk reached with its `k`-th
    left move, and the rest is the blank half-tape after as many returns as the
    walk had made right moves by then. -/
inductive BSt (M : TM 1 n) : Nat → List (Fin n) → Prop where
  | zero : BSt M 0 []
  | ret {j k r a : Nat} {s w : Fin n} {t : List (Fin n)} :
      crun M .up .down j (blank n) 0 = some (s, a) → kind M s = some (w, .L) →
      a + r = cntL M j (blank n) → k = cntL M j (blank n) + 1 → BSt M r t →
      BSt M k (w :: t)

/-- While the walk is alive, the blank half-tape hands the head back. -/
theorem bst_ret {M : TM 1 n} {J : Nat} (hJ : crun M .up .down J (blank n) 0 ≠ none) :
    ∀ (k : Nat), k < cntL M J (blank n) → ∀ t, BSt M k t →
      ∃ t', ExcR M t t' ∧ BSt M (k + 1) t' := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk t ht
    -- From the middle of the walk's `k + 1`-st stretch of right moves.
    have inner : ∀ (d i : Nat) (s : Fin n) (a r : Nat) (t : List (Fin n)), i + d = J →
        crun M .up .down i (blank n) 0 = some (s, a) → cntL M i (blank n) = k →
        a + r = k → BSt M r t → ∃ t', ExcR M (s :: t) t' ∧ BSt M (k + 1) t' := by
      intro d
      induction d with
      | zero =>
        intro i s a r t hi hc hL _ _
        rw [Nat.add_zero] at hi
        subst hi
        exact absurd hL (by omega)
      | succ d ihd =>
        intro i s a r t hi hc hL har hr
        obtain ⟨s1, a1, hc1⟩ := crun_alive hJ (j := i + 1) (by omega)
        have hstep := hc1
        rw [crun_last hc] at hstep
        rcases cstep_some hstep with ⟨hkd, he⟩ | ⟨hkd, he⟩
        · exact ⟨s1 :: t, excR_of_left hkd t, BSt.ret hc hkd (by omega) (by omega) hr⟩
        · have ha := Eff.down_app_some he
          obtain ⟨t1, hx, hr1⟩ := ih r (by omega) (by omega) t hr
          have hL1 : cntL M (i + 1) (blank n) = k := by
            rw [cntL_last hc, isL_right hkd]; omega
          obtain ⟨t', hx', hb⟩ :=
            ihd (i + 1) s1 a1 (r + 1) t1 (by omega) hc1 hL1 (by omega) hr1
          exact ⟨t', hx'.of_pre (pre_of_right hkd hx), hb⟩
    cases ht with
    | zero =>
      obtain ⟨t', hx, hb⟩ := inner J 0 (blank n) 0 0 [] (by omega) rfl rfl rfl BSt.zero
      exact ⟨t', hx, hb⟩
    | @ret j _ r a s w t0 hc hkd har hk' hr =>
      have hc1 : crun M .up .down (j + 1) (blank n) 0 = some (w, a + 1) := by
        rw [crun_last hc]; exact cstep_left .down hkd rfl
      have hL1 : cntL M (j + 1) (blank n) = k := by
        rw [cntL_last hc, isL_left hkd]; omega
      have hjJ : j + 1 ≤ J := by
        by_cases h : j + 1 ≤ J
        · exact h
        · have := cntL_mono M (show J ≤ j + 1 by omega) (blank n)
          omega
      obtain ⟨t', hx, hb⟩ :=
        inner (J - (j + 1)) (j + 1) w (a + 1) r t0 (by omega) hc1 hL1 (by omega) hr
      exact ⟨t', hx, hb⟩

/-- The returns still to come before the walk reaches step `J`. -/
theorem bst_chain {M : TM 1 n} {J : Nat} (hJ : crun M .up .down J (blank n) 0 ≠ none)
    {o : Bool} (hend : ∀ y, BSt M (cntL M J (blank n)) y → SemFin M 0 o y) :
    ∀ (d k : Nat) (x : List (Fin n)), k + d = cntL M J (blank n) → BSt M k x →
      SemFin M d o x := by
  intro d
  induction d with
  | zero =>
    intro k x hk hx
    rw [Nat.add_zero] at hk
    subst hk
    exact hend x hx
  | succ d ih =>
    intro k x hk hx
    obtain ⟨x', hex, hx'⟩ := bst_ret hJ k (by omega) x hx
    exact ⟨x', hex, ih (k + 1) x' (by omega) hx'⟩

/-- A state of the blank half-tape, read as a cell in the middle of its walk. -/
theorem bst_form {M : TM 1 n} {K : Nat} {y : List (Fin n)} (hy : BSt M K y) :
    ∃ (i : Nat) (s : Fin n) (a r : Nat) (t : List (Fin n)),
      crun M .up .down i (blank n) 0 = some (s, a) ∧ cntL M i (blank n) = K ∧
      a + r = K ∧ BSt M r t ∧ ∀ C, entR C y = entR C (s :: t) := by
  cases hy with
  | zero => exact ⟨0, blank n, 0, 0, [], rfl, rfl, rfl, BSt.zero, fun _ => rfl⟩
  | @ret j _ r a s w t hc hkd har hk hr =>
    refine ⟨j + 1, w, a + 1, r, t, ?_, ?_, by omega, hr, fun _ => rfl⟩
    · rw [crun_last hc]; exact cstep_left .down hkd rfl
    · rw [cntL_last hc, isL_left hkd]; omega

/-- After the walk's last left move before step `J`, only right moves remain,
    each into a half-tape that hands the head back. -/
theorem bst_walk {M : TM 1 n} {J : Nat} {sJ : Fin n} {aJ : Nat}
    (hJ : crun M .up .down J (blank n) 0 = some (sJ, aJ)) :
    ∀ (d i : Nat) (s : Fin n) (a r : Nat) (t : List (Fin n)), i + d = J →
      crun M .up .down i (blank n) 0 = some (s, a) →
      cntL M i (blank n) = cntL M J (blank n) → a + r = cntL M J (blank n) → BSt M r t →
      ∃ r' t', Pre M (s :: t) (sJ :: t') ∧ aJ + r' = cntL M J (blank n) ∧ BSt M r' t' := by
  have hJ' : crun M .up .down J (blank n) 0 ≠ none := by rw [hJ]; simp
  intro d
  induction d with
  | zero =>
    intro i s a r t hi hc hL har hr
    rw [Nat.add_zero] at hi
    subst hi
    rw [hJ] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨r, t, Pre.refl M _, har, hr⟩
  | succ d ih =>
    intro i s a r t hi hc hL har hr
    obtain ⟨s1, a1, hc1⟩ := crun_alive hJ' (j := i + 1) (by omega)
    have hstep := hc1
    rw [crun_last hc] at hstep
    have hmono := cntL_mono M (show i + 1 ≤ J by omega) (blank n)
    rcases cstep_some hstep with ⟨hkd, he⟩ | ⟨hkd, he⟩
    · rw [cntL_last hc, isL_left hkd] at hmono
      exact absurd hmono (by omega)
    · have ha := Eff.down_app_some he
      obtain ⟨t1, hx, hr1⟩ := bst_ret hJ' r (by omega) t hr
      have hL1 : cntL M (i + 1) (blank n) = cntL M J (blank n) := by
        rw [cntL_last hc, isL_right hkd]; omega
      obtain ⟨r', t', hpre, har', hr'⟩ :=
        ih (i + 1) s1 a1 (r + 1) t1 (by omega) hc1 hL1 (by omega) hr1
      exact ⟨r', t', (pre_of_right hkd hx).trans hpre, har', hr'⟩

/-- **The blank half-tape answers as `blankResp` says.** -/
theorem blankResp_sem (M : TM 1 n) : Sem M [] (blankResp M) := by
  cases hd : cdie M .up .down (fuel n 0) (blank n) 0 with
  | none =>
    have hal : Alive M .up .down (blank n) 0 := crun_forever M _ _ _ 0 (cdie_none hd)
    simp only [blankResp, hd]
    refine ⟨fun x => ∃ k, BSt M k x, ⟨0, BSt.zero⟩, ?_⟩
    rintro x ⟨k, hx⟩
    obtain ⟨sJ, aJ, hJ⟩ := crun_alive (hal (2 * k + 2)) (Nat.le_refl _)
    have := crun_updown hJ
    obtain ⟨x', hex, hx'⟩ := bst_ret (hal (2 * k + 2)) k (by omega) x hx
    exact ⟨x', hex, k + 1, hx'⟩
  | some z =>
    obtain ⟨l, s', a'⟩ := z
    obtain ⟨J, hJ, hdead, hl⟩ := cdie_some hd
    have hJ' : crun M .up .down J (blank n) 0 ≠ none := by rw [hJ]; simp
    -- Once the walk has made its last left move, entering the half-tape leads
    -- to the cell on the symbol the walk dies on.
    have hwalk : ∀ y, BSt M (cntL M J (blank n)) y → ∃ r' t',
        (∀ C, ∃ k, run M k (entR C y) = entR C (s' :: t')) ∧
        a' + r' = cntL M J (blank n) ∧ BSt M r' t' := by
      intro y hy
      obtain ⟨i, s, a, r, t, hc, hL, har, hr, hent⟩ := bst_form hy
      have hiJ : i ≤ J := by
        by_cases h : i ≤ J
        · exact h
        · have h1 : crun M .up .down (J + 1) (blank n) 0 = none := by
            rw [crun_last hJ]; exact hdead
          have h2 := crun_add_none h1 (i - (J + 1))
          rw [Nat.add_sub_cancel' (by omega), hc] at h2
          exact absurd h2 (by simp)
      obtain ⟨r', t', hpre, har', hr'⟩ :=
        bst_walk hJ (J - i) i s a r t (by omega) hc hL har hr
      exact ⟨r', t', fun C => by rw [hent C]; exact hpre C, har', hr'⟩
    simp only [blankResp, hd]
    show SemFin M l _ []
    rw [← hl]
    refine bst_chain hJ' ?_ (cntL M J (blank n)) 0 [] (by omega) BSt.zero
    intro y hy
    cases hk : kind M s' with
    | none =>
      show HaltR M y
      intro C
      obtain ⟨r', t', hpre, -, -⟩ := hwalk y hy
      obtain ⟨k, hk'⟩ := hpre C
      exact (halts_run_iff M k _).mp (hk' ▸ haltR_of_halt hk t' C)
    | some wd =>
      obtain ⟨w, d⟩ := wd
      cases d with
      | L => exact absurd (cstep_left .down hk (a' := a' + 1) rfl) (by rw [hdead]; simp)
      | R =>
        have ha' : a' = 0 := by
          cases he : Eff.down.app a' with
          | none => exact Eff.down_app_none he
          | some b => exact absurd (cstep_right .up hk he) (by rw [hdead]; simp)
        show DivR M y
        intro C
        refine not_halts_of_progress M
          (fun c => ∃ C y, BSt M (cntL M J (blank n)) y ∧ c = entR C y) ?_ ?_ _
          ⟨C, y, hy, rfl⟩
        · rintro c ⟨C, y, -, rfl⟩
          rfl
        · rintro c ⟨C, y, hy, rfl⟩
          obtain ⟨r', t', hpre, har', hr'⟩ := hwalk y hy
          obtain ⟨k, hk'⟩ := hpre C
          have hr'' : r' = cntL M J (blank n) := by omega
          subst hr''
          refine ⟨k, w :: C, t', hr', ?_⟩
          rw [run_add, hk']
          exact step_right M hk C t'

/-- **Every right half-tape answers as `resp` says.** -/
theorem resp_sem (M : TM 1 n) : ∀ r, Sem M r (resp M r)
  | [] => blankResp_sem M
  | _ :: t => cellResp_sem (resp_sem M t)

/-! ## The two sides in turn -/

omit [NeZero n] in
theorem map_reflect_inj {c c' : Config 1 n}
    (h : c.map id Tape.reflect = c'.map id Tape.reflect) : c = c' := by
  have hh : ∀ c : Config 1 n, (c.map id Tape.reflect).map id Tape.reflect = c := by
    intro c; cases c <;> rfl
  have := congrArg (Config.map id Tape.reflect) h
  rwa [hh, hh] at this

/-- What the mirrored machine's right half-tape does, the machine's left one does. -/
theorem excL_of_reflect {M : TM 1 n} {C C' : List (Fin n)} (h : ExcR M.reflect C C')
    (r : List (Fin n)) : ∃ k, run M (k + 1) (entL C r) = entR C' r := by
  obtain ⟨k, hk⟩ := h r
  refine ⟨k, map_reflect_inj ?_⟩
  rw [← run_reflect]
  exact hk

theorem halts_entL_iff (M : TM 1 n) (C r : List (Fin n)) :
    Halts M (entL C r) ↔ Halts M.reflect (entR r C) :=
  (haltsFrom_reflect M q0 ⟨C.tail, C.headD (blank n), r⟩).symm

theorem halts_of_run_eq {M : TM 1 n} {k : Nat} {c c' : Config 1 n} (h : run M k c = c') :
    Halts M c ↔ Halts M c' := by
  rw [← h]
  exact (halts_run_iff M k c).symm

theorem halts_iff_of_semFin_zero {M : TM 1 n} {o : Bool} {r : List (Fin n)}
    (h : SemFin M 0 o r) (C : List (Fin n)) : Halts M (entR C r) ↔ o = true := by
  cases o with
  | true => exact iff_of_true (h C) rfl
  | false => exact iff_of_false (h C) (by simp)

/-- The right side keeps the head after `k` returns. -/
theorem first_fin {M : TM 1 n} :
    ∀ (k : Nat) {o : Bool} {A C : List (Fin n)} {ρC : Resp}, SemFin M k o A →
      Sem M.reflect C ρC → (Halts M (entR C A) ↔ first (.fin k o) ρC = true) := by
  intro k
  induction k with
  | zero =>
    intro o A C ρC hA _
    have : first (.fin 0 o) ρC = o := by cases ρC <;> simp [first]
    rw [this]
    exact halts_iff_of_semFin_zero hA C
  | succ k ih =>
    intro o A C ρC hA hC
    obtain ⟨A', hx, hA'⟩ := hA
    obtain ⟨j, hj⟩ := hx C
    rw [halts_of_run_eq hj]
    cases ρC with
    | inf =>
      obtain ⟨C', hxC, hC'⟩ := Forever.next hC
      obtain ⟨j', hj'⟩ := excL_of_reflect hxC A'
      rw [halts_of_run_eq hj']
      exact ih hA' (ρC := .inf) hC'
    | fin k' o' =>
      cases k' with
      | zero =>
        rw [halts_entL_iff, halts_iff_of_semFin_zero hC A']
        simp [first]
      | succ k' =>
        obtain ⟨C', hxC, hC'⟩ := hC
        obtain ⟨j', hj'⟩ := excL_of_reflect hxC A'
        rw [halts_of_run_eq hj', ih hA' (ρC := .fin k' o') hC']
        simp [first]

/-- The right side always hands the head back and the left keeps it after `k` returns. -/
theorem first_inf_fin {M : TM 1 n} :
    ∀ (k : Nat) {o : Bool} {A C : List (Fin n)}, Forever M A → SemFin M.reflect k o C →
      (Halts M (entR C A) ↔ o = true) := by
  intro k
  induction k with
  | zero =>
    intro o A C hA hC
    obtain ⟨A', hx, -⟩ := hA.next
    obtain ⟨j, hj⟩ := hx C
    rw [halts_of_run_eq hj, halts_entL_iff]
    exact halts_iff_of_semFin_zero hC A'
  | succ k ih =>
    intro o A C hA hC
    obtain ⟨A', hx, hA'⟩ := hA.next
    obtain ⟨j, hj⟩ := hx C
    obtain ⟨C', hxC, hC'⟩ := hC
    obtain ⟨j', hj'⟩ := excL_of_reflect hxC A'
    rw [halts_of_run_eq hj, halts_of_run_eq hj']
    exact ih hA' hC'

/-- Both sides always hand the head back. -/
theorem not_halts_inf_inf {M : TM 1 n} {A C : List (Fin n)} (hA : Forever M A)
    (hC : Forever M.reflect C) : ¬ Halts M (entR C A) := by
  refine not_halts_of_progress M
    (fun c => ∃ A C, Forever M A ∧ Forever M.reflect C ∧ c = entR C A) ?_ ?_ _
    ⟨A, C, hA, hC, rfl⟩
  · rintro c ⟨A, C, -, -, rfl⟩
    rfl
  · rintro c ⟨A, C, hA, hC, rfl⟩
    obtain ⟨A', hx, hA'⟩ := hA.next
    obtain ⟨j, hj⟩ := hx C
    obtain ⟨C', hxC, hC'⟩ := hC.next
    obtain ⟨j', hj'⟩ := excL_of_reflect hxC A'
    refine ⟨j + 1 + j', A', C', hA', hC', ?_⟩
    show run M ((j + 1) + (j' + 1)) (entR C A) = _
    rw [run_add, hj, hj']

/-- **Two half-tapes entered in turn halt exactly when `first` says so.** -/
theorem first_sem (M : TM 1 n) {A C : List (Fin n)} {ρA ρC : Resp}
    (hA : Sem M A ρA) (hC : Sem M.reflect C ρC) :
    Halts M (entR C A) ↔ first ρA ρC = true := by
  cases ρA with
  | fin k o => exact first_fin k hA hC
  | inf =>
    cases ρC with
    | fin k o => exact first_inf_fin k hA hC
    | inf => exact iff_of_false (not_halts_inf_inf hA hC) (by simp [first])

/-- **Every class `(1, n)` is decidable** (Hermann 1968). -/
theorem decidedBy : DecidedBy (decide (n := n)) := by
  intro M q t
  obtain ⟨l, h, r⟩ := t
  rw [state_eq q]
  exact (first_sem M (resp_sem M (h :: r)) (resp_sem M.reflect l)).symm

/-! ## A state that is never left

A machine with more states that has reached a state `q` from which no
transition leads to another state is from then on the one-state machine
`restrict M q`. This is the form in which a case analysis of a larger class
uses the theorem. -/

/-- The one-state machine that does what `M` does in state `q`. -/
def restrict {m : Nat} (M : TM m n) (q : Fin m) : TM 1 n where
  trans _ s :=
    match M.trans q s with
    | .halt => .halt
    | .step w d _ => .step w d q0

theorem haltsFrom_restrict {m : Nat} (M : TM m n) (q : Fin m)
    (hq : ∀ s w d q', M.trans q s = .step w d q' → q' = q) (t : Tape n) :
    HaltsFrom (restrict M q) q0 t ↔ HaltsFrom M q t := by
  have hstep : ∀ c : Config 1 n,
      step M (c.map (fun _ => q) id) = (step (restrict M q) c).map (fun _ => q) id := by
    intro c
    cases c with
    | halted t => rfl
    | running p t =>
      simp only [Config.map, step, restrict, id]
      cases h : M.trans q t.head with
      | halt => rfl
      | step w d q' => rw [hq _ _ _ _ h]
  exact (halts_semiconj (restrict M q) M _ hstep (Config.isHalted_map _ _) (.running q0 t)).symm

/-- **A state that is never left is decided by the one-state decider.** -/
theorem decide_restrict {m : Nat} (M : TM m n) (q : Fin m)
    (hq : ∀ s w d q', M.trans q s = .step w d q' → q' = q) (t : Tape n) :
    decide (restrict M q) q0 t = true ↔ HaltsFrom M q t :=
  (decidedBy (restrict M q) q0 t).trans (haltsFrom_restrict M q hq t)

end Semantics

end OneState
end Utmost
