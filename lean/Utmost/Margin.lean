import Utmost.Fenced

/-!
# Machines whose margins hold finitely many words

This file decides halting for the machines of section 10 of
`decidability/targets/4x2-structure.md` (case B7, `Margin`), for any number
of states and symbols. `Utmost/Fenced.lean` is the case in which the only
word is the empty one.

**The setting.** A tape is given on finitely many cells, `h` of them from
`lo` on, the head among them. The cells beyond on one side are a *margin* and
what they hold, read outward, a *word*. The head steps onto the right margin
only by a move right, so in a state some move right leads to (`entryB`). From
then until it steps back the head stays out there, so what happens depends
only on that state and the word: a *visit*. It is followed on a zipper
(`vstep`, `vrun`), and `Rep P c q t` says that a configuration `c` of the
machine holds the zipper `t` on the cells from `P` outward; `rep_step` is
that the two then take the same step.

**The condition** (`Closed M K D ws`, boolean `checkB`). A list of words `ws`
with the empty word in it, each at most `D` cells long, such that the visit of
each word in each entering state (`okB`)

- halts within `K` steps, or
- steps back within `K` steps and leaves a word of `ws`, up to blanks at its
  end, or
- carries a certificate `loopB M a b k` that it never ends.

**The certificate.** After `a` steps the visit is still out there. Keep of
its zipper the `k` cells behind the head, the head and the cells beyond.
From that, `b ≥ 1` more steps do not go behind the `k` cells and end in the
same state on a zipper that has the same head, the same cells beyond, and
the same `k` cells behind (`extB`); it may have more behind those. `Rep` is
relative to a cell, so the configuration then holds the zipper it held `b`
steps before, from a cell at least as far out (`rep_ext`), and the stretch
is repeated for ever (`never_of_loop`). This one rule covers the two of the
note: a configuration that repeats, and a repeat shifted outward on cells not
visited before.

**The argument.** Call a time *good* when the head is on the cells given and
each margin holds a word of its list (`Good`). Time `0` is good. From a good
time that is not the last, the next step stays on the cells, which is a good
time again, or it begins a visit to a word of the list; then the run halts
within `K` more steps or is back within `K` steps, at a good time (`visit`,
`progress`). At a good time every cell further than `D` from the cells given
is blank, so the configuration is one of `m · h' · n ^ h'`, `h' = h + 2 D`,
and a run that halts is never in the same configuration twice. So it takes
fewer than `(K + 1) · (m · h' · n ^ h' + 1)` steps (`time_lt_of_good`), and
the decider runs the machine that long.

**The test** (`test W D K`). `find` looks for the lists and the certificates
and nothing about it is proved; `checkB` checks what it found on both sides,
and only that is proved to mean anything (`closed_of_check`). `find` is the
search of `examples/structure.rs` step for step, with its bounds: at most `W`
words of at most `D` cells, every visit resolved within `K` steps. The family
with the tool's bounds is `family` (`W = 64`, `D = 32`, `K = 4096`).

**Against the hand argument.** No step of section 10 failed. The statement
here differs from it in these places.

- The hand statement is for any machine whose sets of words are finite. The
  theorem is for a machine with lists that pass `checkB`, so with a bound on
  every visit that ends and a certificate for every visit that does not. A
  machine with finite sets and a visit that never ends for a reason
  `loopB` does not see is in the hand family and not in this one.
- The hand bound is `m · (L + 2 D) · n ^ (L + 2 D)` steps with `D` a bound on
  how far out a visit goes. Here `D` bounds the length of the words only and
  the bound is `K + 1` times larger: good times are counted, not all times,
  and nothing is said of where the head is during a visit.
- "Depends only on the state and the word" is `Rep` and `rep_step`. The
  cells given are fixed by the tape at time `0` (the head and the two lists of
  the zipper, which may end in blanks) and do not change during the run, so
  the question of a margin that begins elsewhere later does not arise.
- Words are compared up to blanks at their end (`eqPad`) and not cut.

**The same machines as `examples/structure.rs`.** `find` reports "never" at
the step the tool does, with `a`, `b`, `k` read off the earlier moment the
tool compares with: its time, the time since, and how far behind the head
the run has been since. That `checkB` then passes is argued and not proved,
and nothing in the theorem rests on it. The two tests were compared on each
side separately (`decidability/open4x2/MarginFlags.lean`,
`examples/margin_flags.rs`) on every orbit of `(3, 2)` (153,929, of which
143,041 pass on both sides) and on 130,000 random tables of `(4, 2)`,
`(3, 3)`, `(5, 2)` and `(2, 4)`, with no difference.
-/

namespace Utmost

namespace Margin

open PConf

variable {m n : Nat} [NeZero n]

/-! ## Lists read with blanks beyond their end -/

theorem headD_eq_getD {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

theorem getD_tail {α : Type} (l : List α) (d : α) (i : Nat) :
    l.tail.getD i d = l.getD (i + 1) d := by
  cases l with
  | nil => rw [List.tail_nil, List.getD_nil, List.getD_nil]
  | cons a l => rw [List.tail_cons, List.getD_cons_succ]

theorem getD_take {α : Type} (d : α) :
    ∀ (l : List α) (k i : Nat), i < k → (l.take k).getD i d = l.getD i d
  | [], k, i, _ => by rw [List.take_nil]
  | _ :: _, 0, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _ + 1, 0, _ => rfl
  | a :: l, k + 1, i + 1, h => by
    rw [List.take_succ_cons, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_take d l k i (by omega)

/-- Equal up to blanks at the end. -/
def eqPad : List (Fin n) → List (Fin n) → Bool
  | [], ys => ys.all fun y => decide (y = blank n)
  | x :: xs, [] => decide (x = blank n) && eqPad xs []
  | x :: xs, y :: ys => decide (x = y) && eqPad xs ys

theorem getD_of_all_blank : ∀ (ys : List (Fin n)) (i : Nat),
    (ys.all fun y => decide (y = blank n)) = true → ys.getD i (blank n) = blank n
  | [], _, _ => List.getD_nil
  | y :: ys, 0, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    exact of_decide_eq_true h.1
  | y :: ys, i + 1, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.getD_cons_succ]
    exact getD_of_all_blank ys i h.2

/-- Lists equal up to blanks at the end hold the same symbol at every place. -/
theorem getD_of_eqPad : ∀ (xs ys : List (Fin n)), eqPad xs ys = true →
    ∀ i, xs.getD i (blank n) = ys.getD i (blank n)
  | [], ys, h, i => by
    rw [List.getD_nil]
    exact (getD_of_all_blank ys i h).symm
  | x :: xs, [], h, i => by
    have h' : (decide (x = blank n) && eqPad xs []) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero =>
      rw [List.getD_cons_zero, List.getD_nil]
      exact of_decide_eq_true h'.1
    | succ i =>
      rw [List.getD_cons_succ, List.getD_nil]
      have := getD_of_eqPad xs [] h'.2 i
      rw [List.getD_nil] at this
      exact this
  | x :: xs, y :: ys, h, i => by
    have h' : (decide (x = y) && eqPad xs ys) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero =>
      rw [List.getD_cons_zero, List.getD_cons_zero]
      exact of_decide_eq_true h'.1
    | succ i =>
      rw [List.getD_cons_succ, List.getD_cons_succ]
      exact getD_of_eqPad xs ys h'.2 i

/-! ## A visit, followed on a zipper

The cells from some cell `P` outward are kept as a zipper: `left` holds the
cells between `P` and the head, nearest first. A move left with `left` empty
is the step back onto the cell before `P`. -/

/-- How a stretch of a visit ends. -/
inductive Out (m n : Nat) where
  /-- On a halting instruction. -/
  | halt
  /-- By the step back, into state `r`, leaving the word `w`. -/
  | back (r : Fin m) (w : List (Fin n))
  /-- Still out there, in state `q` on the zipper `t`. -/
  | more (q : Fin m) (t : Tape n)

/-- One step of a visit. -/
def vstep (M : TM m n) (q : Fin m) (t : Tape n) : Out m n :=
  match M.trans q t.head with
  | .halt => .halt
  | .step w d q' =>
    match d with
    | .R => .more q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩
    | .L =>
      match t.left with
      | [] => .back q' (w :: t.right)
      | l :: ls => .more q' ⟨ls, l, w :: t.right⟩

/-- Up to `k` steps of a visit. -/
def vrun (M : TM m n) : Nat → Fin m → Tape n → Out m n
  | 0, q, t => .more q t
  | k + 1, q, t =>
    match vstep M q t with
    | .more q' t' => vrun M k q' t'
    | .halt => .halt
    | .back r w => .back r w

theorem vstep_halt {M : TM m n} {q : Fin m} {t : Tape n} (h : M.trans q t.head = .halt) :
    vstep M q t = .halt := by
  simp only [vstep, h]

theorem vstep_R {M : TM m n} {q q' : Fin m} {t : Tape n} {w : Fin n}
    (h : M.trans q t.head = .step w .R q') :
    vstep M q t = .more q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ := by
  simp only [vstep, h]

theorem vstep_L_nil {M : TM m n} {q q' : Fin m} {t : Tape n} {w : Fin n}
    (h : M.trans q t.head = .step w .L q') (hl : t.left = []) :
    vstep M q t = .back q' (w :: t.right) := by
  simp only [vstep, h, hl]

theorem vstep_L_cons {M : TM m n} {q q' : Fin m} {t : Tape n} {w l : Fin n} {ls : List (Fin n)}
    (h : M.trans q t.head = .step w .L q') (hl : t.left = l :: ls) :
    vstep M q t = .more q' ⟨ls, l, w :: t.right⟩ := by
  simp only [vstep, h, hl]

/-- The configuration `c` is in state `q` with its head `t.left.length` cells
    beyond `P`, and holds the zipper `t` on the cells from `P` outward. -/
structure Rep (P : Int) (c : PConf m n) (q : Fin m) (t : Tape n) : Prop where
  q : c.q = q
  p : c.p = P + t.left.length
  head : c.f c.p = t.head
  left : ∀ i : Nat, i < t.left.length → c.f (c.p - 1 - i) = t.left.getD i (blank n)
  right : ∀ i : Nat, c.f (c.p + 1 + i) = t.right.getD i (blank n)

/-- What one step of the zipper says of the run. -/
theorem rep_step {M : TM m n} {P : Int} {c : PConf m n} {q : Fin m} {t : Tape n}
    (h : Rep P c q t) :
    match vstep M q t with
    | .halt => halting M c
    | .more q' t' => ¬ halting M c ∧ Rep P (next M c) q' t'
    | .back r w => ¬ halting M c ∧ (next M c).q = r ∧ (next M c).p = P - 1 ∧
        ∀ i : Nat, (next M c).f (P + i) = w.getD i (blank n) := by
  cases hM : M.trans q t.head with
  | halt =>
    rw [vstep_halt hM]
    show M.trans c.q (c.f c.p) = .halt
    rw [h.q, h.head]
    exact hM
  | step w d q' =>
    have hM' : M.trans c.q (c.f c.p) = .step w d q' := by rw [h.q, h.head]; exact hM
    have hnh : ¬ halting M c := fun hh => by
      have : M.trans c.q (c.f c.p) = .halt := hh
      rw [hM'] at this
      exact nomatch this
    have hpn : (next M c).p = c.p + d.delta := next_p_of_step hM'
    have hself : (next M c).f c.p = w := next_f_self_of_step hM'
    have hp := h.p
    cases d with
    | R =>
      have hd : Dir.R.delta = 1 := rfl
      rw [vstep_R hM]
      refine ⟨hnh, next_q_of_step hM', ?_, ?_, ?_, ?_⟩
      · show (next M c).p = P + ((w :: t.left).length : Nat)
        rw [List.length_cons]
        omega
      · show (next M c).f (next M c).p = t.right.headD (blank n)
        rw [hpn, hd, next_f_of_ne M c (by omega), headD_eq_getD]
        have h0 := h.right 0
        have e : c.p + 1 + ((0 : Nat) : Int) = c.p + 1 := by omega
        rw [e] at h0
        exact h0
      · intro i hi
        show (next M c).f ((next M c).p - 1 - i) = (w :: t.left).getD i (blank n)
        cases i with
        | zero =>
          have e : (next M c).p - 1 - ((0 : Nat) : Int) = c.p := by omega
          rw [e, hself, List.getD_cons_zero]
        | succ i =>
          have e : (next M c).p - 1 - ((i + 1 : Nat) : Int) = c.p - 1 - (i : Int) := by omega
          rw [e, next_f_of_ne M c (by omega), List.getD_cons_succ]
          exact h.left i (by rw [List.length_cons] at hi; omega)
      · intro i
        show (next M c).f ((next M c).p + 1 + i) = t.right.tail.getD i (blank n)
        have e : (next M c).p + 1 + (i : Int) = c.p + 1 + ((i + 1 : Nat) : Int) := by omega
        rw [e, next_f_of_ne M c (by omega), getD_tail]
        exact h.right (i + 1)
    | L =>
      have hd : Dir.L.delta = -1 := rfl
      have hright : ∀ i : Nat, (next M c).f (c.p + i) = (w :: t.right).getD i (blank n) := by
        intro i
        cases i with
        | zero =>
          have e : c.p + ((0 : Nat) : Int) = c.p := by omega
          rw [e, hself, List.getD_cons_zero]
        | succ i =>
          have e : c.p + ((i + 1 : Nat) : Int) = c.p + 1 + (i : Int) := by omega
          rw [e, next_f_of_ne M c (by omega), List.getD_cons_succ]
          exact h.right i
      cases hl : t.left with
      | nil =>
        rw [vstep_L_nil hM hl]
        rw [hl] at hp
        have hP : c.p = P := by rw [hp]; show P + ((0 : Nat) : Int) = P; omega
        refine ⟨hnh, next_q_of_step hM', by omega, ?_⟩
        intro i
        rw [← hP]
        exact hright i
      | cons l ls =>
        rw [vstep_L_cons hM hl]
        have hleft := h.left
        rw [hl] at hp hleft
        rw [List.length_cons] at hp hleft
        refine ⟨hnh, next_q_of_step hM', ?_, ?_, ?_, ?_⟩
        · show (next M c).p = P + (ls.length : Nat)
          omega
        · show (next M c).f (next M c).p = l
          have e : (next M c).p = c.p - 1 - ((0 : Nat) : Int) := by omega
          rw [e, next_f_of_ne M c (by omega), hleft 0 (by omega), List.getD_cons_zero]
        · intro i hi
          show (next M c).f ((next M c).p - 1 - i) = ls.getD i (blank n)
          have hi' : i < ls.length := hi
          have e : (next M c).p - 1 - (i : Int) = c.p - 1 - ((i + 1 : Nat) : Int) := by omega
          rw [e, next_f_of_ne M c (by omega), hleft (i + 1) (by omega), List.getD_cons_succ]
        · intro i
          show (next M c).f ((next M c).p + 1 + i) = (w :: t.right).getD i (blank n)
          have e : (next M c).p + 1 + (i : Int) = c.p + (i : Int) := by omega
          rw [e]
          exact hright i

theorem rep_halt {M : TM m n} {P : Int} {c : PConf m n} {q : Fin m} {t : Tape n}
    (h : Rep P c q t) (hv : vstep M q t = .halt) : halting M c := by
  have hs := rep_step (M := M) h
  rw [hv] at hs
  exact hs

theorem rep_more {M : TM m n} {P : Int} {c : PConf m n} {q q' : Fin m} {t t' : Tape n}
    (h : Rep P c q t) (hv : vstep M q t = .more q' t') :
    ¬ halting M c ∧ Rep P (next M c) q' t' := by
  have hs := rep_step (M := M) h
  rw [hv] at hs
  exact hs

theorem rep_back {M : TM m n} {P : Int} {c : PConf m n} {q r : Fin m} {t : Tape n}
    {w : List (Fin n)} (h : Rep P c q t) (hv : vstep M q t = .back r w) :
    ¬ halting M c ∧ (next M c).q = r ∧ (next M c).p = P - 1 ∧
      ∀ i : Nat, (next M c).f (P + i) = w.getD i (blank n) := by
  have hs := rep_step (M := M) h
  rw [hv] at hs
  exact hs

theorem vrun_succ_more {M : TM m n} {k : Nat} {q q' : Fin m} {t t' : Tape n}
    (h : vstep M q t = .more q' t') : vrun M (k + 1) q t = vrun M k q' t' := by
  simp only [vrun, h]

theorem vrun_succ_halt {M : TM m n} {k : Nat} {q : Fin m} {t : Tape n}
    (h : vstep M q t = .halt) : vrun M (k + 1) q t = .halt := by
  simp only [vrun, h]

theorem vrun_succ_back {M : TM m n} {k : Nat} {q r : Fin m} {t : Tape n} {w : List (Fin n)}
    (h : vstep M q t = .back r w) : vrun M (k + 1) q t = .back r w := by
  simp only [vrun, h]

/-- A stretch that is still out there: the run has not halted and is where
    the zipper is. -/
theorem run_more {M : TM m n} {P : Int} :
    ∀ (k : Nat) (c : PConf m n) (q : Fin m) (t : Tape n), Rep P c q t →
      ∀ (q' : Fin m) (t' : Tape n), vrun M k q t = .more q' t' →
        (∀ i, i < k → ¬ halting M (iter M i c)) ∧ Rep P (iter M k c) q' t'
  | 0, c, q, t, h, q', t', hr => by
    have e : Out.more q t = Out.more q' t' := hr
    injection e with e1 e2
    subst e1
    subst e2
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | k + 1, c, q, t, h, q', t', hr => by
    cases hv : vstep M q t with
    | halt =>
      rw [vrun_succ_halt hv] at hr
      exact nomatch hr
    | back r w =>
      rw [vrun_succ_back hv] at hr
      exact nomatch hr
    | more q1 t1 =>
      have hs := rep_more h hv
      rw [vrun_succ_more hv] at hr
      obtain ⟨h1, h2⟩ := run_more k (next M c) q1 t1 hs.2 q' t' hr
      refine ⟨?_, by rw [iter_succ']; exact h2⟩
      intro i hi
      cases i with
      | zero => exact hs.1
      | succ i =>
        rw [iter_succ']
        exact h1 i (by omega)

/-- A stretch that ends on a halting instruction: the run halts within it. -/
theorem run_halt {M : TM m n} {P : Int} :
    ∀ (k : Nat) (c : PConf m n) (q : Fin m) (t : Tape n), Rep P c q t →
      vrun M k q t = .halt → ∃ j, j < k ∧ halting M (iter M j c)
  | 0, _, _, _, _, hr => nomatch hr
  | k + 1, c, q, t, h, hr => by
    cases hv : vstep M q t with
    | halt => exact ⟨0, Nat.succ_pos k, rep_halt h hv⟩
    | back r w =>
      rw [vrun_succ_back hv] at hr
      exact nomatch hr
    | more q1 t1 =>
      have hs := rep_more h hv
      rw [vrun_succ_more hv] at hr
      obtain ⟨j, hj, hh⟩ := run_halt k (next M c) q1 t1 hs.2 hr
      exact ⟨j + 1, by omega, by rw [iter_succ']; exact hh⟩

/-- A stretch that ends with the step back: the run takes that step within
    it, without halting before; it is then on the cell before `P` in state
    `r`, the cells from `P` outward hold `w`, and the cells before `P` are as
    they were. -/
theorem run_back {M : TM m n} {P : Int} :
    ∀ (k : Nat) (c : PConf m n) (q : Fin m) (t : Tape n), Rep P c q t →
      ∀ (r : Fin m) (w : List (Fin n)), vrun M k q t = .back r w →
        ∃ j, j < k ∧ (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧ (iter M (j + 1) c).q = r ∧
          (iter M (j + 1) c).p = P - 1 ∧
          (∀ i : Nat, (iter M (j + 1) c).f (P + i) = w.getD i (blank n)) ∧
          ∀ x, x < P → (iter M (j + 1) c).f x = c.f x
  | 0, _, _, _, _, _, _, hr => nomatch hr
  | k + 1, c, q, t, h, r, w, hr => by
    have hp := h.p
    cases hv : vstep M q t with
    | halt =>
      rw [vrun_succ_halt hv] at hr
      exact nomatch hr
    | back r1 w1 =>
      rw [vrun_succ_back hv] at hr
      injection hr with e1 e2
      subst e1
      subst e2
      obtain ⟨h1, h2, h3, h4⟩ := rep_back h hv
      refine ⟨0, Nat.succ_pos k, ?_, h2, h3, h4, fun x hx => next_f_of_ne M c (by omega)⟩
      intro i hi
      have e : i = 0 := by omega
      rw [e]
      exact h1
    | more q1 t1 =>
      have hs := rep_more h hv
      rw [vrun_succ_more hv] at hr
      obtain ⟨j, hj, h1, h2, h3, h4, h5⟩ := run_back k (next M c) q1 t1 hs.2 r w hr
      refine ⟨j + 1, by omega, ?_, by rw [iter_succ']; exact h2, by rw [iter_succ']; exact h3,
        fun i => by rw [iter_succ']; exact h4 i, fun x hx => by
          rw [iter_succ', h5 x hx]
          exact next_f_of_ne M c (by omega)⟩
      intro i hi
      cases i with
      | zero => exact hs.1
      | succ i =>
        rw [iter_succ']
        exact h1 i (by omega)

/-! ## Visits that never end

A stretch of a visit that brings the zipper back to what it was, or to the
same thing further out, is repeated for ever. -/

/-- `t'` is `t` further out: the same symbol under the head, the same cells
    beyond it, and behind it the cells of `t` first. -/
def extB (t t' : Tape n) : Bool :=
  decide (t'.head = t.head) && decide (t'.left.take t.left.length = t.left) &&
    eqPad t'.right t.right

/-- A configuration that holds a zipper holds every zipper that one is
    further out than, from a later cell. -/
theorem rep_ext {P : Int} {c : PConf m n} {q : Fin m} {t t' : Tape n} (h : Rep P c q t')
    (he : extB t t' = true) :
    Rep (P + ((t'.left.length - t.left.length : Nat) : Int)) c q t := by
  unfold extB at he
  rw [Bool.and_eq_true, Bool.and_eq_true] at he
  obtain ⟨⟨e1, e2⟩, e3⟩ := he
  have hhead : t'.head = t.head := of_decide_eq_true e1
  have htake : t'.left.take t.left.length = t.left := of_decide_eq_true e2
  have hlen : t.left.length ≤ t'.left.length := by
    have := congrArg List.length htake
    rw [List.length_take] at this
    omega
  have hp := h.p
  refine ⟨h.q, by omega, h.head.trans hhead, ?_, ?_⟩
  · intro i hi
    rw [h.left i (by omega), ← getD_take (blank n) t'.left t.left.length i hi, htake]
  · intro i
    rw [h.right i]
    exact getD_of_eqPad _ _ e3 i

/-- A configuration that holds a zipper holds its part from any later cell. -/
theorem rep_trunc {P : Int} {c : PConf m n} {q : Fin m} {t : Tape n} (h : Rep P c q t)
    (k : Nat) :
    Rep (P + ((t.left.length - (t.left.take k).length : Nat) : Int)) c q
      ⟨t.left.take k, t.head, t.right⟩ := by
  have hlen : (t.left.take k).length = min k t.left.length := List.length_take
  have hp := h.p
  refine ⟨h.q, ?_, h.head, ?_, h.right⟩
  · show c.p = P + ((t.left.length - (t.left.take k).length : Nat) : Int) +
      ((t.left.take k).length : Nat)
    omega
  · intro i hi
    have hi' : i < (t.left.take k).length := hi
    show c.f (c.p - 1 - i) = (t.left.take k).getD i (blank n)
    rw [getD_take (blank n) t.left k i (by omega)]
    exact h.left i (by omega)

/-- A stretch of at least one step from a zipper to the same zipper further
    out: the run never halts. -/
theorem never_of_loop {M : TM m n} {q : Fin m} {t t' : Tape n} {b : Nat} (hb : 0 < b)
    (hr : vrun M b q t = .more q t') (he : extB t t' = true) :
    ∀ (j : Nat) (P : Int) (c : PConf m n), Rep P c q t → ¬ halting M (iter M j c) := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro P c h
    obtain ⟨h1, h2⟩ := run_more b c q t h q t' hr
    by_cases hj : j < b
    · exact h1 j hj
    · have e : j = (j - b) + b := by omega
      rw [e, iter_add]
      exact ih (j - b) (by omega) _ _ (rep_ext h2 he)

/-- The certificate that a visit never ends: after `a` steps, the `k` cells
    behind the head, the head and the cells beyond are, `b` steps later, the
    same or the same further out, and the head has not gone behind those `k`
    cells in between. -/
def loopB (M : TM m n) (a b k : Nat) (q : Fin m) (t : Tape n) : Bool :=
  match vrun M a q t with
  | .more q1 t1 =>
    match vrun M b q1 ⟨t1.left.take k, t1.head, t1.right⟩ with
    | .more q2 t2 =>
      decide (0 < b) && decide (q2 = q1) && extB ⟨t1.left.take k, t1.head, t1.right⟩ t2
    | .halt => false
    | .back _ _ => false
  | .halt => false
  | .back _ _ => false

/-- With the certificate, the run never halts. -/
theorem never_of_loopB {M : TM m n} {a b k : Nat} {q : Fin m} {t : Tape n} {P : Int}
    {c : PConf m n} (h : Rep P c q t) (hl : loopB M a b k q t = true) (j : Nat) :
    ¬ halting M (iter M j c) := by
  cases ha : vrun M a q t with
  | halt => simp only [loopB, ha] at hl; exact Bool.noConfusion hl
  | back r w => simp only [loopB, ha] at hl; exact Bool.noConfusion hl
  | more q1 t1 =>
    obtain ⟨h1, h2⟩ := run_more a c q t h q1 t1 ha
    cases hb : vrun M b q1 ⟨t1.left.take k, t1.head, t1.right⟩ with
    | halt => simp only [loopB, ha, hb] at hl; exact Bool.noConfusion hl
    | back r w => simp only [loopB, ha, hb] at hl; exact Bool.noConfusion hl
    | more q2 t2 =>
      have hl' : (decide (0 < b) && decide (q2 = q1) &&
          extB ⟨t1.left.take k, t1.head, t1.right⟩ t2) = true := by
        simp only [loopB, ha, hb] at hl
        exact hl
      rw [Bool.and_eq_true, Bool.and_eq_true] at hl'
      obtain ⟨⟨e1, e2⟩, e3⟩ := hl'
      have hq : q2 = q1 := of_decide_eq_true e2
      rw [hq] at hb
      by_cases hj : j < a
      · exact h1 j hj
      · have e : j = (j - a) + a := by omega
        rw [e, iter_add]
        exact never_of_loop (of_decide_eq_true e1) hb e3 (j - a) _ _ (rep_trunc h2 k)

/-! ## The words of a side -/

/-- Some move to the right leads to `p`. -/
def entryB (M : TM m n) (p : Fin m) : Bool :=
  (List.finRange m).any fun q => (List.finRange n).any fun s =>
    match M.trans q s with
    | .step _ .R p' => decide (p' = p)
    | _ => false

omit [NeZero n] in
theorem entry_of_step {M : TM m n} {q : Fin m} {s w : Fin n} {p : Fin m}
    (h : M.trans q s = .step w .R p) : entryB M p = true := by
  refine List.any_eq_true.2 ⟨q, List.mem_finRange q,
    List.any_eq_true.2 ⟨s, List.mem_finRange s, ?_⟩⟩
  show (match M.trans q s with
    | .step _ .R p' => decide (p' = p)
    | _ => false) = true
  rw [h]
  exact decide_eq_true rfl

/-- The zipper of a word, with the head on its first cell. -/
def start (w : List (Fin n)) : Tape n :=
  ⟨[], w.headD (blank n), w.tail⟩

/-- How a visit is checked: `none` by following it to its end, `some (a, b, k)`
    by the certificate `loopB M a b k`. -/
abbrev Hint := Option (Nat × Nat × Nat)

/-- The visit of the word `w` in state `q` halts within `K` steps, comes back
    within `K` steps with a word of `ws`, or never ends. -/
def okB (M : TM m n) (K : Nat) (ws : List (List (Fin n))) (h : Hint) (q : Fin m)
    (w : List (Fin n)) : Bool :=
  match h with
  | some (a, b, k) => loopB M a b k q (start w)
  | none =>
    match vrun M K q (start w) with
    | .halt => true
    | .back _ w' => ws.any fun v => eqPad v w'
    | .more _ _ => false

/-- The words `ws` have the empty word among them, are at most `D` cells
    long, and are closed under the visits that come back, all of which end
    within `K` steps when they end. -/
structure Closed (M : TM m n) (K D : Nat) (ws : List (List (Fin n))) : Prop where
  nil : [] ∈ ws
  len : ∀ w, w ∈ ws → w.length ≤ D
  ok : ∀ w, w ∈ ws → ∀ q, entryB M q = true → ∃ h, okB M K ws h q w = true

/-- A table for one side: words, each with a hint for every state. -/
abbrev Table (n : Nat) := List (List (Fin n) × List Hint)

/-- Boolean test that the words of a table are closed, with its hints. -/
def checkB (M : TM m n) (K D : Nat) (T : Table n) : Bool :=
  (T.any fun e => e.1.isEmpty) &&
    T.all fun e => decide (e.1.length ≤ D) &&
      (List.finRange m).all fun q =>
        !entryB M q || okB M K (T.map fun e => e.1) (e.2.getD q.val none) q e.1

theorem closed_of_check {M : TM m n} {K D : Nat} {T : Table n} (h : checkB M K D T = true) :
    Closed M K D (T.map fun e => e.1) := by
  unfold checkB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hall : ∀ w, w ∈ (T.map fun e => e.1) → w.length ≤ D ∧ ∀ q, entryB M q = true →
      ∃ h, okB M K (T.map fun e => e.1) h q w = true := by
    intro w hw
    obtain ⟨e, he, hew⟩ := List.mem_map.1 hw
    have h3 := List.all_eq_true.1 h2 e he
    rw [Bool.and_eq_true] at h3
    rw [← hew]
    refine ⟨of_decide_eq_true h3.1, fun q hq => ?_⟩
    have h4 := List.all_eq_true.1 h3.2 q (List.mem_finRange q)
    rw [Bool.or_eq_true] at h4
    rcases h4 with h4 | h4
    · rw [hq] at h4
      exact Bool.noConfusion h4
    · exact ⟨_, h4⟩
  refine ⟨?_, fun w hw => (hall w hw).1, fun w hw => (hall w hw).2⟩
  obtain ⟨e, he, hemp⟩ := List.any_eq_true.1 h1
  exact List.mem_map.2 ⟨e, he, List.isEmpty_iff.1 hemp⟩

/-- A halting run that has just stepped beyond, onto cells that hold a word
    of a closed set, halts within `K` steps, or within `K` steps is back on
    the cell it came from, with a word of the set beyond and the tape before
    as it was. -/
theorem visit {M : TM m n} {K D : Nat} {ws : List (List (Fin n))} (hC : Closed M K D ws)
    {c : PConf m n} {T : Nat} (hT : HaltsAt M c T) (hq : entryB M c.q = true)
    {w : List (Fin n)} (hw : w ∈ ws) (hf : ∀ i : Nat, c.f (c.p + i) = w.getD i (blank n)) :
    T < K ∨ ∃ r, r ≤ K ∧ r ≤ T ∧ (iter M r c).p = c.p - 1 ∧
      (∃ w', w' ∈ ws ∧ ∀ i : Nat, (iter M r c).f (c.p + i) = w'.getD i (blank n)) ∧
      ∀ x, x < c.p → (iter M r c).f x = c.f x := by
  have hrep : Rep c.p c c.q (start w) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · show c.p = c.p + ((0 : Nat) : Int)
      omega
    · show c.f c.p = w.headD (blank n)
      have h0 := hf 0
      have e : c.p + ((0 : Nat) : Int) = c.p := by omega
      rw [e] at h0
      rw [h0, headD_eq_getD]
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i
      show c.f (c.p + 1 + i) = w.tail.getD i (blank n)
      have h1 := hf (i + 1)
      have e : c.p + ((i + 1 : Nat) : Int) = c.p + 1 + (i : Int) := by omega
      rw [e] at h1
      rw [h1, getD_tail]
  obtain ⟨hint, hok⟩ := hC.ok w hw c.q hq
  cases hint with
  | some x =>
    obtain ⟨a, b, k⟩ := x
    have hl : loopB M a b k c.q (start w) = true := hok
    exact absurd hT.halt (never_of_loopB hrep hl T)
  | none =>
    cases hv : vrun M K c.q (start w) with
    | halt =>
      obtain ⟨j, hj, hh⟩ := run_halt K c c.q (start w) hrep hv
      have : T ≤ j := Nat.le_of_not_lt fun hlt => hT.before j hlt hh
      exact Or.inl (by omega)
    | more q' t' =>
      simp only [okB, hv] at hok
      exact Bool.noConfusion hok
    | back r w' =>
      have hany : (ws.any fun v => eqPad v w') = true := by
        simp only [okB, hv] at hok
        exact hok
      obtain ⟨v, hv1, hv2⟩ := List.any_eq_true.1 hany
      obtain ⟨j, hj, h1, _, h3, h4, h5⟩ := run_back K c c.q (start w) hrep r w' hv
      have hjT : j < T := Nat.lt_of_not_le fun hle => h1 T hle hT.halt
      refine Or.inr ⟨j + 1, by omega, by omega, h3, ⟨v, hv1, fun i => ?_⟩, h5⟩
      rw [h4 i]
      exact (getD_of_eqPad v w' hv2 i).symm

/-- The same on the left, for a set closed in the mirror image. -/
theorem visit_left {M : TM m n} {K D : Nat} {ws : List (List (Fin n))}
    (hC : Closed M.reflect K D ws) {c : PConf m n} {T : Nat} (hT : HaltsAt M c T)
    (hq : entryB M.reflect c.q = true) {w : List (Fin n)} (hw : w ∈ ws)
    (hf : ∀ i : Nat, c.f (c.p - i) = w.getD i (blank n)) :
    T < K ∨ ∃ r, r ≤ K ∧ r ≤ T ∧ (iter M r c).p = c.p + 1 ∧
      (∃ w', w' ∈ ws ∧ ∀ i : Nat, (iter M r c).f (c.p - i) = w'.getD i (blank n)) ∧
      ∀ x, c.p < x → (iter M r c).f x = c.f x := by
  have e2 : c.reflect.p = -c.p := rfl
  have hf' : ∀ i : Nat, c.reflect.f (c.reflect.p + i) = w.getD i (blank n) := by
    intro i
    show c.f (-(c.reflect.p + i)) = w.getD i (blank n)
    have e : -(c.reflect.p + (i : Int)) = c.p - i := by omega
    rw [e]
    exact hf i
  rcases visit hC hT.reflect hq hw hf' with h | ⟨r, h1, h2, h3, ⟨w', h4, h5⟩, h6⟩
  · exact Or.inl h
  · rw [iter_reflect] at h3 h5 h6
    have e1 : (iter M r c).reflect.p = -(iter M r c).p := rfl
    refine Or.inr ⟨r, h1, h2, by omega, ⟨w', h4, fun i => ?_⟩, fun x hx => ?_⟩
    · have h7 := h5 i
      have e : (iter M r c).reflect.f (c.reflect.p + i) = (iter M r c).f (-(c.reflect.p + i)) :=
        rfl
      have e' : -(c.reflect.p + (i : Int)) = c.p - i := by omega
      rw [e, e'] at h7
      exact h7
    · have h7 := h6 (-x) (by omega)
      have e : (iter M r c).reflect.f (-x) = (iter M r c).f (- -x) := rfl
      have e' : c.reflect.f (-x) = c.f (- -x) := rfl
      rw [e, e', Int.neg_neg] at h7
      exact h7

/-! ## Good times -/

/-- At time `s` the head is on the `h` cells from `lo` on, and the cells
    beyond them hold a word of `wR` on the right and a word of `wL` on the
    left. -/
def Good (M : TM m n) (c : PConf m n) (lo : Int) (h : Nat) (wR wL : List (List (Fin n)))
    (s : Nat) : Prop :=
  lo ≤ (iter M s c).p ∧ (iter M s c).p < lo + h ∧
    (∃ w, w ∈ wR ∧ ∀ i : Nat, (iter M s c).f (lo + h + i) = w.getD i (blank n)) ∧
    (∃ w, w ∈ wL ∧ ∀ i : Nat, (iter M s c).f (lo - 1 - i) = w.getD i (blank n))

/-- From a good time before the last, the run halts soon or has another good
    time soon. -/
theorem progress {M : TM m n} {K D : Nat} {wR wL : List (List (Fin n))}
    (hR : Closed M K D wR) (hL : Closed M.reflect K D wL) {c : PConf m n} {T : Nat}
    (hT : HaltsAt M c T) (lo : Int) (h : Nat) {s : Nat} (hs : s < T)
    (hg : Good M c lo h wR wL s) :
    T < s + 1 + K ∨ ∃ s', s < s' ∧ s' ≤ s + 1 + K ∧ s' ≤ T ∧ Good M c lo h wR wL s' := by
  obtain ⟨g1, g2, ⟨wr, hwr, g3⟩, ⟨wl, hwl, g4⟩⟩ := hg
  cases hM : M.trans (iter M s c).q ((iter M s c).f (iter M s c).p) with
  | halt => exact absurd hM (hT.before s hs)
  | step w d q' =>
    have hq : (iter M (s + 1) c).q = q' := next_q_of_step hM
    have hp : (iter M (s + 1) c).p = (iter M s c).p + d.delta := next_p_of_step hM
    have hout : ∀ x, (x < lo ∨ lo + h ≤ x) → (iter M (s + 1) c).f x = (iter M s c).f x :=
      fun x hx => next_f_of_ne M (iter M s c) (by omega)
    have g3' : ∀ i : Nat, (iter M (s + 1) c).f (lo + h + i) = wr.getD i (blank n) :=
      fun i => by rw [hout _ (Or.inr (by omega))]; exact g3 i
    have g4' : ∀ i : Nat, (iter M (s + 1) c).f (lo - 1 - i) = wl.getD i (blank n) :=
      fun i => by rw [hout _ (Or.inl (by omega))]; exact g4 i
    have hT' := hT.shift (show s + 1 ≤ T by omega)
    by_cases hin : lo ≤ (iter M (s + 1) c).p ∧ (iter M (s + 1) c).p < lo + h
    · exact Or.inr ⟨s + 1, by omega, by omega, by omega, hin.1, hin.2, ⟨wr, hwr, g3'⟩,
        ⟨wl, hwl, g4'⟩⟩
    · cases d with
      | R =>
        have hd : Dir.R.delta = 1 := rfl
        have hP : (iter M (s + 1) c).p = lo + h := by omega
        have hent : entryB M (iter M (s + 1) c).q = true := by
          rw [hq]
          exact entry_of_step hM
        rcases visit hR hT' hent hwr (fun i => by rw [hP]; exact g3' i) with
          hv | ⟨r, r1, r2, r3, ⟨w', r4, r5⟩, r6⟩
        · exact Or.inl (by omega)
        · refine Or.inr ⟨r + (s + 1), by omega, by omega, by omega, ?_⟩
          show lo ≤ (iter M (r + (s + 1)) c).p ∧ (iter M (r + (s + 1)) c).p < lo + h ∧ _ ∧ _
          rw [iter_add]
          refine ⟨by omega, by omega, ⟨w', r4, fun i => ?_⟩, ⟨wl, hwl, fun i => ?_⟩⟩
          · rw [← hP]
            exact r5 i
          · rw [r6 _ (by omega)]
            exact g4' i
      | L =>
        have hd : Dir.L.delta = -1 := rfl
        have hP : (iter M (s + 1) c).p = lo - 1 := by omega
        have hM' : M.reflect.trans (iter M s c).q ((iter M s c).f (iter M s c).p) =
            .step w .R q' := by
          show (match M.trans (iter M s c).q ((iter M s c).f (iter M s c).p) with
            | .halt => Action.halt
            | .step w d q' => Action.step w d.flip q') = _
          rw [hM]
          rfl
        have hent : entryB M.reflect (iter M (s + 1) c).q = true := by
          rw [hq]
          exact entry_of_step hM'
        rcases visit_left hL hT' hent hwl (fun i => by rw [hP]; exact g4' i) with
          hv | ⟨r, r1, r2, r3, ⟨w', r4, r5⟩, r6⟩
        · exact Or.inl (by omega)
        · refine Or.inr ⟨r + (s + 1), by omega, by omega, by omega, ?_⟩
          show lo ≤ (iter M (r + (s + 1)) c).p ∧ (iter M (r + (s + 1)) c).p < lo + h ∧ _ ∧ _
          rw [iter_add]
          refine ⟨by omega, by omega, ⟨wr, hwr, fun i => ?_⟩, ⟨w', r4, fun i => ?_⟩⟩
          · rw [r6 _ (by omega)]
            exact g3' i
          · rw [← hP]
            exact r5 i

/-! ## The time a halting run takes -/

/-- Counting good times. Time `0` is good; a good time more than `B` steps
    before `T` is followed by another within `B` steps; good times have codes
    below `N`, and no two of them up to `T` have the same code. Then
    `T < B · N + B`. -/
theorem time_lt_of_progress {T : Nat} (G : Nat → Prop) (B N : Nat) (code : Nat → Nat)
    (hB : 0 < B) (h0 : G 0)
    (hprog : ∀ s, s < T → G s → T < s + B ∨ ∃ s', s < s' ∧ s' ≤ s + B ∧ s' ≤ T ∧ G s')
    (hlt : ∀ s, G s → code s < N)
    (hne : ∀ i j, i < j → j ≤ T → G i → G j → code i ≠ code j) :
    T < B * N + B := by
  refine Classical.byContradiction fun hcon => ?_
  -- A function that takes a good time to a later one.
  have hnext : ∀ s, ∃ s', s + B ≤ T → G s → s < s' ∧ s' ≤ s + B ∧ s' ≤ T ∧ G s' := by
    intro s
    by_cases hc : s + B ≤ T ∧ G s
    · rcases hprog s (by omega) hc.2 with h1 | ⟨s', h1⟩
      · exact absurd h1 (by omega)
      · exact ⟨s', fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  obtain ⟨nx, hnx⟩ := Classical.axiomOfChoice hnext
  -- Its first `N + 1` values from `0` are good times, in order.
  have key : ∀ i, i ≤ N → G (Fenced.chain nx i) ∧ Fenced.chain nx i ≤ B * i ∧
      Fenced.chain nx i ≤ T ∧ ∀ j, j < i → Fenced.chain nx j < Fenced.chain nx i := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨h0, Nat.zero_le _, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ i ih =>
      intro hi
      obtain ⟨g, b1, b2, b3⟩ := ih (by omega)
      have e1 : B * (i + 1) = B * i + B := Nat.mul_succ _ _
      have e2 : B * (i + 1) ≤ B * N := Nat.mul_le_mul_left _ hi
      obtain ⟨c1, c2, c3, c4⟩ := hnx (Fenced.chain nx i) (by omega) g
      refine ⟨c4, ?_, c3, ?_⟩
      · show nx (Fenced.chain nx i) ≤ _
        omega
      · intro j hj
        show Fenced.chain nx j < nx (Fenced.chain nx i)
        by_cases hji : j < i
        · exact Nat.lt_trans (b3 j hji) c1
        · have e : j = i := by omega
          rw [e]
          exact c1
  -- Two of them have the same code.
  obtain ⟨i, j, hij, hj, he⟩ := exists_repeat_nat N (fun i => code (Fenced.chain nx i))
    (fun i hi => hlt _ (key i hi).1)
  have ki := key i (by omega)
  have kj := key j hj
  exact hne _ _ (kj.2.2.2 i hij) kj.2.2.1 ki.1 kj.1 he

/-- At a good time every cell more than `D` cells from the cells given is
    blank. -/
theorem good_blank {M : TM m n} {K D : Nat} {wR wL : List (List (Fin n))}
    (hR : Closed M K D wR) (hL : Closed M.reflect K D wL) {c : PConf m n} {lo : Int} {h s : Nat}
    (hg : Good M c lo h wR wL s) (x : Int) (hx : x < lo - D ∨ lo + h + D ≤ x) :
    (iter M s c).f x = blank n := by
  obtain ⟨_, _, ⟨wr, hwr, g3⟩, ⟨wl, hwl, g4⟩⟩ := hg
  have lr := hR.len wr hwr
  have ll := hL.len wl hwl
  rcases hx with hx | hx
  · have e : x = lo - 1 - (((lo - 1 - x).toNat : Nat) : Int) := by omega
    rw [e, g4]
    exact getD_of_length_le _ _ _ (by omega)
  · have e : x = lo + h + (((x - (lo + h)).toNat : Nat) : Int) := by omega
    rw [e, g3]
    exact getD_of_length_le _ _ _ (by omega)

/-- With closed sets of words on both sides, a run that halts from a good
    time `0` does so in fewer than `(K + 1) · (m · h' · n ^ h' + 1)` steps,
    where `h' = h + 2 D`. -/
theorem time_lt_of_good {M : TM m n} {K D : Nat} {wR wL : List (List (Fin n))}
    (hR : Closed M K D wR) (hL : Closed M.reflect K D wL) {c : PConf m n} {T : Nat}
    (hT : HaltsAt M c T) (lo : Int) (h : Nat) (h0 : Good M c lo h wR wL 0) :
    T < (K + 1) * (m * (h + 2 * D) * n ^ (h + 2 * D)) + (K + 1) := by
  refine time_lt_of_progress (Good M c lo h wR wL) (K + 1) _
    (fun s => Absorb.code (lo - D) (h + 2 * D) (iter M s c)) (Nat.succ_pos K) h0 ?_ ?_ ?_
  · intro s hs hg
    rcases progress hR hL hT lo h hs hg with h1 | ⟨s', h1, h2, h3, h4⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨s', h1, by omega, h3, h4⟩
  · intro s hg
    exact Absorb.code_lt _ _ _ (by have := hg.1; omega) (by have := hg.2.1; omega)
  · intro i j hij hj gi gj he
    obtain ⟨eq, ep, ef⟩ := Absorb.code_inj (lo - D) (h + 2 * D) _ _
      (by have := gi.1; omega) (by have := gi.2.1; omega)
      (by have := gj.1; omega) (by have := gj.2.1; omega) he
    refine hT.no_repeat hij hj (PConf.ext' eq ep fun x => ?_)
    by_cases hx : x < lo - D ∨ lo + h + D ≤ x
    · rw [good_blank hR hL gi x hx, good_blank hR hL gj x hx]
    · have e : x = lo - D + (((x - (lo - D)).toNat : Nat) : Int) := by omega
      rw [e]
      exact ef _ (by omega)

/-- Steps the decider runs: more than any halting run takes on the tape `t`
    when visits end within `K` steps and words are at most `D` cells long. -/
def steps (m n K D : Nat) (t : Tape n) : Nat :=
  (K + 1) * (m * (Absorb.width t + 2 * D) * n ^ (Absorb.width t + 2 * D)) + (K + 1)

/-- Run the machine for as long as a halting run can last. -/
def decide (K D : Nat) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  (run M (steps m n K D t) (.running q t)).isHalted

/-- A machine with closed sets of words on both sides is decided. -/
theorem decided_of_closed {M : TM m n} {K D : Nat} {wR wL : List (List (Fin n))}
    (hR : Closed M K D wR) (hL : Closed M.reflect K D wL) :
    MachineDecidedBy M (decide K D M) := by
  intro q t
  constructor
  · intro hd
    exact ⟨_, hd⟩
  · rintro ⟨k, hk⟩
    obtain ⟨T, hT1, hT2⟩ := exists_first (PConf.halting_of_run M k q t 0 hk)
    have hT : HaltsAt M (PConf.ofTape q 0 t) T := ⟨hT1, hT2⟩
    have hw : (Absorb.width t : Nat) = t.left.length + 1 + t.right.length := rfl
    have h0 : Good M (PConf.ofTape q 0 t) (-(t.left.length : Int)) (Absorb.width t) wR wL 0 := by
      refine ⟨?_, ?_, ⟨[], hR.nil, fun i => ?_⟩, ⟨[], hL.nil, fun i => ?_⟩⟩
      · show -(t.left.length : Int) ≤ 0
        omega
      · show (0 : Int) < -(t.left.length : Int) + (Absorb.width t : Nat)
        omega
      · show t.cell 0 _ = _
        rw [List.getD_nil]
        exact t.cell_right 0 _ (by omega)
      · show t.cell 0 _ = _
        rw [List.getD_nil]
        exact t.cell_left 0 _ (by omega)
    have hlt := time_lt_of_good hR hL hT _ _ h0
    exact isHalted_run_mono M (show T + 1 ≤ steps m n K D t by unfold steps; omega)
      (PConf.run_of_halting M T q t 0 hT1)

/-! ## Finding a table

Nothing in this section is proved. It is the search of
`examples/structure.rs` (`margin_visit` and `margin`), step for step, and what
it finds is checked by `checkB`. -/

/-- An earlier moment on a cell not visited before: state, place, the cells
    behind the head, the innermost place since, and the time. -/
structure Rec (m n : Nat) where
  q : Fin m
  p : Nat
  left : List (Fin n)
  mn : Nat
  time : Nat

/-- What the search says of a visit. -/
inductive Found (m n : Nat) where
  | halts
  /-- With the certificate `loopB M a b k`. -/
  | never (a b k : Nat)
  /-- In state `r`, leaving the word `w`. -/
  | returns (r : Fin m) (w : List (Fin n))
  | unknown

/-- A word without the blanks at its end. -/
def trim (w : List (Fin n)) : List (Fin n) :=
  (w.reverse.dropWhile fun x => Decidable.decide (x = blank n)).reverse

/-- Follow a visit for up to `fuel` steps on at most `cells` cells. `fresh` is
    the first place not visited, `recs` the earlier moments on such a place,
    `saved` a configuration with its time and the innermost place since,
    renewed at times `1, 2, 4, …`. -/
def search (M : TM m n) (cells : Nat) :
    Nat → Nat → Fin m → Tape n → Nat → List (Rec m n) → Fin m × Tape n × Nat × Nat → Nat →
      Found m n
  | 0, _, _, _, _, _, _, _ => .unknown
  | fuel + 1, time, q, t, fresh, recs, saved, saveAt =>
    let p := t.left.length
    if cells < p + 1 + t.right.length then .unknown
    else
      let recs1 := recs.map fun r => if p < r.mn then { r with mn := p } else r
      let hit : Option (Rec m n) :=
        if fresh ≤ p then
          recs1.find? fun r =>
            Decidable.decide (r.q = q) && Decidable.decide (r.left.take (r.p - r.mn) = t.left.take (r.p - r.mn))
        else none
      match hit with
      | some r => .never r.time (time - r.time) (r.p - r.mn)
      | none =>
        let recs2 :=
          if fresh ≤ p ∧ recs1.length < 48 then recs1 ++ [⟨q, p, t.left, p, time⟩] else recs1
        let fresh2 := if fresh ≤ p then p + 1 else fresh
        let smn := min saved.2.2.1 p
        if 0 < time ∧ saved.1 = q ∧ saved.2.1.left = t.left ∧
            eqPad (saved.2.1.head :: saved.2.1.right) (t.head :: t.right) = true then
          .never saved.2.2.2 (time - saved.2.2.2) (p - smn)
        else
          let saved2 : Fin m × Tape n × Nat × Nat :=
            if time = saveAt then (q, t, p, time) else (saved.1, saved.2.1, smn, saved.2.2.2)
          let saveAt2 := if time = saveAt then saveAt * 2 else saveAt
          match vstep M q t with
          | .halt => .halts
          | .back r w => .returns r (trim w)
          | .more q' t' => search M cells fuel (time + 1) q' t' fresh2 recs2 saved2 saveAt2

/-- The search from the first cell of the word `w`. -/
def searchFrom (M : TM m n) (cells fuel : Nat) (q : Fin m) (w : List (Fin n)) : Found m n :=
  search M cells fuel 0 q (start w) w.length [] (q, start w, 0, 0) 1

/-- The visits of one word in the states `qs` in turn: a hint for each, and
    the list of words with the new ones at its end. `none` if a visit is not
    resolved or there would be more than `words` words. -/
def scan (M : TM m n) (words cells fuel : Nat) (w : List (Fin n)) :
    List (Fin m) → List (List (Fin n)) → Option (List Hint × List (List (Fin n)))
  | [], all => some ([], all)
  | q :: qs, all =>
    if entryB M q then
      match searchFrom M cells fuel q w with
      | .unknown => none
      | .halts => (scan M words cells fuel w qs all).map fun r => (none :: r.1, r.2)
      | .never a b k =>
        (scan M words cells fuel w qs all).map fun r => (some (a, b, k) :: r.1, r.2)
      | .returns _ w' =>
        if all.contains w' then
          (scan M words cells fuel w qs all).map fun r => (none :: r.1, r.2)
        else if all.length = words then none
        else (scan M words cells fuel w qs (all ++ [w'])).map fun r => (none :: r.1, r.2)
    else (scan M words cells fuel w qs all).map fun r => (none :: r.1, r.2)

/-- The words from the `i`th on in turn, until none is left. -/
def grow (M : TM m n) (words cells fuel : Nat) :
    Nat → List (List (Fin n)) → Nat → Table n → Option (Table n)
  | 0, _, _, _ => none
  | k + 1, all, i, acc =>
    match all.drop i with
    | [] => some acc.reverse
    | w :: _ =>
      match scan M words cells fuel w (List.finRange m) all with
      | none => none
      | some r => grow M words cells fuel k r.2 (i + 1) ((w, r.1) :: acc)

/-- The table of the right side, if the search closes within the bounds: at
    most `W` words of at most `D` cells, every visit resolved in `K` steps. -/
def find (W D K : Nat) (M : TM m n) : Option (Table n) :=
  grow M W D K (W + 1) [[]] 0 []

/-! ## The family -/

/-- The search finds a table for the right side and the table passes. -/
def sideB (W D K : Nat) (M : TM m n) : Bool :=
  match find W D K M with
  | none => false
  | some T => checkB M K D T

/-- The test: on both sides the search of `examples/structure.rs` closes with
    at most `W` words of at most `D` cells, every visit resolved in `K` steps,
    and what it found passes `checkB`. -/
def test (W D K : Nat) (M : TM m n) : Bool :=
  sideB W D K M && sideB W D K M.reflect

theorem closed_of_side {W D K : Nat} {M : TM m n} (h : sideB W D K M = true) :
    ∃ ws, Closed M K D ws := by
  unfold sideB at h
  cases hf : find W D K M with
  | none =>
    rw [hf] at h
    exact Bool.noConfusion h
  | some T =>
    rw [hf] at h
    exact ⟨_, closed_of_check h⟩

/-- Halting is decidable, from every state and every finite-support tape, for
    every machine that passes the test. -/
theorem machineDecidedBy (W D K : Nat) (M : TM m n) (h : test W D K M = true) :
    MachineDecidedBy M (decide K D M) := by
  unfold test at h
  rw [Bool.and_eq_true] at h
  obtain ⟨wR, hR⟩ := closed_of_side h.1
  obtain ⟨wL, hL⟩ := closed_of_side h.2
  exact decided_of_closed hR hL

/-- The machines whose margins hold finitely many words, within the bounds
    `W` words, `D` cells, `K` steps a visit. -/
def familyWith (W D K : Nat) : Family m n where
  test := test W D K
  decide := decide K D
  sound := machineDecidedBy W D K

/-- The family with the bounds of `examples/structure.rs`: 64 words, 32
    cells, 4,096 steps a visit. -/
def family : Family m n :=
  familyWith 64 32 4096

end Margin

end Utmost
