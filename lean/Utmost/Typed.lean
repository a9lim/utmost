import Utmost.Margin

/-!
# Machines whose margins hold words of finitely many types

Section 11 of `decidability/targets/4x2-structure.md`. `Margin` decides a
machine when the cells beyond the cells a tape is given on can hold only
finitely many words. Here the words may be infinitely many, as long as they
fall into finitely many types and the type of a word, with the state that
enters, fixes how the visit ends and the type of the word it leaves.

## A typing

A `Table` gives, for types `0, 1, …` with `0` the type of the empty word:
`step`, the type of `x · w` from `x` and the type of `w`; `ent`, the states
that may enter a margin of each type; `ans`, how a type answers a state
(`halts`, `never`, or `returns r t`: back in state `r` leaving a word of type
`t`); and two columns for the second check, `nest` and `level`. The table is
all that is checked. No word is.

## The two checks and the two lemmas

Check 1, `Consistent` (boolean `consB`): for every first cell `x`, type `t0`
of the rest and state `q` that may enter `t = step t0 x`, the run on the
first cell, with its visits to the rest answered by the table (`crun`),
gives the answer of `t` to `q`. `lemma1`: then a visit to a typed word that
halts or steps back does so as the table says, and leaves a typed word. By
induction on the number of steps.

Check 2, `Grounded` (boolean `groundB`): the visits of the empty word that
the table says end do end (`anchor`); a visit with a nest `d` makes, in its
runs, visits with smaller nests (`depth`); in a run that the table says ends,
a visit without a nest comes before every visit that is not level (`cond`);
the runs of a level visit make level visits only (`level`). `lemma2`: with
both checks a visit to a typed word ends unless the table says `never`. By
induction on a bound on the length of the word, and inside it on the nest.

## From a typing to a decision

A `Side` is a margin known through finitely many states: each state answers
each entering state, and the answer is right for every tape whose margin is
in that state. `typedSide` makes one from a typing that passes both checks
and whose types between visits may be entered by every state that enters the
side (`Reach`, boolean `reachB`); `marginSide` makes one from a table of
`Margin`. With a side on the left and on the right, a run is followed by a
finite system (`astep`): the state, the head, the cells given, and a state
for each margin. `rel_run` says the system follows the run, and
`decided_of_sides` that the machine is decided by following it for as many
steps as it has states: if it has not stopped by then it is in a cycle.

## The test

`testC D K cL cR M` checks what is given for each side (`Cert`: a table of
`Margin` or a typing). `decided_of_certs` is the theorem. `familyWith find`
is a family for any `find`, and `test W D K`, `decide W D K` and `family` use
the search `find`, a port of `typing` in `examples/structure.rs`, of which
nothing is proved.

## Against the hand argument

Neither lemma needed a repair. Three things are stated differently. `nest`
and `level` are given and checked, not computed as a least depth and a
largest set: any that pass will do. The length of a word enters as a bound
(`Len`), so blanks at the end of a word need no care. And "comes round" in a
run on a cell is seen by running it one more time than it has states
(`fuelOf`) and then finding where it is again.
-/

namespace Utmost

namespace Typed

open Margin

variable {m n : Nat}

/-! ## A typing and the run on the first cell -/

/-- How a margin of some type answers a state that enters it. -/
inductive Ans (m : Nat) where
  | halts
  | never
  /-- The head comes back in state `r` and the margin then has type `t`. -/
  | returns (r : Fin m) (t : Nat)
  deriving DecidableEq

/-- A typing of one side, as lists indexed by type. Type `0` is the type of
    the empty word. -/
structure Table (m n : Nat) where
  /-- `step[t][x]`: the type of `x · w` for `w` of type `t`. -/
  step : List (List (Option Nat))
  /-- `ent[t][q]`: the state `q` may enter a margin of type `t`. -/
  ent : List (List Bool)
  /-- `ans[t][q]`: how a margin of type `t` answers the state `q`. -/
  ans : List (List (Ans m))
  /-- `nest[t][q]`: a bound, where there is one, on how many cells further
      out such a visit sends the head. -/
  nest : List (List (Option Nat))
  /-- `level[t][q]`: such a visit, when it comes back, leaves a word no longer
      than it found. -/
  level : List (List Bool)

def Table.stepAt (tb : Table m n) (t : Nat) (x : Fin n) : Option Nat :=
  (tb.step.getD t []).getD x.val none

def Table.entAt (tb : Table m n) (t : Nat) (q : Fin m) : Bool :=
  (tb.ent.getD t []).getD q.val false

def Table.ansAt (tb : Table m n) (t : Nat) (q : Fin m) : Ans m :=
  (tb.ans.getD t []).getD q.val .never

def Table.nestAt (tb : Table m n) (t : Nat) (q : Fin m) : Option Nat :=
  (tb.nest.getD t []).getD q.val none

def Table.levelAt (tb : Table m n) (t : Nat) (q : Fin m) : Bool :=
  (tb.level.getD t []).getD q.val false

/-- The type of a word, computed from its far end inward. -/
def typeOf (tb : Table m n) : List (Fin n) → Option Nat
  | [] => some 0
  | x :: w =>
    match typeOf tb w with
    | none => none
    | some t => tb.stepAt t x

/-- What one instruction on the first cell does, the rest being known by its
    type only. -/
inductive CRes (m n : Nat) where
  /-- The run on the cell is over, with this answer. -/
  | done (a : Ans m)
  /-- It goes on: the cell holds `c`, the state is `s`, the rest has type `t`. -/
  | cont (c : Fin n) (s : Fin m) (t : Nat)
  /-- The table has no entry for what is needed. -/
  | fail

/-- One instruction on the first cell, which holds `c`, in state `s`, the
    rest of the word having type `t`. A move outward is a visit to the rest,
    answered by the table. -/
def cstep (M : TM m n) (tb : Table m n) (c : Fin n) (s : Fin m) (t : Nat) : CRes m n :=
  match M.trans s c with
  | .halt => .done .halts
  | .step w d r =>
    match d with
    | .L =>
      match tb.stepAt t w with
      | some t' => .done (.returns r t')
      | none => .fail
    | .R =>
      if tb.entAt t r = true then
        match tb.ansAt t r with
        | .halts => .done .halts
        | .never => .done .never
        | .returns s2 t2 => .cont w s2 t2
      else .fail

/-- Up to `k` instructions on the first cell. -/
def crun (M : TM m n) (tb : Table m n) : Nat → Fin n → Fin m → Nat → CRes m n
  | 0, c, s, t => .cont c s t
  | k + 1, c, s, t =>
    match cstep M tb c s t with
    | .cont c' s' t' => crun M tb k c' s' t'
    | .done a => .done a
    | .fail => .fail

theorem crun_succ_cont {M : TM m n} {tb : Table m n} {k : Nat} {c c' : Fin n} {s s' : Fin m}
    {t t' : Nat} (h : cstep M tb c s t = .cont c' s' t') :
    crun M tb (k + 1) c s t = crun M tb k c' s' t' := by
  simp only [crun, h]

theorem crun_succ_done {M : TM m n} {tb : Table m n} {k : Nat} {c : Fin n} {s : Fin m}
    {t : Nat} {a : Ans m} (h : cstep M tb c s t = .done a) :
    crun M tb (k + 1) c s t = .done a := by
  simp only [crun, h]

theorem crun_succ_fail {M : TM m n} {tb : Table m n} {k : Nat} {c : Fin n} {s : Fin m}
    {t : Nat} (h : cstep M tb c s t = .fail) : crun M tb (k + 1) c s t = .fail := by
  simp only [crun, h]

theorem crun_add (M : TM m n) (tb : Table m n) : ∀ (a b : Nat) (c : Fin n) (s : Fin m) (t : Nat),
    crun M tb (a + b) c s t =
      match crun M tb a c s t with
      | .cont c' s' t' => crun M tb b c' s' t'
      | .done x => .done x
      | .fail => .fail
  | 0, b, c, s, t => by
    rw [Nat.zero_add]
    rfl
  | a + 1, b, c, s, t => by
    rw [Nat.add_right_comm a 1 b]
    cases hv : cstep M tb c s t with
    | done x => rw [crun_succ_done hv, crun_succ_done hv]
    | fail => rw [crun_succ_fail hv, crun_succ_fail hv]
    | cont c1 s1 t1 =>
      rw [crun_succ_cont hv, crun_succ_cont hv]
      exact crun_add M tb a b c1 s1 t1

/-- A run on the cell that is over stays over. -/
theorem crun_done_mono {M : TM m n} {tb : Table m n} {a : Nat} {c : Fin n} {s : Fin m} {t : Nat}
    {x : Ans m} (h : crun M tb a c s t = .done x) {b : Nat} (hab : a ≤ b) :
    crun M tb b c s t = .done x := by
  have e : b = a + (b - a) := by omega
  rw [e, crun_add, h]

theorem crun_fail_mono {M : TM m n} {tb : Table m n} {a : Nat} {c : Fin n} {s : Fin m} {t : Nat}
    (h : crun M tb a c s t = .fail) {b : Nat} (hab : a ≤ b) : crun M tb b c s t = .fail := by
  have e : b = a + (b - a) := by omega
  rw [e, crun_add, h]

/-- A run on the cell that comes round goes on for ever. -/
theorem crun_cycle {M : TM m n} {tb : Table m n} {j : Nat} {c : Fin n} {s : Fin m} {t : Nat}
    (h : crun M tb j c s t = .cont c s t) : ∀ i, crun M tb (i * j) c s t = .cont c s t
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | i + 1 => by
    rw [Nat.succ_mul, crun_add, crun_cycle h i]
    exact h

/-- The answer of the run on the first cell: the one it ends with within `F`
    instructions, or `never` if after `F` instructions it comes round within
    `F` more. `none` if the table lacks an entry or neither is seen. -/
def comp (M : TM m n) (tb : Table m n) (F : Nat) (c : Fin n) (s : Fin m) (t : Nat) :
    Option (Ans m) :=
  match crun M tb F c s t with
  | .done a => some a
  | .fail => none
  | .cont c1 s1 t1 =>
    if ((List.range F).any fun j =>
        match crun M tb (j + 1) c1 s1 t1 with
        | .cont c2 s2 t2 => decide (c2 = c1) && decide (s2 = s1) && decide (t2 = t1)
        | .done _ => false
        | .fail => false) = true then some .never
    else none

/-- If `comp` gives an answer, the run on the cell never lacks an entry, and
    ends with that answer if it ends. -/
theorem comp_sound {M : TM m n} {tb : Table m n} {F : Nat} {c : Fin n} {s : Fin m} {t : Nat}
    {a : Ans m} (h : comp M tb F c s t = some a) (k : Nat) :
    crun M tb k c s t ≠ .fail ∧ ∀ a', crun M tb k c s t = .done a' → a' = a := by
  cases hF : crun M tb F c s t with
  | done a0 =>
    have ha : a0 = a := by
      simp only [comp, hF] at h
      exact Option.some.inj h
    have hK := crun_done_mono hF (Nat.le_add_left F k)
    refine ⟨fun hf => ?_, fun a' hd => ?_⟩
    · rw [crun_fail_mono hf (Nat.le_add_right k F)] at hK
      exact nomatch hK
    · rw [crun_done_mono hd (Nat.le_add_right k F)] at hK
      injection hK with e
      rw [e, ha]
  | fail =>
    simp only [comp, hF] at h
    exact nomatch h
  | cont c1 s1 t1 =>
    have hany : ((List.range F).any fun j =>
        match crun M tb (j + 1) c1 s1 t1 with
        | .cont c2 s2 t2 => decide (c2 = c1) && decide (s2 = s1) && decide (t2 = t1)
        | .done _ => false
        | .fail => false) = true := by
      simp only [comp, hF] at h
      exact Decidable.byContradiction fun hn => by
        rw [if_neg hn] at h
        exact nomatch h
    obtain ⟨j, _, hj⟩ := List.any_eq_true.1 hany
    have hcyc : crun M tb (j + 1) c1 s1 t1 = .cont c1 s1 t1 := by
      cases hc : crun M tb (j + 1) c1 s1 t1 with
      | done x => rw [hc] at hj; exact Bool.noConfusion hj
      | fail => rw [hc] at hj; exact Bool.noConfusion hj
      | cont c2 s2 t2 =>
        rw [hc] at hj
        have hj' : (decide (c2 = c1) && decide (s2 = s1) && decide (t2 = t1)) = true := hj
        rw [Bool.and_eq_true, Bool.and_eq_true] at hj'
        rw [of_decide_eq_true hj'.1.1, of_decide_eq_true hj'.1.2, of_decide_eq_true hj'.2]
    -- Far enough on, the run is still going.
    have hK : crun M tb (F + k * (j + 1)) c s t = .cont c1 s1 t1 := by
      rw [crun_add, hF]
      exact crun_cycle hcyc k
    have hle : k ≤ F + k * (j + 1) := by
      have := Nat.le_mul_of_pos_right k (show 0 < j + 1 by omega)
      omega
    refine ⟨fun hf => ?_, fun a' hd => ?_⟩
    · rw [crun_fail_mono hf hle] at hK
      exact nomatch hK
    · rw [crun_done_mono hd hle] at hK
      exact nomatch hK

theorem cstep_halt {M : TM m n} {tb : Table m n} {c : Fin n} {s : Fin m} {t : Nat}
    (h : M.trans s c = .halt) : cstep M tb c s t = .done .halts := by
  simp only [cstep, h]

theorem cstep_L {M : TM m n} {tb : Table m n} {c w : Fin n} {s r : Fin m} {t : Nat}
    (h : M.trans s c = .step w .L r) :
    cstep M tb c s t =
      match tb.stepAt t w with
      | some t' => .done (.returns r t')
      | none => .fail := by
  simp only [cstep, h]

theorem cstep_R {M : TM m n} {tb : Table m n} {c w : Fin n} {s r : Fin m} {t : Nat}
    (h : M.trans s c = .step w .R r) :
    cstep M tb c s t =
      if tb.entAt t r = true then
        match tb.ansAt t r with
        | .halts => .done .halts
        | .never => .done .never
        | .returns s2 t2 => .cont w s2 t2
      else .fail := by
  simp only [cstep, h]

/-- Follow the run on the first cell for up to `k` instructions and ask
    `ok g t r` of every visit to the rest it makes, of type `t` in state `r`,
    where `g` says whether a visit that is not level was made before.
    `false` also if the run does not end within `k` instructions, lacks an
    entry, or makes a visit whose answer is `never`. -/
def walk (M : TM m n) (tb : Table m n) (ok : Bool → Nat → Fin m → Bool) :
    Nat → Bool → Fin n → Fin m → Nat → Bool
  | 0, _, _, _, _ => false
  | k + 1, g, c, s, t =>
    match M.trans s c with
    | .halt => true
    | .step w d r =>
      match d with
      | .L => true
      | .R =>
        tb.entAt t r && ok g t r &&
          match tb.ansAt t r with
          | .halts => true
          | .never => false
          | .returns s2 t2 => walk M tb ok k (g || !tb.levelAt t r) w s2 t2

theorem walk_R {M : TM m n} {tb : Table m n} {ok : Bool → Nat → Fin m → Bool} {k : Nat}
    {g : Bool} {c w : Fin n} {s r : Fin m} {t : Nat} (h : M.trans s c = .step w .R r) :
    walk M tb ok (k + 1) g c s t =
      (tb.entAt t r && ok g t r &&
        match tb.ansAt t r with
        | .halts => true
        | .never => false
        | .returns s2 t2 => walk M tb ok k (g || !tb.levelAt t r) w s2 t2) := by
  simp only [walk, h]

variable [NeZero n]

/-! ## More about visits on a zipper -/

theorem vrun_add (M : TM m n) : ∀ (a b : Nat) (q : Fin m) (t : Tape n),
    vrun M (a + b) q t =
      match vrun M a q t with
      | .more q' t' => vrun M b q' t'
      | .halt => .halt
      | .back r w => .back r w
  | 0, b, q, t => by
    rw [Nat.zero_add]
    rfl
  | a + 1, b, q, t => by
    rw [Nat.add_right_comm a 1 b]
    cases hv : vstep M q t with
    | halt => rw [vrun_succ_halt hv, vrun_succ_halt hv]
    | back r w => rw [vrun_succ_back hv, vrun_succ_back hv]
    | more q1 t1 =>
      rw [vrun_succ_more hv, vrun_succ_more hv]
      exact vrun_add M a b q1 t1

theorem vrun_add_more {M : TM m n} {a : Nat} {q q' : Fin m} {t t' : Tape n}
    (h : vrun M a q t = .more q' t') (b : Nat) : vrun M (a + b) q t = vrun M b q' t' := by
  rw [vrun_add, h]

theorem vrun_add_halt {M : TM m n} {a : Nat} {q : Fin m} {t : Tape n}
    (h : vrun M a q t = .halt) (b : Nat) : vrun M (a + b) q t = .halt := by
  rw [vrun_add, h]

theorem vrun_add_back {M : TM m n} {a : Nat} {q r : Fin m} {t : Tape n} {w : List (Fin n)}
    (h : vrun M a q t = .back r w) (b : Nat) : vrun M (a + b) q t = .back r w := by
  rw [vrun_add, h]

/-- The zipper with one more cell behind it. -/
def under (e : Fin n) (t : Tape n) : Tape n :=
  ⟨t.left ++ [e], t.head, t.right⟩

/-- A step with one more cell behind: the same, except that the step back
    lands on that cell. -/
theorem vstep_under (M : TM m n) (e : Fin n) (q : Fin m) (t : Tape n) :
    vstep M q (under e t) =
      match vstep M q t with
      | .halt => .halt
      | .more q' t' => .more q' (under e t')
      | .back r w => .more r ⟨[], e, w⟩ := by
  have hh : (under e t).head = t.head := rfl
  cases hM : M.trans q t.head with
  | halt => rw [vstep_halt hM, vstep_halt (hh ▸ hM)]
  | step w d q' =>
    cases d with
    | R =>
      rw [vstep_R hM, vstep_R (t := under e t) (hh ▸ hM)]
      rfl
    | L =>
      cases hl : t.left with
      | nil =>
        have hl' : (under e t).left = [e] := by
          show t.left ++ [e] = [e]
          rw [hl]
          rfl
        rw [vstep_L_nil hM hl, vstep_L_cons (t := under e t) (hh ▸ hM) hl']
        rfl
      | cons a ls =>
        have hl' : (under e t).left = a :: (ls ++ [e]) := by
          show t.left ++ [e] = a :: (ls ++ [e])
          rw [hl]
          rfl
        rw [vstep_L_cons hM hl, vstep_L_cons (t := under e t) (hh ▸ hM) hl']
        rfl

theorem vrun_under_halt {M : TM m n} (e : Fin n) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n), vrun M k q t = .halt → vrun M k q (under e t) = .halt
  | 0, _, _, h => nomatch h
  | k + 1, q, t, h => by
    have hu := vstep_under M e q t
    cases hv : vstep M q t with
    | halt =>
      rw [hv] at hu
      exact vrun_succ_halt hu
    | back r w =>
      rw [vrun_succ_back hv] at h
      exact nomatch h
    | more q1 t1 =>
      rw [hv] at hu
      rw [vrun_succ_more hv] at h
      rw [vrun_succ_more hu]
      exact vrun_under_halt e k q1 t1 h

theorem vrun_under_more {M : TM m n} (e : Fin n) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n) (q' : Fin m) (t' : Tape n),
      vrun M k q t = .more q' t' → vrun M k q (under e t) = .more q' (under e t')
  | 0, q, t, q', t', h => by
    have e' : Out.more q t = Out.more q' t' := h
    injection e' with e1 e2
    subst e1
    subst e2
    rfl
  | k + 1, q, t, q', t', h => by
    have hu := vstep_under M e q t
    cases hv : vstep M q t with
    | halt =>
      rw [vrun_succ_halt hv] at h
      exact nomatch h
    | back r w =>
      rw [vrun_succ_back hv] at h
      exact nomatch h
    | more q1 t1 =>
      rw [hv] at hu
      rw [vrun_succ_more hv] at h
      rw [vrun_succ_more hu]
      exact vrun_under_more e k q1 t1 q' t' h

/-- A visit that steps back, with one more cell behind: within the same
    number of steps the head is on that cell, with the word beyond it. -/
theorem vrun_under_back {M : TM m n} (e : Fin n) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n) (r : Fin m) (w : List (Fin n)),
      vrun M k q t = .back r w →
        ∃ j, j < k ∧ vrun M (j + 1) q (under e t) = .more r ⟨[], e, w⟩
  | 0, _, _, _, _, h => nomatch h
  | k + 1, q, t, r, w, h => by
    have hu := vstep_under M e q t
    cases hv : vstep M q t with
    | halt =>
      rw [vrun_succ_halt hv] at h
      exact nomatch h
    | back r1 w1 =>
      rw [hv] at hu
      rw [vrun_succ_back hv] at h
      injection h with e1 e2
      subst e1
      subst e2
      exact ⟨0, Nat.succ_pos k, by rw [vrun_succ_more hu]; rfl⟩
    | more q1 t1 =>
      rw [hv] at hu
      rw [vrun_succ_more hv] at h
      obtain ⟨j, hj, hr⟩ := vrun_under_back e k q1 t1 r w h
      exact ⟨j + 1, by omega, by rw [vrun_succ_more hu]; exact hr⟩

/-! ## Check 1: the table is consistent

`Consistent` is check 1 of the note, and `lemma1` its Lemma 1: a visit to a
typed word that ends, ends as the table says. -/

/-- Check 1. The empty word with a blank before it is the empty word, and for
    every first cell `x`, type `t0` of the rest and state `q` that may enter
    the type `t` of the whole, the run on the first cell gives the answer of
    `t` to `q`. -/
structure Consistent (M : TM m n) (tb : Table m n) (F : Nat) : Prop where
  zero : tb.stepAt 0 (blank n) = some 0
  comp : ∀ (t0 : Nat) (x : Fin n) (t : Nat) (q : Fin m), tb.stepAt t0 x = some t →
    tb.entAt t q = true → comp M tb F x q t0 = some (tb.ansAt t q)

/-- Lemma 1 for visits of at most `N` steps. -/
def L (M : TM m n) (tb : Table m n) (N : Nat) : Prop :=
  ∀ (w : List (Fin n)) (t : Nat) (q : Fin m), typeOf tb w = some t → tb.entAt t q = true →
    (vrun M N q (start w) = .halt → tb.ansAt t q = .halts) ∧
    ∀ (r : Fin m) (w' : List (Fin n)), vrun M N q (start w) = .back r w' →
      ∃ t', typeOf tb w' = some t' ∧ tb.ansAt t q = .returns r t'

/-- A run of at most `N` steps on a first cell that holds `c`, with a rest of
    type `t0`: if it ends, the run of the table on the cell lacks an entry or
    ends the same way. -/
def Tr (M : TM m n) (tb : Table m n) (N : Nat) : Prop :=
  ∀ (c : Fin n) (s : Fin m) (v : List (Fin n)) (t0 : Nat), typeOf tb v = some t0 →
    (vrun M N s ⟨[], c, v⟩ = .halt →
      ∃ k, crun M tb k c s t0 = .fail ∨ crun M tb k c s t0 = .done .halts) ∧
    ∀ (r : Fin m) (w' : List (Fin n)), vrun M N s ⟨[], c, v⟩ = .back r w' →
      ∃ k, crun M tb k c s t0 = .fail ∨
        ∃ t', typeOf tb w' = some t' ∧ crun M tb k c s t0 = .done (.returns r t')

theorem tr_of_l {M : TM m n} {tb : Table m n} :
    ∀ N, (∀ N', N' < N → L M tb N') → Tr M tb N := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro hL c s v t0 hv
    cases N with
    | zero =>
      refine ⟨fun h => ?_, fun r w' h => ?_⟩
      · exact nomatch (show Out.more s ⟨[], c, v⟩ = Out.halt from h)
      · exact nomatch (show Out.more s ⟨[], c, v⟩ = Out.back r w' from h)
    | succ N1 =>
      cases hM : M.trans s c with
      | halt =>
        have hc : cstep M tb c s t0 = .done .halts := cstep_halt hM
        have hvs : vstep M s ⟨[], c, v⟩ = .halt := vstep_halt hM
        refine ⟨fun _ => ⟨1, Or.inr (crun_succ_done hc)⟩, fun r w' h => ?_⟩
        rw [vrun_succ_halt hvs] at h
        exact nomatch h
      | step w d r =>
        cases d with
        | L =>
          have hvs : vstep M s ⟨[], c, v⟩ = .back r (w :: v) := vstep_L_nil hM rfl
          refine ⟨fun h => ?_, fun r' w' h => ?_⟩
          · rw [vrun_succ_back hvs] at h
            exact nomatch h
          · rw [vrun_succ_back hvs] at h
            injection h with e1 e2
            subst e1
            subst e2
            have hc := cstep_L (tb := tb) (t := t0) hM
            cases hst : tb.stepAt t0 w with
            | none =>
              rw [hst] at hc
              exact ⟨1, Or.inl (crun_succ_fail hc)⟩
            | some t' =>
              rw [hst] at hc
              refine ⟨1, Or.inr ⟨t', ?_, crun_succ_done hc⟩⟩
              show (match typeOf tb v with
                | none => none
                | some t => tb.stepAt t w) = some t'
              rw [hv]
              exact hst
        | R =>
          have hvs : vstep M s ⟨[], c, v⟩ = .more r (under w (start v)) := vstep_R hM
          have hrun : vrun M (N1 + 1) s ⟨[], c, v⟩ = vrun M N1 r (under w (start v)) :=
            vrun_succ_more hvs
          have hc := cstep_R (tb := tb) (t := t0) hM
          cases hsub : vrun M N1 r (start v) with
          | more q2 t2 =>
            have hu := vrun_under_more w N1 r (start v) q2 t2 hsub
            refine ⟨fun h => ?_, fun r' w' h => ?_⟩
            · rw [hrun, hu] at h
              exact nomatch h
            · rw [hrun, hu] at h
              exact nomatch h
          | halt =>
            have hu := vrun_under_halt w N1 r (start v) hsub
            refine ⟨fun _ => ?_, fun r' w' h => ?_⟩
            · by_cases hent : tb.entAt t0 r = true
              · have ha := (hL N1 (Nat.lt_succ_self _) v t0 r hv hent).1 hsub
                rw [if_pos hent, ha] at hc
                exact ⟨1, Or.inr (crun_succ_done hc)⟩
              · rw [if_neg hent] at hc
                exact ⟨1, Or.inl (crun_succ_fail hc)⟩
            · rw [hrun, hu] at h
              exact nomatch h
          | back r2 v' =>
            obtain ⟨j, hj, hu⟩ := vrun_under_back w N1 r (start v) r2 v' hsub
            have hrest : vrun M ((j + 1) + (N1 - (j + 1))) r (under w (start v)) =
                vrun M (N1 - (j + 1)) r2 ⟨[], w, v'⟩ := vrun_add_more hu _
            have e : (j + 1) + (N1 - (j + 1)) = N1 := by omega
            rw [e] at hrest
            by_cases hent : tb.entAt t0 r = true
            · obtain ⟨t2, hv2, ha⟩ := (hL N1 (Nat.lt_succ_self _) v t0 r hv hent).2 r2 v' hsub
              rw [if_pos hent, ha] at hc
              have hTr := ih (N1 - (j + 1)) (by omega) (fun N' hN' => hL N' (by omega))
                w r2 v' t2 hv2
              refine ⟨fun h => ?_, fun r' w' h => ?_⟩
              · rw [hrun, hrest] at h
                obtain ⟨k, hk⟩ := hTr.1 h
                exact ⟨k + 1, by rw [crun_succ_cont hc]; exact hk⟩
              · rw [hrun, hrest] at h
                obtain ⟨k, hk⟩ := hTr.2 r' w' h
                exact ⟨k + 1, by rw [crun_succ_cont hc]; exact hk⟩
            · rw [if_neg hent] at hc
              exact ⟨fun _ => ⟨1, Or.inl (crun_succ_fail hc)⟩,
                fun _ _ _ => ⟨1, Or.inl (crun_succ_fail hc)⟩⟩

/-- Lemma 1. With check 1, a visit to a typed word in a state that may enter
    its type, if it halts, has the answer `halts`; if it comes back, the word
    it leaves is typed and the answer is that state and type. So a visit
    whose answer is `never` does not end. -/
theorem lemma1 {M : TM m n} {tb : Table m n} {F : Nat} (hC : Consistent M tb F) :
    ∀ N, L M tb N := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    have hTr := tr_of_l N ih
    intro w t q htype hent
    have key : ∀ (x : Fin n) (v : List (Fin n)) (t0 : Nat), typeOf tb v = some t0 →
        tb.stepAt t0 x = some t → start w = ⟨[], x, v⟩ →
        (vrun M N q (start w) = .halt → tb.ansAt t q = .halts) ∧
        ∀ (r : Fin m) (w' : List (Fin n)), vrun M N q (start w) = .back r w' →
          ∃ t', typeOf tb w' = some t' ∧ tb.ansAt t q = .returns r t' := by
      intro x v t0 hv hst hsw
      have hcomp := hC.comp t0 x t q hst hent
      obtain ⟨h1, h2⟩ := hTr x q v t0 hv
      rw [hsw]
      refine ⟨fun h => ?_, fun r w' h => ?_⟩
      · obtain ⟨k, hk | hk⟩ := h1 h
        · exact absurd hk (comp_sound hcomp k).1
        · exact ((comp_sound hcomp k).2 _ hk).symm
      · obtain ⟨k, hk | ⟨t', ht', hk⟩⟩ := h2 r w' h
        · exact absurd hk (comp_sound hcomp k).1
        · exact ⟨t', ht', ((comp_sound hcomp k).2 _ hk).symm⟩
    cases w with
    | nil =>
      have e : 0 = t := Option.some.inj htype
      subst e
      exact key (blank n) [] 0 rfl hC.zero rfl
    | cons x v =>
      cases hv : typeOf tb v with
      | none =>
        have : (match typeOf tb v with
          | none => none
          | some t => tb.stepAt t x) = some t := htype
        rw [hv] at this
        exact nomatch this
      | some t0 =>
        have hst : tb.stepAt t0 x = some t := by
          have : (match typeOf tb v with
            | none => none
            | some t => tb.stepAt t x) = some t := htype
          rw [hv] at this
          exact this
        exact key x v t0 hv hst rfl

/-! ## Check 2: visits end

Lemma 1 says nothing of a visit that never ends where the table says it
does. -/

/-- The visit from the zipper `t` in state `q` ends: it halts or steps back. -/
def Ends (M : TM m n) (q : Fin m) (t : Tape n) : Prop :=
  ∃ N, vrun M N q t = .halt ∨ ∃ r w', vrun M N q t = .back r w'

/-- A typed word is a first cell and a typed rest; the empty word is a blank
    and the empty word. -/
theorem decomp {tb : Table m n} (h0 : tb.stepAt 0 (blank n) = some 0) {w : List (Fin n)}
    {t : Nat} (h : typeOf tb w = some t) :
    ∃ x v t0, typeOf tb v = some t0 ∧ tb.stepAt t0 x = some t ∧ start w = ⟨[], x, v⟩ ∧
      ∀ i, w.getD i (blank n) = (x :: v).getD i (blank n) := by
  cases w with
  | nil =>
    have e : 0 = t := Option.some.inj h
    subst e
    refine ⟨blank n, [], 0, rfl, h0, rfl, fun i => ?_⟩
    cases i with
    | zero => rfl
    | succ i => rfl
  | cons x v =>
    cases hv : typeOf tb v with
    | none =>
      have : (match typeOf tb v with
        | none => none
        | some t => tb.stepAt t x) = some t := h
      rw [hv] at this
      exact nomatch this
    | some t0 =>
      have hst : tb.stepAt t0 x = some t := by
        have : (match typeOf tb v with
          | none => none
          | some t => tb.stepAt t x) = some t := h
        rw [hv] at this
        exact this
      exact ⟨x, v, t0, hv, hst, rfl, fun _ => rfl⟩

/-- Following the run on the first cell: if every visit to the rest that it
    makes ends, the run ends. `P g u` is what is known of the rest `u`, `g`
    saying whether a visit that is not level was made before. -/
theorem follow {M : TM m n} {tb : Table m n} (hL : ∀ N, L M tb N)
    (ok : Bool → Nat → Fin m → Bool) (P : Bool → List (Fin n) → Prop)
    (hcall : ∀ g u t' r, P g u → typeOf tb u = some t' → tb.entAt t' r = true →
      ok g t' r = true → tb.ansAt t' r ≠ .never → Ends M r (start u))
    (hpres : ∀ g u t' r N s2 u', P g u → typeOf tb u = some t' → tb.entAt t' r = true →
      ok g t' r = true → vrun M N r (start u) = .back s2 u' →
      P (g || !tb.levelAt t' r) u') :
    ∀ (k : Nat) (g : Bool) (c : Fin n) (s : Fin m) (t0 : Nat) (v : List (Fin n)),
      walk M tb ok k g c s t0 = true → typeOf tb v = some t0 → P g v →
      Ends M s ⟨[], c, v⟩
  | 0, _, _, _, _, _, h, _, _ => nomatch h
  | k + 1, g, c, s, t0, v, hwalk, hv, hP => by
    cases hM : M.trans s c with
    | halt =>
      have hvs : vstep M s ⟨[], c, v⟩ = .halt := vstep_halt hM
      exact ⟨1, Or.inl (vrun_succ_halt hvs)⟩
    | step w d r =>
      cases d with
      | L =>
        have hvs : vstep M s ⟨[], c, v⟩ = .back r (w :: v) := vstep_L_nil hM rfl
        exact ⟨1, Or.inr ⟨r, w :: v, vrun_succ_back hvs⟩⟩
      | R =>
        have hvs : vstep M s ⟨[], c, v⟩ = .more r (under w (start v)) := vstep_R hM
        rw [walk_R hM, Bool.and_eq_true, Bool.and_eq_true] at hwalk
        obtain ⟨⟨hent, hok⟩, hrest⟩ := hwalk
        have hLN := fun N => hL N v t0 r hv hent
        cases ha : tb.ansAt t0 r with
        | never =>
          rw [ha] at hrest
          exact Bool.noConfusion hrest
        | halts =>
          obtain ⟨N1, hN1⟩ := hcall g v t0 r hP hv hent hok (by rw [ha]; exact fun h => nomatch h)
          rcases hN1 with hh | ⟨r2, v', hb⟩
          · have hu := vrun_under_halt w N1 r (start v) hh
            exact ⟨N1 + 1, Or.inl (by rw [vrun_succ_more hvs]; exact hu)⟩
          · obtain ⟨t', _, ha'⟩ := (hLN N1).2 r2 v' hb
            rw [ha] at ha'
            exact nomatch ha'
        | returns s2 t2 =>
          rw [ha] at hrest
          obtain ⟨N1, hN1⟩ := hcall g v t0 r hP hv hent hok (by rw [ha]; exact fun h => nomatch h)
          rcases hN1 with hh | ⟨r2, v', hb⟩
          · have := (hLN N1).1 hh
            rw [ha] at this
            exact nomatch this
          · obtain ⟨t', hv', ha'⟩ := (hLN N1).2 r2 v' hb
            rw [ha] at ha'
            injection ha' with e1 e2
            subst e1
            subst e2
            have hP' := hpres g v t0 r N1 s2 v' hP hv hent hok hb
            obtain ⟨N2, hN2⟩ := follow hL ok P hcall hpres k _ w s2 t2 v' hrest hv' hP'
            obtain ⟨j, _, hu⟩ := vrun_under_back w N1 r (start v) s2 v' hb
            have e1 : vrun M (((j + 1) + N2) + 1) s ⟨[], c, v⟩ =
                vrun M ((j + 1) + N2) r (under w (start v)) := vrun_succ_more hvs
            have e2 : vrun M (((j + 1) + N2) + 1) s ⟨[], c, v⟩ = vrun M N2 s2 ⟨[], w, v'⟩ := by
              rw [e1, vrun_add_more hu]
            refine ⟨((j + 1) + N2) + 1, ?_⟩
            rw [e2]
            exact hN2

/-- Every cell of the word from the `ℓ`th on is blank. -/
def Len (w : List (Fin n)) (ℓ : Nat) : Prop :=
  ∀ i, ℓ ≤ i → w.getD i (blank n) = blank n

theorem len_cons_succ {x : Fin n} {v : List (Fin n)} {ℓ : Nat} (h : Len v ℓ) :
    Len (x :: v) (ℓ + 1) := by
  intro i hi
  cases i with
  | zero => exact absurd hi (Nat.not_succ_le_zero ℓ)
  | succ i =>
    rw [List.getD_cons_succ]
    exact h i (by omega)

theorem len_cons_zero {v : List (Fin n)} (h : Len v 0) : Len (blank n :: v) 0 := by
  intro i _
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.getD_cons_succ]
    exact h i (Nat.zero_le i)

/-- A typed word of blanks has the type of the empty word. -/
theorem type_of_blank {tb : Table m n} (h0 : tb.stepAt 0 (blank n) = some 0) :
    ∀ (v : List (Fin n)) (t : Nat), Len v 0 → typeOf tb v = some t → t = 0
  | [], t, _, h => (Option.some.inj h).symm
  | y :: v, t, hl, h => by
    have hy : y = blank n := hl 0 (Nat.le_refl 0)
    have hv : Len v 0 := fun i _ => hl (i + 1) (Nat.zero_le _)
    cases hv' : typeOf tb v with
    | none =>
      have : (match typeOf tb v with
        | none => none
        | some t => tb.stepAt t y) = some t := h
      rw [hv'] at this
      exact nomatch this
    | some t1 =>
      have h1 : (match typeOf tb v with
        | none => none
        | some t => tb.stepAt t y) = some t := h
      rw [hv', type_of_blank h0 v t1 hv hv', hy] at h1
      have h2 : tb.stepAt 0 (blank n) = some t := h1
      rw [h0] at h2
      exact (Option.some.inj h2).symm

/-- Follow the run on the first cell for up to `k` instructions: every visit
    to the rest that it makes is level and may be made, and if `z`, the cell
    is blank when the run steps back. -/
def lwalk (M : TM m n) (tb : Table m n) (z : Bool) : Nat → Fin n → Fin m → Nat → Bool
  | 0, _, _, _ => false
  | k + 1, c, s, t =>
    match M.trans s c with
    | .halt => true
    | .step w d r =>
      match d with
      | .L => !z || decide (w = blank n)
      | .R =>
        tb.entAt t r && tb.levelAt t r &&
          match tb.ansAt t r with
          | .halts => true
          | .never => true
          | .returns s2 t2 => lwalk M tb z k w s2 t2

theorem lwalk_L {M : TM m n} {tb : Table m n} {z : Bool} {k : Nat} {c w : Fin n} {s r : Fin m}
    {t : Nat} (h : M.trans s c = .step w .L r) :
    lwalk M tb z (k + 1) c s t = (!z || decide (w = blank n)) := by
  simp only [lwalk, h]

theorem lwalk_R {M : TM m n} {tb : Table m n} {z : Bool} {k : Nat} {c w : Fin n} {s r : Fin m}
    {t : Nat} (h : M.trans s c = .step w .R r) :
    lwalk M tb z (k + 1) c s t =
      (tb.entAt t r && tb.levelAt t r &&
        match tb.ansAt t r with
        | .halts => true
        | .never => true
        | .returns s2 t2 => lwalk M tb z k w s2 t2) := by
  simp only [lwalk, h]

/-- Check 2. `anchor`: the visits of the empty word that the table says end
    do end, within `K` steps. `depth`: where a visit has a nest `d`, the
    visits its runs make have smaller nests. `cond`: in a run that the table
    says ends, a visit without a nest comes before every visit that is not
    level. `level`: the runs of a level visit that comes back make level
    visits only, and leave a blank on the cell of a blank word. -/
structure Grounded (M : TM m n) (tb : Table m n) (F K : Nat) : Prop where
  anchor : ∀ q, tb.entAt 0 q = true → tb.ansAt 0 q ≠ .never →
    (vrun M K q (start ([] : List (Fin n))) = .halt ∨
      ∃ r w, vrun M K q (start ([] : List (Fin n))) = .back r w)
  depth : ∀ (t0 : Nat) (x : Fin n) (t : Nat) (q : Fin m) (d : Nat), tb.stepAt t0 x = some t →
    tb.entAt t q = true → tb.ansAt t q ≠ .never → tb.nestAt t q = some d →
    walk M tb (fun _ t' r =>
      match tb.nestAt t' r with
      | some d' => decide (d' < d)
      | none => false) F false x q t0 = true
  cond : ∀ (t0 : Nat) (x : Fin n) (t : Nat) (q : Fin m), tb.stepAt t0 x = some t →
    tb.entAt t q = true → tb.ansAt t q ≠ .never →
    walk M tb (fun g t' r => (tb.nestAt t' r).isSome || !g) F false x q t0 = true
  level : ∀ (t0 : Nat) (x : Fin n) (t : Nat) (q : Fin m), tb.stepAt t0 x = some t →
    tb.entAt t q = true → tb.levelAt t q = true → (∃ r t', tb.ansAt t q = .returns r t') →
    lwalk M tb (decide (x = blank n) && decide (t0 = 0)) F x q t0 = true

/-- A visit with a nest ends, where the table says it does. -/
theorem ends_of_nest {M : TM m n} {tb : Table m n} {F K : Nat} (hC : Consistent M tb F)
    (hG : Grounded M tb F K) :
    ∀ (d : Nat) (w : List (Fin n)) (t : Nat) (q : Fin m), typeOf tb w = some t →
      tb.entAt t q = true → tb.ansAt t q ≠ .never → tb.nestAt t q = some d →
      Ends M q (start w) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro w t q hw hent hans hnest
    obtain ⟨x, v, t0, hv, hst, hsw, _⟩ := decomp hC.zero hw
    rw [hsw]
    refine follow (lemma1 hC) _ (fun _ _ => True) ?_ ?_ F false x q t0 v
      (hG.depth t0 x t q d hst hent hans hnest) hv trivial
    · intro g u t' r _ hu hent' hok hans'
      have hok' : (match tb.nestAt t' r with
        | some d' => decide (d' < d)
        | none => false) = true := hok
      cases hn : tb.nestAt t' r with
      | none =>
        rw [hn] at hok'
        exact Bool.noConfusion hok'
      | some d' =>
        rw [hn] at hok'
        exact ih d' (of_decide_eq_true hok') u t' r hu hent' hans' hn
    · intros
      trivial

/-- Following a run on the first cell that steps back, when the visits it
    makes are level: the rest stays within `ℓ` cells. -/
theorem level_track {M : TM m n} {tb : Table m n} (hL : ∀ N, L M tb N) (z : Bool) (ℓ : Nat) :
    ∀ N, (∀ N', N' < N → ∀ (u : List (Fin n)) (t' : Nat) (r r2 : Fin m) (u' : List (Fin n)),
        typeOf tb u = some t' → tb.entAt t' r = true → tb.levelAt t' r = true →
        vrun M N' r (start u) = .back r2 u' → Len u ℓ → Len u' ℓ) →
      ∀ (k : Nat) (c : Fin n) (s : Fin m) (t0 : Nat) (v : List (Fin n)) (r : Fin m)
        (w' : List (Fin n)), lwalk M tb z k c s t0 = true → typeOf tb v = some t0 → Len v ℓ →
        vrun M N s ⟨[], c, v⟩ = .back r w' →
        ∃ cf vf, w' = cf :: vf ∧ Len vf ℓ ∧ (z = true → cf = blank n) := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro hlev k c s t0 v r w' hk hv hlen hrun
    cases N with
    | zero => exact nomatch (show Out.more s ⟨[], c, v⟩ = Out.back r w' from hrun)
    | succ N1 =>
      cases k with
      | zero => exact Bool.noConfusion hk
      | succ k1 =>
        cases hM : M.trans s c with
        | halt =>
          have hvs : vstep M s ⟨[], c, v⟩ = .halt := vstep_halt hM
          rw [vrun_succ_halt hvs] at hrun
          exact nomatch hrun
        | step w d r0 =>
          cases d with
          | L =>
            have hvs : vstep M s ⟨[], c, v⟩ = .back r0 (w :: v) := vstep_L_nil hM rfl
            rw [vrun_succ_back hvs] at hrun
            injection hrun with e1 e2
            rw [lwalk_L hM] at hk
            refine ⟨w, v, e2.symm, hlen, fun hz => ?_⟩
            rw [hz] at hk
            exact of_decide_eq_true hk
          | R =>
            have hvs : vstep M s ⟨[], c, v⟩ = .more r0 (under w (start v)) := vstep_R hM
            rw [vrun_succ_more hvs] at hrun
            rw [lwalk_R hM, Bool.and_eq_true, Bool.and_eq_true] at hk
            obtain ⟨⟨hent, hlv⟩, hrest⟩ := hk
            cases hsub : vrun M N1 r0 (start v) with
            | more q2 t2 =>
              rw [vrun_under_more w N1 r0 (start v) q2 t2 hsub] at hrun
              exact nomatch hrun
            | halt =>
              rw [vrun_under_halt w N1 r0 (start v) hsub] at hrun
              exact nomatch hrun
            | back r2 v' =>
              obtain ⟨j, hj, hu⟩ := vrun_under_back w N1 r0 (start v) r2 v' hsub
              have hadd : vrun M ((j + 1) + (N1 - (j + 1))) r0 (under w (start v)) =
                  vrun M (N1 - (j + 1)) r2 ⟨[], w, v'⟩ := vrun_add_more hu _
              have e : (j + 1) + (N1 - (j + 1)) = N1 := by omega
              rw [e] at hadd
              rw [hadd] at hrun
              obtain ⟨t2, hv2, ha⟩ := (hL N1 v t0 r0 hv hent).2 r2 v' hsub
              rw [ha] at hrest
              have hlen' := hlev N1 (Nat.lt_succ_self _) v t0 r0 r2 v' hv hent hlv hsub hlen
              exact ih (N1 - (j + 1)) (by omega) (fun N' hN' => hlev N' (by omega))
                k1 w r2 t2 v' r w' hrest hv2 hlen' hrun

/-- A level visit that comes back leaves a word no longer than it found. -/
theorem level_len {M : TM m n} {tb : Table m n} {F K : Nat} (hC : Consistent M tb F)
    (hG : Grounded M tb F K) :
    ∀ (N : Nat) (w : List (Fin n)) (t : Nat) (q r : Fin m) (w' : List (Fin n)) (ℓ : Nat),
      typeOf tb w = some t → tb.entAt t q = true → tb.levelAt t q = true →
      vrun M N q (start w) = .back r w' → Len w ℓ → Len w' ℓ := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro w t q r w' ℓ hw hent hlev hrun hlen
    obtain ⟨x, v, t0, hv, hst, hsw, hget⟩ := decomp hC.zero hw
    have hans : ∃ r t', tb.ansAt t q = .returns r t' := by
      obtain ⟨t', _, ha⟩ := (lemma1 hC N w t q hw hent).2 r w' hrun
      exact ⟨r, t', ha⟩
    have hlw := hG.level t0 x t q hst hent hlev hans
    rw [hsw] at hrun
    have hlen' : Len (x :: v) ℓ := fun i hi => by
      rw [← hget i]
      exact hlen i hi
    cases ℓ with
    | zero =>
      have hx : x = blank n := hlen' 0 (Nat.le_refl 0)
      have hv0 : Len v 0 := fun i _ => hlen' (i + 1) (Nat.zero_le _)
      have ht0 : t0 = 0 := type_of_blank hC.zero v t0 hv0 hv
      have hz : (decide (x = blank n) && decide (t0 = 0)) = true := by
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true hx, decide_eq_true ht0⟩
      rw [hz] at hlw
      obtain ⟨cf, vf, e, hvf, hcf⟩ := level_track (lemma1 hC) true 0 N
        (fun N' hN' u t' r r2 u' => ih N' hN' u t' r r2 u' 0) F x q t0 v r w' hlw hv hv0 hrun
      rw [e, hcf rfl]
      exact len_cons_zero hvf
    | succ ℓ1 =>
      have hv1 : Len v ℓ1 := fun i hi => hlen' (i + 1) (by omega)
      obtain ⟨cf, vf, e, hvf, _⟩ := level_track (lemma1 hC) _ ℓ1 N
        (fun N' hN' u t' r r2 u' => ih N' hN' u t' r r2 u' ℓ1) F x q t0 v r w' hlw hv hv1 hrun
      rw [e]
      exact len_cons_succ hvf

/-- A visit to a typed word of at most `ℓ` cells ends, where the table says
    it does. -/
theorem ends_of_len {M : TM m n} {tb : Table m n} {F K : Nat} (hC : Consistent M tb F)
    (hG : Grounded M tb F K) :
    ∀ (ℓ : Nat) (w : List (Fin n)) (t : Nat) (q : Fin m), typeOf tb w = some t →
      tb.entAt t q = true → tb.ansAt t q ≠ .never → Len w ℓ → Ends M q (start w) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro w t q hw hent hans hlen
    have ht : t = 0 := type_of_blank hC.zero w t hlen hw
    rw [ht] at hent hans
    have hanchor := hG.anchor q hent hans
    -- The blank tape holds both the word and the empty word.
    let c : PConf m n := ⟨q, 0, fun _ => blank n⟩
    have hrepE : Rep 0 c q (start ([] : List (Fin n))) := by
      refine ⟨rfl, ?_, rfl, ?_, ?_⟩
      · show (0 : Int) = 0 + ((0 : Nat) : Int)
        omega
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro i
        rfl
    have hrepW : Rep 0 c q (start w) := by
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · show (0 : Int) = 0 + ((0 : Nat) : Int)
        omega
      · show blank n = w.headD (blank n)
        rw [headD_eq_getD]
        exact (hlen 0 (Nat.le_refl 0)).symm
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro i
        show blank n = w.tail.getD i (blank n)
        rw [getD_tail]
        exact (hlen (i + 1) (Nat.zero_le _)).symm
    refine ⟨K, ?_⟩
    cases hvw : vrun M K q (start w) with
    | halt => exact Or.inl rfl
    | back r w' => exact Or.inr ⟨r, w', rfl⟩
    | more q' t' =>
      exfalso
      obtain ⟨hnh, _⟩ := run_more K c q (start w) hrepW q' t' hvw
      rcases hanchor with hh | ⟨r, w0, hb⟩
      · obtain ⟨j, hj, hhalt⟩ := run_halt K c q (start ([] : List (Fin n))) hrepE hh
        exact hnh j hj hhalt
      · obtain ⟨j, hj, _, _, hp, _, _⟩ := run_back K c q (start ([] : List (Fin n))) hrepE r w0 hb
        have e : (j + 1) + (K - (j + 1)) = K := by omega
        cases hvj : vrun M (j + 1) q (start w) with
        | more q2 t2 =>
          have hp2 := (run_more (j + 1) c q (start w) hrepW q2 t2 hvj).2.p
          omega
        | halt =>
          have h1 := vrun_add_halt hvj (K - (j + 1))
          rw [e, hvw] at h1
          exact nomatch h1
        | back r2 w2 =>
          have h1 := vrun_add_back hvj (K - (j + 1))
          rw [e, hvw] at h1
          exact nomatch h1
  | succ ℓ ih =>
    intro w t q hw hent hans hlen
    obtain ⟨x, v, t0, hv, hst, hsw, hget⟩ := decomp hC.zero hw
    have hv1 : Len v ℓ := fun i hi => by
      have h1 := hlen (i + 1) (by omega)
      rw [hget (i + 1)] at h1
      exact h1
    rw [hsw]
    refine follow (lemma1 hC) _ (fun g u => g = true ∨ Len u ℓ) ?_ ?_ F false x q t0 v
      (hG.cond t0 x t q hst hent hans) hv (Or.inr hv1)
    · intro g u t' r hP hu hent' hok hans'
      have hok' : ((tb.nestAt t' r).isSome || !g) = true := hok
      cases hn : tb.nestAt t' r with
      | some d => exact ends_of_nest hC hG d u t' r hu hent' hans' hn
      | none =>
        rw [hn] at hok'
        cases g with
        | true => exact Bool.noConfusion hok'
        | false =>
          rcases hP with hP | hP
          · exact Bool.noConfusion hP
          · exact ih u t' r hu hent' hans' hP
    · intro g u t' r N s2 u' hP hu hent' _ hb
      cases g with
      | true => exact Or.inl rfl
      | false =>
        cases hl : tb.levelAt t' r with
        | false => exact Or.inl rfl
        | true =>
          rcases hP with hP | hP
          · exact Bool.noConfusion hP
          · exact Or.inr (level_len hC hG N u t' r s2 u' ℓ hu hent' hl hb hP)

/-- Lemma 2. With both checks, a visit to a typed word in a state that may
    enter its type ends, unless the table says `never`. -/
theorem lemma2 {M : TM m n} {tb : Table m n} {F K : Nat} (hC : Consistent M tb F)
    (hG : Grounded M tb F K) {w : List (Fin n)} {t : Nat} {q : Fin m}
    (hw : typeOf tb w = some t) (hent : tb.entAt t q = true) (hans : tb.ansAt t q ≠ .never) :
    Ends M q (start w) :=
  ends_of_len hC hG w.length w t q hw hent hans fun _ hi => getD_of_length_le _ _ _ hi

/-! ## A side known through finitely many states, and the system that follows a run

Whatever is known of a side, a finite list of words (`Margin`) or a typing,
enters the decision in one form: finitely many states of the margin, and for
each state and entering state an answer that is right. -/

open PConf

/-- A side of `M`, the right one. `Holds a f P`: the cells of the tape `f`
    from `P` outward are in state `a`. A blank margin is in state `0`, and the
    answers are right. -/
structure Side (M : TM m n) where
  size : Nat
  ans : Nat → Fin m → Ans m
  Holds : Nat → (Int → Fin n) → Int → Prop
  lt : ∀ a f P, Holds a f P → a < size
  blank : ∀ f P, (∀ x, P ≤ x → f x = blank n) → Holds 0 f P
  ext : ∀ a f g P, (∀ x, P ≤ x → f x = g x) → Holds a f P → Holds a g P
  sound : ∀ a (c : PConf m n), Holds a c.f c.p → entryB M c.q = true →
    match ans a c.q with
    | .halts => ∃ j, halting M (iter M j c)
    | .never => ∀ j, ¬ halting M (iter M j c)
    | .returns r a' => ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
        (iter M (j + 1) c).q = r ∧ (iter M (j + 1) c).p = c.p - 1 ∧
        Holds a' (iter M (j + 1) c).f c.p ∧ ∀ x, x < c.p → (iter M (j + 1) c).f x = c.f x

/-- The same for a side of the mirror image, read on the left of `M`. -/
theorem Side.sound_left {M : TM m n} (S : Side M.reflect) (a : Nat) (c : PConf m n)
    (hH : S.Holds a (fun x => c.f (-x)) (-c.p)) (hq : entryB M.reflect c.q = true) :
    match S.ans a c.q with
    | .halts => ∃ j, halting M (iter M j c)
    | .never => ∀ j, ¬ halting M (iter M j c)
    | .returns r a' => ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
        (iter M (j + 1) c).q = r ∧ (iter M (j + 1) c).p = c.p + 1 ∧
        S.Holds a' (fun x => (iter M (j + 1) c).f (-x)) (-c.p) ∧
        ∀ x, c.p < x → (iter M (j + 1) c).f x = c.f x := by
  have hs := S.sound a c.reflect hH hq
  have hq' : c.reflect.q = c.q := rfl
  rw [hq'] at hs
  cases ha : S.ans a c.q with
  | halts =>
    rw [ha] at hs
    obtain ⟨j, hj⟩ := hs
    rw [iter_reflect] at hj
    exact ⟨j, (halting_reflect M _).1 hj⟩
  | never =>
    rw [ha] at hs
    intro j hj
    refine hs j ?_
    rw [iter_reflect]
    exact (halting_reflect M _).2 hj
  | returns r a' =>
    rw [ha] at hs
    obtain ⟨j, h1, h2, h3, h4, h5⟩ := hs
    rw [iter_reflect] at h2 h3 h4 h5
    have e1 : (iter M (j + 1) c).reflect.p = -(iter M (j + 1) c).p := rfl
    have e2 : c.reflect.p = -c.p := rfl
    refine ⟨j, fun i hi hh => h1 i hi ?_, h2, by omega, h4, fun x hx => ?_⟩
    · rw [iter_reflect]
      exact (halting_reflect M _).2 hh
    · have h6 := h5 (-x) (by omega)
      have e3 : (iter M (j + 1) c).reflect.f (-x) = (iter M (j + 1) c).f (- -x) := rfl
      have e4 : c.reflect.f (-x) = c.f (- -x) := rfl
      rw [e3, e4, Int.neg_neg] at h6
      exact h6

/-- A state of the system: the machine's state, the cells given as a zipper,
    and a state for each margin. -/
structure AState (m n : Nat) where
  q : Fin m
  t : Tape n
  aL : Nat
  aR : Nat

/-- What a step of the system gives. -/
inductive ARes (m n : Nat) where
  | halted
  | never
  | next (σ : AState m n)

/-- One step of the system: an instruction on the cells given, and with it,
    if the head leaves them, the answer of that margin. -/
def astep (M : TM m n) (ansL ansR : Nat → Fin m → Ans m) (σ : AState m n) : ARes m n :=
  match M.trans σ.q σ.t.head with
  | .halt => .halted
  | .step w d q' =>
    match d with
    | .R =>
      match σ.t.right with
      | x :: xs => .next ⟨q', ⟨w :: σ.t.left, x, xs⟩, σ.aL, σ.aR⟩
      | [] =>
        match ansR σ.aR q' with
        | .halts => .halted
        | .never => .never
        | .returns r a' => .next ⟨r, ⟨σ.t.left, w, []⟩, σ.aL, a'⟩
    | .L =>
      match σ.t.left with
      | x :: xs => .next ⟨q', ⟨xs, x, w :: σ.t.right⟩, σ.aL, σ.aR⟩
      | [] =>
        match ansL σ.aL q' with
        | .halts => .halted
        | .never => .never
        | .returns r a' => .next ⟨r, ⟨[], w, σ.t.right⟩, a', σ.aR⟩

/-- Up to `k` steps of the system. -/
def arun (M : TM m n) (ansL ansR : Nat → Fin m → Ans m) : Nat → AState m n → ARes m n
  | 0, σ => .next σ
  | k + 1, σ =>
    match astep M ansL ansR σ with
    | .next σ' => arun M ansL ansR k σ'
    | .halted => .halted
    | .never => .never

/-- The configuration `c` is in the state `σ` of the system: the head is on
    the cells given, they hold the zipper, and each margin is in its state. -/
structure Rel {M : TM m n} (SL : Side M.reflect) (SR : Side M) (σ : AState m n)
    (c : PConf m n) : Prop where
  q : c.q = σ.q
  head : c.f c.p = σ.t.head
  left : ∀ i : Nat, i < σ.t.left.length → c.f (c.p - 1 - i) = σ.t.left.getD i (blank n)
  right : ∀ i : Nat, i < σ.t.right.length → c.f (c.p + 1 + i) = σ.t.right.getD i (blank n)
  hR : SR.Holds σ.aR c.f (c.p + 1 + σ.t.right.length)
  hL : SL.Holds σ.aL (fun x => c.f (-x)) (-(c.p - 1 - σ.t.left.length))

omit [NeZero n] in
theorem astep_halt {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {σ : AState m n}
    (h : M.trans σ.q σ.t.head = .halt) : astep M ansL ansR σ = .halted := by
  simp only [astep, h]

omit [NeZero n] in
theorem astep_R_cons {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {σ : AState m n}
    {w x : Fin n} {xs : List (Fin n)} {q' : Fin m} (h : M.trans σ.q σ.t.head = .step w .R q')
    (hr : σ.t.right = x :: xs) :
    astep M ansL ansR σ = .next ⟨q', ⟨w :: σ.t.left, x, xs⟩, σ.aL, σ.aR⟩ := by
  simp only [astep, h, hr]

omit [NeZero n] in
theorem astep_R_nil {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {σ : AState m n}
    {w : Fin n} {q' : Fin m} (h : M.trans σ.q σ.t.head = .step w .R q') (hr : σ.t.right = []) :
    astep M ansL ansR σ =
      match ansR σ.aR q' with
      | .halts => .halted
      | .never => .never
      | .returns r a' => .next ⟨r, ⟨σ.t.left, w, []⟩, σ.aL, a'⟩ := by
  simp only [astep, h, hr]

omit [NeZero n] in
theorem astep_L_cons {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {σ : AState m n}
    {w x : Fin n} {xs : List (Fin n)} {q' : Fin m} (h : M.trans σ.q σ.t.head = .step w .L q')
    (hl : σ.t.left = x :: xs) :
    astep M ansL ansR σ = .next ⟨q', ⟨xs, x, w :: σ.t.right⟩, σ.aL, σ.aR⟩ := by
  simp only [astep, h, hl]

omit [NeZero n] in
theorem astep_L_nil {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {σ : AState m n}
    {w : Fin n} {q' : Fin m} (h : M.trans σ.q σ.t.head = .step w .L q') (hl : σ.t.left = []) :
    astep M ansL ansR σ =
      match ansL σ.aL q' with
      | .halts => .halted
      | .never => .never
      | .returns r a' => .next ⟨r, ⟨[], w, σ.t.right⟩, a', σ.aR⟩ := by
  simp only [astep, h, hl]

/-- What one step of the system says of the run. -/
theorem rel_step {M : TM m n} (SL : Side M.reflect) (SR : Side M) {σ : AState m n}
    {c : PConf m n} (h : Rel SL SR σ c) :
    match astep M SL.ans SR.ans σ with
    | .halted => ∃ j, halting M (iter M j c)
    | .never => ∀ j, ¬ halting M (iter M j c)
    | .next σ' => ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
        Rel SL SR σ' (iter M (j + 1) c) := by
  cases hM : M.trans σ.q σ.t.head with
  | halt =>
    rw [astep_halt hM]
    refine ⟨0, ?_⟩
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
    have hqn : (next M c).q = q' := next_q_of_step hM'
    have hne : ∀ x, x ≠ c.p → (next M c).f x = c.f x := fun x hx => next_f_of_ne M c hx
    have hR1 : SR.Holds σ.aR (next M c).f (c.p + 1 + σ.t.right.length) :=
      SR.ext _ _ _ _ (fun x hx => (hne x (by omega)).symm) h.hR
    have hL1 : SL.Holds σ.aL (fun x => (next M c).f (-x)) (-(c.p - 1 - σ.t.left.length)) :=
      SL.ext _ _ _ _ (fun x hx => (hne (-x) (by omega)).symm) h.hL
    have h0 : ∀ i, i ≤ 0 → ¬ halting M (iter M i c) := fun i hi => by
      have e : i = 0 := by omega
      rw [e]
      exact hnh
    have hleft := h.left
    have hright := h.right
    cases d with
    | R =>
      have hd : Dir.R.delta = 1 := rfl
      cases hr : σ.t.right with
      | cons x xs =>
        rw [astep_R_cons hM hr]
        rw [hr] at hright hR1
        rw [List.length_cons] at hright hR1
        refine ⟨0, h0, hqn, ?_, ?_, ?_, ?_, ?_⟩
        · show (next M c).f (next M c).p = x
          have e : (next M c).p = c.p + 1 + ((0 : Nat) : Int) := by omega
          rw [e, hne _ (by omega), hright 0 (by omega), List.getD_cons_zero]
        · intro i hi
          show (next M c).f ((next M c).p - 1 - i) = (w :: σ.t.left).getD i (blank n)
          cases i with
          | zero =>
            have e : (next M c).p - 1 - ((0 : Nat) : Int) = c.p := by omega
            rw [e, hself, List.getD_cons_zero]
          | succ i =>
            have hi' : i + 1 < σ.t.left.length + 1 := hi
            have e : (next M c).p - 1 - ((i + 1 : Nat) : Int) = c.p - 1 - (i : Int) := by omega
            rw [e, hne _ (by omega), List.getD_cons_succ]
            exact hleft i (by omega)
        · intro i hi
          have hi' : i < xs.length := hi
          show (next M c).f ((next M c).p + 1 + i) = xs.getD i (blank n)
          have e : (next M c).p + 1 + (i : Int) = c.p + 1 + ((i + 1 : Nat) : Int) := by omega
          rw [e, hne _ (by omega), hright (i + 1) (by omega), List.getD_cons_succ]
        · show SR.Holds σ.aR (next M c).f ((next M c).p + 1 + (xs.length : Nat))
          have e : (next M c).p + 1 + (xs.length : Int) = c.p + 1 + ((xs.length + 1 : Nat) : Int) := by
            omega
          rw [e]
          exact hR1
        · show SL.Holds σ.aL (fun x => (next M c).f (-x))
            (-((next M c).p - 1 - ((σ.t.left.length + 1 : Nat) : Int)))
          have e : (next M c).p - 1 - ((σ.t.left.length + 1 : Nat) : Int) =
              c.p - 1 - (σ.t.left.length : Int) := by omega
          rw [e]
          exact hL1
      | nil =>
        rw [astep_R_nil hM hr]
        rw [hr] at hR1
        have hH : SR.Holds σ.aR (next M c).f (next M c).p := by
          have e : (next M c).p = c.p + 1 + ((([] : List (Fin n)).length : Nat) : Int) := by
            show (next M c).p = c.p + 1 + ((0 : Nat) : Int)
            omega
          rw [e]
          exact hR1
        have hent : entryB M (next M c).q = true := by
          rw [hqn]
          exact entry_of_step hM'
        have hs := SR.sound σ.aR (next M c) hH hent
        rw [hqn] at hs
        cases ha : SR.ans σ.aR q' with
        | halts =>
          rw [ha] at hs
          obtain ⟨j, hj⟩ := hs
          exact ⟨j + 1, by rw [iter_succ']; exact hj⟩
        | never =>
          rw [ha] at hs
          intro j
          cases j with
          | zero => exact hnh
          | succ j =>
            rw [iter_succ']
            exact hs j
        | returns r a' =>
          rw [ha] at hs
          obtain ⟨j, h1, h2, h3, h4, h5⟩ := hs
          refine ⟨j + 1, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => exact hnh
            | succ i =>
              rw [iter_succ']
              exact h1 i (by omega)
          · rw [iter_succ']
            refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩
            · show (iter M (j + 1) (next M c)).f (iter M (j + 1) (next M c)).p = w
              rw [h3, h5 _ (by omega)]
              have e : (next M c).p - 1 = c.p := by omega
              rw [e]
              exact hself
            · intro i hi
              show (iter M (j + 1) (next M c)).f ((iter M (j + 1) (next M c)).p - 1 - i) =
                σ.t.left.getD i (blank n)
              rw [h3, h5 _ (by omega), hne _ (by omega)]
              have e : (next M c).p - 1 - 1 - (i : Int) = c.p - 1 - i := by omega
              rw [e]
              exact hleft i hi
            · intro i hi
              exact absurd hi (Nat.not_lt_zero i)
            · show SR.Holds a' (iter M (j + 1) (next M c)).f
                ((iter M (j + 1) (next M c)).p + 1 + ((0 : Nat) : Int))
              have e : (iter M (j + 1) (next M c)).p + 1 + ((0 : Nat) : Int) = (next M c).p := by
                omega
              rw [e]
              exact h4
            · show SL.Holds σ.aL (fun x => (iter M (j + 1) (next M c)).f (-x))
                (-((iter M (j + 1) (next M c)).p - 1 - (σ.t.left.length : Int)))
              have e : (iter M (j + 1) (next M c)).p - 1 - (σ.t.left.length : Int) =
                  c.p - 1 - (σ.t.left.length : Int) := by omega
              rw [e]
              exact SL.ext _ _ _ _ (fun x hx => (h5 (-x) (by omega)).symm) hL1
    | L =>
      have hd : Dir.L.delta = -1 := rfl
      cases hl : σ.t.left with
      | cons x xs =>
        rw [astep_L_cons hM hl]
        rw [hl] at hleft hL1
        rw [List.length_cons] at hleft hL1
        refine ⟨0, h0, hqn, ?_, ?_, ?_, ?_, ?_⟩
        · show (next M c).f (next M c).p = x
          have e : (next M c).p = c.p - 1 - ((0 : Nat) : Int) := by omega
          rw [e, hne _ (by omega), hleft 0 (by omega), List.getD_cons_zero]
        · intro i hi
          have hi' : i < xs.length := hi
          show (next M c).f ((next M c).p - 1 - i) = xs.getD i (blank n)
          have e : (next M c).p - 1 - (i : Int) = c.p - 1 - ((i + 1 : Nat) : Int) := by omega
          rw [e, hne _ (by omega), hleft (i + 1) (by omega), List.getD_cons_succ]
        · intro i hi
          show (next M c).f ((next M c).p + 1 + i) = (w :: σ.t.right).getD i (blank n)
          cases i with
          | zero =>
            have e : (next M c).p + 1 + ((0 : Nat) : Int) = c.p := by omega
            rw [e, hself, List.getD_cons_zero]
          | succ i =>
            have hi' : i + 1 < σ.t.right.length + 1 := hi
            have e : (next M c).p + 1 + ((i + 1 : Nat) : Int) = c.p + 1 + (i : Int) := by omega
            rw [e, hne _ (by omega), List.getD_cons_succ]
            exact hright i (by omega)
        · show SR.Holds σ.aR (next M c).f
            ((next M c).p + 1 + ((σ.t.right.length + 1 : Nat) : Int))
          have e : (next M c).p + 1 + ((σ.t.right.length + 1 : Nat) : Int) =
              c.p + 1 + (σ.t.right.length : Int) := by omega
          rw [e]
          exact hR1
        · show SL.Holds σ.aL (fun x => (next M c).f (-x))
            (-((next M c).p - 1 - (xs.length : Int)))
          have e : (next M c).p - 1 - (xs.length : Int) =
              c.p - 1 - ((xs.length + 1 : Nat) : Int) := by omega
          rw [e]
          exact hL1
      | nil =>
        rw [astep_L_nil hM hl]
        rw [hl] at hL1
        have hH : SL.Holds σ.aL (fun x => (next M c).f (-x)) (-(next M c).p) := by
          have e : -(next M c).p = -(c.p - 1 - ((([] : List (Fin n)).length : Nat) : Int)) := by
            show -(next M c).p = -(c.p - 1 - ((0 : Nat) : Int))
            omega
          rw [e]
          exact hL1
        have hM2 : M.reflect.trans c.q (c.f c.p) = .step w .R q' := by
          show (match M.trans c.q (c.f c.p) with
            | .halt => Action.halt
            | .step w d q' => Action.step w d.flip q') = _
          rw [hM']
          rfl
        have hent : entryB M.reflect (next M c).q = true := by
          rw [hqn]
          exact entry_of_step hM2
        have hs := SL.sound_left σ.aL (next M c) hH hent
        rw [hqn] at hs
        cases ha : SL.ans σ.aL q' with
        | halts =>
          rw [ha] at hs
          obtain ⟨j, hj⟩ := hs
          exact ⟨j + 1, by rw [iter_succ']; exact hj⟩
        | never =>
          rw [ha] at hs
          intro j
          cases j with
          | zero => exact hnh
          | succ j =>
            rw [iter_succ']
            exact hs j
        | returns r a' =>
          rw [ha] at hs
          obtain ⟨j, h1, h2, h3, h4, h5⟩ := hs
          refine ⟨j + 1, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => exact hnh
            | succ i =>
              rw [iter_succ']
              exact h1 i (by omega)
          · rw [iter_succ']
            refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩
            · show (iter M (j + 1) (next M c)).f (iter M (j + 1) (next M c)).p = w
              rw [h3, h5 _ (by omega)]
              have e : (next M c).p + 1 = c.p := by omega
              rw [e]
              exact hself
            · intro i hi
              exact absurd hi (Nat.not_lt_zero i)
            · intro i hi
              show (iter M (j + 1) (next M c)).f ((iter M (j + 1) (next M c)).p + 1 + i) =
                σ.t.right.getD i (blank n)
              rw [h3, h5 _ (by omega), hne _ (by omega)]
              have e : (next M c).p + 1 + 1 + (i : Int) = c.p + 1 + i := by omega
              rw [e]
              exact hright i hi
            · show SR.Holds σ.aR (iter M (j + 1) (next M c)).f
                ((iter M (j + 1) (next M c)).p + 1 + (σ.t.right.length : Int))
              have e : (iter M (j + 1) (next M c)).p + 1 + (σ.t.right.length : Int) =
                  c.p + 1 + (σ.t.right.length : Int) := by omega
              rw [e]
              exact SR.ext _ _ _ _ (fun x hx => (h5 x (by omega)).symm) hR1
            · show SL.Holds a' (fun x => (iter M (j + 1) (next M c)).f (-x))
                (-((iter M (j + 1) (next M c)).p - 1 - ((0 : Nat) : Int)))
              have e : -((iter M (j + 1) (next M c)).p - 1 - ((0 : Nat) : Int)) =
                  -(next M c).p := by omega
              rw [e]
              exact h4

omit [NeZero n] in
theorem arun_succ_next {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {k : Nat}
    {σ σ' : AState m n} (h : astep M ansL ansR σ = .next σ') :
    arun M ansL ansR (k + 1) σ = arun M ansL ansR k σ' := by
  simp only [arun, h]

omit [NeZero n] in
theorem arun_succ_halted {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {k : Nat}
    {σ : AState m n} (h : astep M ansL ansR σ = .halted) :
    arun M ansL ansR (k + 1) σ = .halted := by
  simp only [arun, h]

omit [NeZero n] in
theorem arun_succ_never {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {k : Nat}
    {σ : AState m n} (h : astep M ansL ansR σ = .never) :
    arun M ansL ansR (k + 1) σ = .never := by
  simp only [arun, h]

omit [NeZero n] in
theorem arun_add (M : TM m n) (ansL ansR : Nat → Fin m → Ans m) :
    ∀ (a b : Nat) (σ : AState m n),
      arun M ansL ansR (a + b) σ =
        match arun M ansL ansR a σ with
        | .next σ' => arun M ansL ansR b σ'
        | .halted => .halted
        | .never => .never
  | 0, b, σ => by
    rw [Nat.zero_add]
    rfl
  | a + 1, b, σ => by
    rw [Nat.add_right_comm a 1 b]
    cases hs : astep M ansL ansR σ with
    | halted => rw [arun_succ_halted hs, arun_succ_halted hs]
    | never => rw [arun_succ_never hs, arun_succ_never hs]
    | next σ1 =>
      rw [arun_succ_next hs, arun_succ_next hs]
      exact arun_add M ansL ansR a b σ1

/-- What the system's result after `k` steps says of the run from `c`. -/
def Sem {M : TM m n} (SL : Side M.reflect) (SR : Side M) (c : PConf m n) (k : Nat) :
    ARes m n → Prop
  | .halted => ∃ j, halting M (iter M j c)
  | .never => ∀ j, ¬ halting M (iter M j c)
  | .next σ' => ∃ j, k ≤ j ∧ (∀ i, i < j → ¬ halting M (iter M i c)) ∧
      Rel SL SR σ' (iter M j c)

/-- The system follows the run. -/
theorem rel_run {M : TM m n} (SL : Side M.reflect) (SR : Side M) :
    ∀ (k : Nat) (σ : AState m n) (c : PConf m n), Rel SL SR σ c →
      Sem SL SR c k (arun M SL.ans SR.ans k σ)
  | 0, σ, c, h => ⟨0, Nat.le_refl 0, fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | k + 1, σ, c, h => by
    have hs := rel_step SL SR h
    cases ha : astep M SL.ans SR.ans σ with
    | halted =>
      rw [ha] at hs
      rw [arun_succ_halted ha]
      exact hs
    | never =>
      rw [ha] at hs
      rw [arun_succ_never ha]
      exact hs
    | next σ1 =>
      rw [ha] at hs
      obtain ⟨j0, h1, h2⟩ := hs
      rw [arun_succ_next ha]
      have ih := rel_run SL SR k σ1 _ h2
      cases hr : arun M SL.ans SR.ans k σ1 with
      | halted =>
        rw [hr] at ih
        obtain ⟨j, hj⟩ := ih
        exact ⟨j + (j0 + 1), by rw [iter_add]; exact hj⟩
      | never =>
        rw [hr] at ih
        intro j
        by_cases hj : j ≤ j0
        · exact h1 j hj
        · have e : j = (j - (j0 + 1)) + (j0 + 1) := by omega
          rw [e, iter_add]
          exact ih _
      | next σ' =>
        rw [hr] at ih
        obtain ⟨j, hj, h3, h4⟩ := ih
        refine ⟨j + (j0 + 1), by omega, fun i hi => ?_, by rw [iter_add]; exact h4⟩
        by_cases hi0 : i ≤ j0
        · exact h1 i hi0
        · have e : i = (i - (j0 + 1)) + (j0 + 1) := by omega
          rw [e, iter_add]
          exact h3 _ (by omega)

/-! ## Counting the states of the system -/

/-- A list of symbols as a number in base `n`. -/
def encList : List (Fin n) → Nat
  | [] => 0
  | x :: xs => x.val + n * encList xs

omit [NeZero n] in
theorem encList_lt : ∀ l : List (Fin n), encList l < n ^ l.length
  | [] => Nat.lt_succ_self 0
  | x :: xs => by
    show x.val + n * encList xs < n ^ (xs.length + 1)
    have h1 := x.isLt
    have h2 : encList xs + 1 ≤ n ^ xs.length := encList_lt xs
    have h3 : n * (encList xs + 1) ≤ n * n ^ xs.length := Nat.mul_le_mul_left n h2
    rw [Nat.mul_succ] at h3
    rw [Nat.pow_succ']
    omega

theorem mul_add_lt {a A b B : Nat} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  rw [Nat.succ_mul] at h
  omega

theorem mul_add_inj {a a' b b' B : Nat} (hb : b < B) (hb' : b' < B)
    (h : a * B + b = a' * B + b') : a = a' ∧ b = b' := by
  have hB : 0 < B := by omega
  have e1 : b = b' := by
    have := congrArg (· % B) h
    simp only [Nat.mul_add_mod_self_right] at this
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at this
    exact this
  have e2 : a = a' := by
    rw [e1] at h
    have h' : a * B = a' * B := by omega
    exact Nat.eq_of_mul_eq_mul_right hB h'
  exact ⟨e2, e1⟩

omit [NeZero n] in
theorem encList_inj : ∀ l l' : List (Fin n), l.length = l'.length → encList l = encList l' →
    l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | x :: xs, y :: ys, hl, he => by
    have he' : encList xs * n + x.val = encList ys * n + y.val := by
      have : x.val + n * encList xs = y.val + n * encList ys := he
      rw [Nat.mul_comm (encList xs), Nat.mul_comm (encList ys)]
      omega
    obtain ⟨e1, e2⟩ := mul_add_inj x.isLt y.isLt he'
    have hl' : xs.length = ys.length := Nat.succ.inj hl
    rw [Fin.ext e2, encList_inj xs ys hl' e1]

/-- A state of the system as a number. -/
def acode (h sL sR : Nat) (σ : AState m n) : Nat :=
  ((((encList (σ.t.left ++ σ.t.head :: σ.t.right)) * h + σ.t.left.length) * m + σ.q.val) * sL
    + σ.aL) * sR + σ.aR

/-- The state is on `h` cells and its margin states are below `sL` and `sR`. -/
def Fits (h sL sR : Nat) (σ : AState m n) : Prop :=
  σ.t.left.length + 1 + σ.t.right.length = h ∧ σ.aL < sL ∧ σ.aR < sR

omit [NeZero n] in
theorem acode_lt {h sL sR : Nat} {σ : AState m n} (hf : Fits h sL sR σ) :
    acode h sL sR σ < n ^ h * h * m * sL * sR := by
  obtain ⟨hw, hl, hr⟩ := hf
  have h1 : encList (σ.t.left ++ σ.t.head :: σ.t.right) < n ^ h := by
    have := encList_lt (σ.t.left ++ σ.t.head :: σ.t.right)
    rw [List.length_append, List.length_cons] at this
    have e : σ.t.left.length + (σ.t.right.length + 1) = h := by omega
    rw [e] at this
    exact this
  exact mul_add_lt (mul_add_lt (mul_add_lt (mul_add_lt h1 (by omega)) σ.q.isLt) hl) hr

omit [NeZero n] in
theorem acode_inj {h sL sR : Nat} {σ σ' : AState m n} (hf : Fits h sL sR σ)
    (hf' : Fits h sL sR σ') (he : acode h sL sR σ = acode h sL sR σ') : σ = σ' := by
  obtain ⟨hw, hl, hr⟩ := hf
  obtain ⟨hw', hl', hr'⟩ := hf'
  obtain ⟨e1, eR⟩ := mul_add_inj hr hr' he
  obtain ⟨e2, eL⟩ := mul_add_inj hl hl' e1
  obtain ⟨e3, eq⟩ := mul_add_inj σ.q.isLt σ'.q.isLt e2
  obtain ⟨e4, ep⟩ := mul_add_inj (show σ.t.left.length < h by omega)
    (show σ'.t.left.length < h by omega) e3
  have hlen : (σ.t.left ++ σ.t.head :: σ.t.right).length =
      (σ'.t.left ++ σ'.t.head :: σ'.t.right).length := by
    rw [List.length_append, List.length_append, List.length_cons, List.length_cons]
    omega
  obtain ⟨el, er⟩ := List.append_inj (encList_inj _ _ hlen e4) ep
  obtain ⟨eh, er'⟩ := List.cons.inj er
  obtain ⟨q, ⟨l, hd, r⟩, aL, aR⟩ := σ
  obtain ⟨q', ⟨l', hd', r'⟩, aL', aR'⟩ := σ'
  simp only at el eh er' eL eR eq
  rw [Fin.ext eq, el, eh, er', eL, eR]

omit [NeZero n] in
/-- A step of the system stays on the same number of cells. -/
theorem astep_width {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {σ σ' : AState m n}
    (h : astep M ansL ansR σ = .next σ') :
    σ'.t.left.length + 1 + σ'.t.right.length = σ.t.left.length + 1 + σ.t.right.length := by
  cases hM : M.trans σ.q σ.t.head with
  | halt =>
    rw [astep_halt hM] at h
    exact nomatch h
  | step w d q' =>
    cases d with
    | R =>
      cases hr : σ.t.right with
      | cons x xs =>
        rw [astep_R_cons hM hr] at h
        injection h with e
        rw [← e]
        show (σ.t.left.length + 1) + 1 + xs.length = σ.t.left.length + 1 + (xs.length + 1)
        omega
      | nil =>
        rw [astep_R_nil hM hr] at h
        cases ha : ansR σ.aR q' with
        | halts => rw [ha] at h; exact nomatch h
        | never => rw [ha] at h; exact nomatch h
        | returns r a' =>
          rw [ha] at h
          injection h with e
          rw [← e]
    | L =>
      cases hl : σ.t.left with
      | cons x xs =>
        rw [astep_L_cons hM hl] at h
        injection h with e
        rw [← e]
        show xs.length + 1 + (σ.t.right.length + 1) = (xs.length + 1) + 1 + σ.t.right.length
        omega
      | nil =>
        rw [astep_L_nil hM hl] at h
        cases ha : ansL σ.aL q' with
        | halts => rw [ha] at h; exact nomatch h
        | never => rw [ha] at h; exact nomatch h
        | returns r a' =>
          rw [ha] at h
          injection h with e
          rw [← e]

omit [NeZero n] in
theorem arun_width {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} :
    ∀ (k : Nat) (σ σ' : AState m n), arun M ansL ansR k σ = .next σ' →
      σ'.t.left.length + 1 + σ'.t.right.length = σ.t.left.length + 1 + σ.t.right.length
  | 0, σ, σ', h => by
    have e : ARes.next σ = ARes.next σ' := h
    injection e with e
    rw [e]
  | k + 1, σ, σ', h => by
    cases hs : astep M ansL ansR σ with
    | halted =>
      rw [arun_succ_halted hs] at h
      exact nomatch h
    | never =>
      rw [arun_succ_never hs] at h
      exact nomatch h
    | next σ1 =>
      rw [arun_succ_next hs] at h
      rw [arun_width k σ1 σ' h, astep_width hs]

/-! ## The decision -/

omit [NeZero n] in
theorem arun_next_of_le {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {b : Nat}
    {σ σ' : AState m n} (h : arun M ansL ansR b σ = .next σ') {a : Nat} (hab : a ≤ b) :
    ∃ σ'', arun M ansL ansR a σ = .next σ'' := by
  have e : b = a + (b - a) := by omega
  rw [e, arun_add] at h
  cases ha : arun M ansL ansR a σ with
  | halted => rw [ha] at h; exact nomatch h
  | never => rw [ha] at h; exact nomatch h
  | next σ'' => exact ⟨σ'', rfl⟩

omit [NeZero n] in
theorem arun_cycle_mul {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {d : Nat}
    {σ : AState m n} (h : arun M ansL ansR d σ = .next σ) :
    ∀ r, arun M ansL ansR (r * d) σ = .next σ
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | r + 1 => by
    rw [Nat.succ_mul, arun_add, arun_cycle_mul h r]
    exact h

omit [NeZero n] in
/-- A system that is in the same state at two times goes on for ever. -/
theorem arun_cycle {M : TM m n} {ansL ansR : Nat → Fin m → Ans m} {i j : Nat}
    {σ0 σ : AState m n} (hi : arun M ansL ansR i σ0 = .next σ)
    (hj : arun M ansL ansR j σ0 = .next σ) (hij : i < j) (k : Nat) :
    ∃ σ', arun M ansL ansR k σ0 = .next σ' := by
  have hd : arun M ansL ansR (j - i) σ = .next σ := by
    have e : j = i + (j - i) := by omega
    rw [e, arun_add, hi] at hj
    exact hj
  have hK : arun M ansL ansR (i + k * (j - i)) σ0 = .next σ := by
    rw [arun_add, hi]
    exact arun_cycle_mul hd k
  have hle : k ≤ i + k * (j - i) := by
    have := Nat.le_mul_of_pos_right k (show 0 < j - i by omega)
    omega
  exact arun_next_of_le hK hle

/-- The state of the system at the start: the tape given, blank margins. -/
def init (q : Fin m) (t : Tape n) : AState m n :=
  ⟨q, t, 0, 0⟩

/-- Follow the system from the tape given for as many steps as it has
    states. -/
def adecide (ansL ansR : Nat → Fin m → Ans m) (sL sR : Nat) (M : TM m n) (q : Fin m)
    (t : Tape n) : Bool :=
  match arun M ansL ansR (n ^ Absorb.width t * Absorb.width t * m * sL * sR) (init q t) with
  | .halted => true
  | .never => false
  | .next _ => false

theorem rel_init {M : TM m n} (SL : Side M.reflect) (SR : Side M) (q : Fin m) (t : Tape n) :
    Rel SL SR (init q t) (PConf.ofTape q 0 t) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show t.cell 0 0 = t.head
    exact Tape.cell_self t 0
  · intro i hi
    show t.cell 0 (0 - 1 - i) = t.left.getD i (blank n)
    unfold Tape.cell
    rw [if_neg (by omega), if_pos (by omega)]
    have e : (0 - (0 - 1 - (i : Int)) - 1).toNat = i := by omega
    rw [e]
  · intro i hi
    show t.cell 0 (0 + 1 + i) = t.right.getD i (blank n)
    unfold Tape.cell
    rw [if_neg (by omega), if_neg (by omega)]
    have e : (0 + 1 + (i : Int) - 0 - 1).toNat = i := by omega
    rw [e]
  · exact SR.blank _ _ fun x hx => t.cell_right 0 x (by
      have hx' : (0 : Int) + 1 + (t.right.length : Int) ≤ x := hx
      omega)
  · refine SL.blank _ _ fun x hx => ?_
    show t.cell 0 (-x) = blank n
    have hx' : -((0 : Int) - 1 - (t.left.length : Int)) ≤ x := hx
    exact t.cell_left 0 (-x) (by omega)

/-- With a side known through finitely many states on the left and on the
    right, the machine is decided by following the system. -/
theorem decided_of_sides {M : TM m n} (SL : Side M.reflect) (SR : Side M) :
    MachineDecidedBy M (adecide SL.ans SR.ans SL.size SR.size M) := by
  intro q t
  have hrel := rel_init SL SR q t
  have hfit : ∀ k σ, arun M SL.ans SR.ans k (init q t) = .next σ →
      Fits (Absorb.width t) SL.size SR.size σ := by
    intro k σ hσ
    have hsem := rel_run SL SR k (init q t) _ hrel
    rw [hσ] at hsem
    obtain ⟨j, _, _, hr⟩ := hsem
    exact ⟨arun_width k _ σ hσ, SL.lt _ _ _ hr.hL, SR.lt _ _ _ hr.hR⟩
  constructor
  · intro hd
    have hsem := rel_run SL SR (n ^ Absorb.width t * Absorb.width t * m * SL.size * SR.size)
      (init q t) _ hrel
    cases hr : arun M SL.ans SR.ans
        (n ^ Absorb.width t * Absorb.width t * m * SL.size * SR.size) (init q t) with
    | halted =>
      rw [hr] at hsem
      obtain ⟨j, hj⟩ := hsem
      exact ⟨j + 1, PConf.run_of_halting M j q t 0 hj⟩
    | never =>
      simp only [adecide, hr] at hd
      exact Bool.noConfusion hd
    | next σ' =>
      simp only [adecide, hr] at hd
      exact Bool.noConfusion hd
  · rintro ⟨k, hk⟩
    obtain ⟨T, hT⟩ := PConf.halting_of_run M k q t 0 hk
    have hsem := rel_run SL SR (n ^ Absorb.width t * Absorb.width t * m * SL.size * SR.size)
      (init q t) _ hrel
    cases hr : arun M SL.ans SR.ans
        (n ^ Absorb.width t * Absorb.width t * m * SL.size * SR.size) (init q t) with
    | halted => simp only [adecide, hr]
    | never =>
      rw [hr] at hsem
      exact absurd hT (hsem T)
    | next σN =>
      exfalso
      have hex : ∀ k, k ≤ n ^ Absorb.width t * Absorb.width t * m * SL.size * SR.size →
          ∃ σ, arun M SL.ans SR.ans k (init q t) = .next σ := fun k hk => arun_next_of_le hr hk
      have hf : ∀ k σ, arun M SL.ans SR.ans k (init q t) = .next σ →
          (match arun M SL.ans SR.ans k (init q t) with
            | .next σ => acode (Absorb.width t) SL.size SR.size σ
            | .halted => 0
            | .never => 0) = acode (Absorb.width t) SL.size SR.size σ := by
        intro k σ hσ
        rw [hσ]
      obtain ⟨i, j, hij, hj, he⟩ := exists_repeat_nat
        (n ^ Absorb.width t * Absorb.width t * m * SL.size * SR.size)
        (fun k => match arun M SL.ans SR.ans k (init q t) with
          | .next σ => acode (Absorb.width t) SL.size SR.size σ
          | .halted => 0
          | .never => 0)
        (fun k hk => by
          obtain ⟨σ, hσ⟩ := hex k hk
          show (match arun M SL.ans SR.ans k (init q t) with
            | .next σ => acode (Absorb.width t) SL.size SR.size σ
            | .halted => 0
            | .never => 0) < _
          rw [hf k σ hσ]
          exact acode_lt (hfit k σ hσ))
      obtain ⟨σi, hσi⟩ := hex i (by omega)
      obtain ⟨σj, hσj⟩ := hex j hj
      have he' : acode (Absorb.width t) SL.size SR.size σi =
          acode (Absorb.width t) SL.size SR.size σj := by
        rw [← hf i σi hσi, ← hf j σj hσj]
        exact he
      have heq : σi = σj := acode_inj (hfit i σi hσi) (hfit j σj hσj) he'
      rw [← heq] at hσj
      obtain ⟨σ', hσ'⟩ := arun_cycle hσi hσj hij (T + 1)
      have hsemT := rel_run SL SR (T + 1) (init q t) _ hrel
      rw [hσ'] at hsemT
      obtain ⟨j', hj', hno, _⟩ := hsemT
      exact hno T (by omega) hT

/-! ## A typing as a side -/

/-- The types a margin has between visits: the type of the empty word, and
    with a type those its answers give to the states that enter the side.
    Each of those states may enter each of those types. -/
structure Reach (M : TM m n) (tb : Table m n) (top : List Bool) : Prop where
  zero : top.getD 0 false = true
  ent : ∀ (t : Nat) (q : Fin m), top.getD t false = true → entryB M q = true →
    tb.entAt t q = true
  next : ∀ (t : Nat) (q r : Fin m) (t' : Nat), top.getD t false = true → entryB M q = true →
    tb.ansAt t q = .returns r t' → top.getD t' false = true

theorem lt_of_getD_true : ∀ (l : List Bool) (i : Nat), l.getD i false = true → i < l.length
  | [], i, h => by
    rw [List.getD_nil] at h
    exact Bool.noConfusion h
  | _ :: _, 0, _ => Nat.succ_pos _
  | _ :: l, i + 1, h => by
    rw [List.getD_cons_succ] at h
    exact Nat.succ_lt_succ (lt_of_getD_true l i h)

theorem rep_start (c : PConf m n) (w : List (Fin n))
    (hf : ∀ i : Nat, c.f (c.p + i) = w.getD i (blank n)) : Rep c.p c c.q (start w) := by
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

/-- A typing that passes both checks is a side: the states of the margin are
    its types. -/
def typedSide {M : TM m n} {tb : Table m n} {F K : Nat} {top : List Bool}
    (hC : Consistent M tb F) (hG : Grounded M tb F K) (hR : Reach M tb top) : Side M where
  size := top.length
  ans := tb.ansAt
  Holds a f P := top.getD a false = true ∧
    ∃ w, typeOf tb w = some a ∧ ∀ i : Nat, f (P + i) = w.getD i (blank n)
  lt a _ _ h := lt_of_getD_true top a h.1
  blank f P h := ⟨hR.zero, [], rfl, fun i => by
    rw [List.getD_nil]
    exact h _ (by omega)⟩
  ext a f g P h := fun ⟨h1, w, h2, h3⟩ => ⟨h1, w, h2, fun i => by
    rw [← h _ (by omega)]
    exact h3 i⟩
  sound a c := by
    rintro ⟨htop, w, hw, hf⟩ hq
    have hent := hR.ent a c.q htop hq
    have hrep := rep_start c w hf
    have hL := lemma1 hC
    cases ha : tb.ansAt a c.q with
    | halts =>
      show ∃ j, halting M (iter M j c)
      obtain ⟨N, hN⟩ := lemma2 hC hG hw hent (by rw [ha]; exact fun h => nomatch h)
      cases hN with
      | inl hN =>
        obtain ⟨j, _, hj⟩ := run_halt N c c.q _ hrep hN
        exact ⟨j, hj⟩
      | inr hN =>
        obtain ⟨r, w', hN⟩ := hN
        obtain ⟨t', _, h2⟩ := (hL N w a c.q hw hent).2 r w' hN
        rw [ha] at h2
        exact nomatch h2
    | never =>
      show ∀ j, ¬ halting M (iter M j c)
      intro j hj
      cases hv : vrun M (j + 1) c.q (start w) with
      | halt =>
        have h2 := (hL (j + 1) w a c.q hw hent).1 hv
        rw [ha] at h2
        exact nomatch h2
      | back r w' =>
        obtain ⟨t', _, h2⟩ := (hL (j + 1) w a c.q hw hent).2 r w' hv
        rw [ha] at h2
        exact nomatch h2
      | more q' t' =>
        exact (run_more (j + 1) c c.q _ hrep q' t' hv).1 j (Nat.lt_succ_self j) hj
    | returns r a' =>
      show ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
        (iter M (j + 1) c).q = r ∧ (iter M (j + 1) c).p = c.p - 1 ∧
        (top.getD a' false = true ∧ ∃ w, typeOf tb w = some a' ∧
          ∀ i : Nat, (iter M (j + 1) c).f (c.p + i) = w.getD i (blank n)) ∧
        ∀ x, x < c.p → (iter M (j + 1) c).f x = c.f x
      obtain ⟨N, hN⟩ := lemma2 hC hG hw hent (by rw [ha]; exact fun h => nomatch h)
      cases hN with
      | inl hN =>
        have h2 := (hL N w a c.q hw hent).1 hN
        rw [ha] at h2
        exact nomatch h2
      | inr hN =>
        obtain ⟨r0, w', hN⟩ := hN
        obtain ⟨t', h1, h2⟩ := (hL N w a c.q hw hent).2 r0 w' hN
        rw [ha] at h2
        injection h2 with e1 e2
        subst e1
        subst e2
        obtain ⟨j, _, h3, h4, h5, h6, h7⟩ := run_back N c c.q _ hrep r w' hN
        exact ⟨j, h3, h4, h5, ⟨hR.next a c.q r a' htop hq ha, w', h1, h6⟩, h7⟩

/-! ## A closed list of words as a side -/

/-- The place in a list of the first word that is `w` up to blanks at the
    end. -/
def idx : List (List (Fin n)) → List (Fin n) → Nat
  | [], _ => 0
  | v :: vs, w => if eqPad v w = true then 0 else idx vs w + 1

theorem idx_spec : ∀ (ws : List (List (Fin n))) (w : List (Fin n)),
    (ws.any fun v => eqPad v w) = true →
      idx ws w < ws.length ∧ eqPad (ws.getD (idx ws w) []) w = true
  | [], _, h => Bool.noConfusion h
  | v :: vs, w, h => by
    by_cases hv : eqPad v w = true
    · have e : idx (v :: vs) w = 0 := if_pos hv
      rw [e]
      exact ⟨Nat.succ_pos _, hv⟩
    · have e : idx (v :: vs) w = idx vs w + 1 := if_neg hv
      rw [e]
      have h' : (vs.any fun v => eqPad v w) = true := by
        rw [List.any_cons, Bool.or_eq_true] at h
        rcases h with h | h
        · exact absurd h hv
        · exact h
      obtain ⟨h1, h2⟩ := idx_spec vs w h'
      exact ⟨Nat.succ_lt_succ h1, by rw [List.getD_cons_succ]; exact h2⟩

theorem getD_mem {α : Type} : ∀ (l : List α) (i : Nat) (d : α), i < l.length → l.getD i d ∈ l
  | [], i, _, h => absurd h (Nat.not_lt_zero i)
  | a :: _, 0, _, _ => List.mem_cons_self
  | _ :: l, i + 1, d, h => by
    rw [List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (getD_mem l i d (Nat.lt_of_succ_lt_succ h))

theorem getD_map {α β : Type} (f : α → β) : ∀ (l : List α) (i : Nat) (d : α),
    (l.map f).getD i (f d) = f (l.getD i d)
  | [], i, d => by rw [List.map_nil, List.getD_nil, List.getD_nil]
  | a :: l, 0, d => rfl
  | a :: l, i + 1, d => by
    rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_map f l i d

/-- How the `a`th word of a table of `Margin` answers the state `q`. -/
def mans (M : TM m n) (K : Nat) (T : Margin.Table n) (a : Nat) (q : Fin m) : Ans m :=
  match (T.getD a ([], [])).2.getD q.val none with
  | some _ => .never
  | none =>
    match vrun M K q (start (T.getD a ([], [])).1) with
    | .halt => .halts
    | .back r w' => .returns r (idx (T.map fun e => e.1) w')
    | .more _ _ => .never

/-- The first word of the table is the empty word. -/
def mheadB (T : Margin.Table n) : Bool :=
  match T with
  | [] => false
  | e :: _ => e.1.isEmpty

/-- A table of `Margin` that passes its check, with the empty word first, is
    a side: the states of the margin are the places in the table. -/
def marginSide {M : TM m n} {K D : Nat} {T : Margin.Table n} (hT : checkB M K D T = true)
    (h0 : mheadB T = true) : Side M where
  size := T.length
  ans := mans M K T
  Holds a f P := a < T.length ∧ ∀ i : Nat, f (P + i) = (T.getD a ([], [])).1.getD i (blank n)
  lt _ _ _ h := h.1
  blank f P h := by
    cases T with
    | nil => exact Bool.noConfusion h0
    | cons e T' =>
      refine ⟨Nat.succ_pos _, fun i => ?_⟩
      have he : e.1 = [] := List.isEmpty_iff.1 h0
      show f (P + i) = e.1.getD i (blank n)
      rw [he, List.getD_nil]
      exact h _ (by omega)
  ext a f g P h := fun ⟨h1, h2⟩ => ⟨h1, fun i => by
    rw [← h _ (by omega)]
    exact h2 i⟩
  sound a c := by
    rintro ⟨ha, hf⟩ hq
    have hrep := rep_start c _ hf
    have hmem := getD_mem T a ([], []) ha
    have hok : okB M K (T.map fun e => e.1) ((T.getD a ([], [])).2.getD c.q.val none) c.q
        (T.getD a ([], [])).1 = true := by
      unfold checkB at hT
      rw [Bool.and_eq_true] at hT
      have h3 := List.all_eq_true.1 hT.2 _ hmem
      rw [Bool.and_eq_true] at h3
      have h4 := List.all_eq_true.1 h3.2 c.q (List.mem_finRange c.q)
      rw [Bool.or_eq_true] at h4
      rcases h4 with h4 | h4
      · rw [hq] at h4
        exact Bool.noConfusion h4
      · exact h4
    cases hh : (T.getD a ([], [])).2.getD c.q.val none with
    | some abk =>
      have e : mans M K T a c.q = .never := by simp only [mans, hh]
      rw [e]
      show ∀ j, ¬ halting M (iter M j c)
      rw [hh] at hok
      obtain ⟨a', b', k'⟩ := abk
      exact never_of_loopB hrep hok
    | none =>
      rw [hh] at hok
      cases hv : vrun M K c.q (start (T.getD a ([], [])).1) with
      | halt =>
        have e : mans M K T a c.q = .halts := by simp only [mans, hh, hv]
        rw [e]
        show ∃ j, halting M (iter M j c)
        obtain ⟨j, _, hj⟩ := run_halt K c c.q _ hrep hv
        exact ⟨j, hj⟩
      | more q' t' =>
        simp only [okB, hv] at hok
        exact Bool.noConfusion hok
      | back r w' =>
        have e : mans M K T a c.q = .returns r (idx (T.map fun e => e.1) w') := by
          simp only [mans, hh, hv]
        rw [e]
        simp only [okB, hv] at hok
        obtain ⟨h1, h2⟩ := idx_spec _ _ hok
        rw [List.length_map] at h1
        obtain ⟨j, _, h3, h4, h5, h6, h7⟩ := run_back K c c.q _ hrep r w' hv
        refine ⟨j, h3, h4, h5, ⟨h1, fun i => ?_⟩, h7⟩
        have e2 : (T.map fun e => e.1).getD (idx (T.map fun e => e.1) w') [] =
            (T.getD (idx (T.map fun e => e.1) w') ([], [])).1 :=
          getD_map (fun e : List (Fin n) × List Hint => e.1) T _ ([], [])
        rw [e2] at h2
        rw [h6 i, getD_of_eqPad _ _ h2 i]

/-! ## The checks as booleans -/

/-- `f t0 x t q` for every type `t0`, first cell `x` with `T(x, t0) = t`, and
    state `q` that may enter `t`. -/
def forAll (tb : Table m n) (f : Nat → Fin n → Nat → Fin m → Bool) : Bool :=
  (List.range tb.step.length).all fun t0 => (List.finRange n).all fun x =>
    match tb.stepAt t0 x with
    | none => true
    | some t => (List.finRange m).all fun q => !tb.entAt t q || f t0 x t q

omit [NeZero n] in
theorem stepAt_lt {tb : Table m n} {t0 : Nat} {x : Fin n} {t : Nat}
    (h : tb.stepAt t0 x = some t) : t0 < tb.step.length := by
  refine Nat.lt_of_not_le fun hle => ?_
  have e : tb.stepAt t0 x = none := by
    show (tb.step.getD t0 []).getD x.val none = none
    rw [getD_of_length_le _ _ _ hle, List.getD_nil]
  rw [e] at h
  exact nomatch h

omit [NeZero n] in
theorem forAll_spec {tb : Table m n} {f : Nat → Fin n → Nat → Fin m → Bool}
    (h : forAll tb f = true) {t0 : Nat} {x : Fin n} {t : Nat} {q : Fin m}
    (hs : tb.stepAt t0 x = some t) (he : tb.entAt t q = true) : f t0 x t q = true := by
  have h1 := List.all_eq_true.1 h t0 (List.mem_range.2 (stepAt_lt hs))
  have h2 := List.all_eq_true.1 h1 x (List.mem_finRange x)
  simp only [hs] at h2
  have h3 := List.all_eq_true.1 h2 q (List.mem_finRange q)
  rw [he] at h3
  exact h3

/-- Check 1 as a boolean. -/
def consB (M : TM m n) (tb : Table m n) (F : Nat) : Bool :=
  decide (tb.stepAt 0 (blank n) = some 0) &&
    forAll tb fun t0 x t q => decide (comp M tb F x q t0 = some (tb.ansAt t q))

theorem consistent_of_consB {M : TM m n} {tb : Table m n} {F : Nat}
    (h : consB M tb F = true) : Consistent M tb F := by
  unfold consB at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, fun t0 x t q hs he => of_decide_eq_true (forAll_spec h.2 hs he)⟩

def Ans.isNever : Ans m → Bool
  | .never => true
  | _ => false

def Ans.isReturns : Ans m → Bool
  | .returns _ _ => true
  | _ => false

/-- Check 2 as a boolean. -/
def groundB (M : TM m n) (tb : Table m n) (F K : Nat) : Bool :=
  ((List.finRange m).all fun q => !tb.entAt 0 q || (tb.ansAt 0 q).isNever ||
      match vrun M K q (start ([] : List (Fin n))) with
      | .halt => true
      | .back _ _ => true
      | .more _ _ => false) &&
  (forAll tb fun t0 x t q => (tb.ansAt t q).isNever ||
      ((match tb.nestAt t q with
        | none => true
        | some d => walk M tb (fun _ t' r =>
            match tb.nestAt t' r with
            | some d' => decide (d' < d)
            | none => false) F false x q t0) &&
        walk M tb (fun g t' r => (tb.nestAt t' r).isSome || !g) F false x q t0)) &&
  (forAll tb fun t0 x t q => !tb.levelAt t q || !(tb.ansAt t q).isReturns ||
      lwalk M tb (decide (x = blank n) && decide (t0 = 0)) F x q t0)

theorem grounded_of_groundB {M : TM m n} {tb : Table m n} {F K : Nat}
    (h : groundB M tb F K = true) : Grounded M tb F K := by
  unfold groundB at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hA, hD⟩, hV⟩ := h
  have hnn : ∀ {a : Ans m}, a ≠ .never → a.isNever = false := by
    intro a ha
    cases a with
    | never => exact absurd rfl ha
    | halts => rfl
    | returns r t => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q he ha
    have h1 := List.all_eq_true.1 hA q (List.mem_finRange q)
    rw [he, hnn ha] at h1
    cases hv : vrun M K q (start ([] : List (Fin n))) with
    | halt => exact Or.inl rfl
    | back r w => exact Or.inr ⟨r, w, rfl⟩
    | more q' t' =>
      rw [hv] at h1
      exact Bool.noConfusion h1
  · intro t0 x t q d hs he ha hn
    have h1 := forAll_spec hD hs he
    rw [hnn ha, Bool.false_or, Bool.and_eq_true] at h1
    have h2 := h1.1
    rw [hn] at h2
    exact h2
  · intro t0 x t q hs he ha
    have h1 := forAll_spec hD hs he
    rw [hnn ha, Bool.false_or, Bool.and_eq_true] at h1
    exact h1.2
  · intro t0 x t q hs he hl hr
    have h1 := forAll_spec hV hs he
    obtain ⟨r, t', hr⟩ := hr
    rw [hl, hr] at h1
    exact h1

/-- The condition on the types a margin has between visits, as a boolean. -/
def reachB (M : TM m n) (tb : Table m n) (top : List Bool) : Bool :=
  top.getD 0 false &&
    (List.range top.length).all fun t => !top.getD t false ||
      (List.finRange m).all fun q => !entryB M q ||
        (tb.entAt t q &&
          match tb.ansAt t q with
          | .returns _ t' => top.getD t' false
          | _ => true)

omit [NeZero n] in
theorem reach_of_reachB {M : TM m n} {tb : Table m n} {top : List Bool}
    (h : reachB M tb top = true) : Reach M tb top := by
  unfold reachB at h
  rw [Bool.and_eq_true] at h
  have hall : ∀ (t : Nat) (q : Fin m), top.getD t false = true → entryB M q = true →
      (tb.entAt t q &&
        match tb.ansAt t q with
        | .returns _ t' => top.getD t' false
        | _ => true) = true := by
    intro t q ht hq
    have h1 := List.all_eq_true.1 h.2 t (List.mem_range.2 (lt_of_getD_true top t ht))
    rw [ht] at h1
    have h2 := List.all_eq_true.1 h1 q (List.mem_finRange q)
    rw [hq] at h2
    exact h2
  refine ⟨h.1, fun t q ht hq => ?_, fun t q r t' ht hq ha => ?_⟩
  · have h1 := hall t q ht hq
    rw [Bool.and_eq_true] at h1
    exact h1.1
  · have h1 := hall t q ht hq
    rw [Bool.and_eq_true, ha] at h1
    exact h1.2

/-! ## The theorem -/

/-- What is given for one side: a table of `Margin`, or a typing with the
    types its margin has between visits. -/
inductive Cert (m n : Nat) where
  | margin (T : Margin.Table n)
  | typed (tb : Table m n) (top : List Bool)

/-- Enough instructions for a run on one cell to end or come round: one more
    than the number of its states. -/
def fuelOf (tb : Table m n) : Nat :=
  m * n * tb.step.length + 1

/-- The check of what is given for the right side of `M`. -/
def certB (M : TM m n) (D K : Nat) : Cert m n → Bool
  | .margin T => checkB M K D T && mheadB T
  | .typed tb top =>
    consB M tb (fuelOf tb) && groundB M tb (fuelOf tb) K && reachB M tb top

/-- The answers that side gives. -/
def certAns (M : TM m n) (K : Nat) : Cert m n → Nat → Fin m → Ans m
  | .margin T => mans M K T
  | .typed tb _ => tb.ansAt

/-- The number of states its margin has. -/
def certSize : Cert m n → Nat
  | .margin T => T.length
  | .typed _ top => top.length

theorem side_of_cert {M : TM m n} {D K : Nat} :
    ∀ {c : Cert m n}, certB M D K c = true →
      ∃ S : Side M, S.ans = certAns M K c ∧ S.size = certSize c
  | .margin T, h => by
    have h' : (checkB M K D T && mheadB T) = true := h
    rw [Bool.and_eq_true] at h'
    exact ⟨marginSide h'.1 h'.2, rfl, rfl⟩
  | .typed tb top, h => by
    have h' : (consB M tb (fuelOf tb) && groundB M tb (fuelOf tb) K && reachB M tb top) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    exact ⟨typedSide (consistent_of_consB h'.1.1) (grounded_of_groundB h'.1.2)
      (reach_of_reachB h'.2), rfl, rfl⟩

/-- The test, with what is given for the left side (of the mirror image) and
    for the right. -/
def testC (D K : Nat) (cL cR : Cert m n) (M : TM m n) : Bool :=
  certB M D K cR && certB M.reflect D K cL

/-- The decider: follow the system. -/
def decideC (K : Nat) (cL cR : Cert m n) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  adecide (certAns M.reflect K cL) (certAns M K cR) (certSize cL) (certSize cR) M q t

/-- A machine each of whose sides has a closed list of words or a typing that
    passes both checks is decided by following the system. -/
theorem decided_of_certs {D K : Nat} {cL cR : Cert m n} {M : TM m n}
    (h : testC D K cL cR M = true) : MachineDecidedBy M (decideC K cL cR M) := by
  unfold testC at h
  rw [Bool.and_eq_true] at h
  obtain ⟨SR, hR1, hR2⟩ := side_of_cert h.1
  obtain ⟨SL, hL1, hL2⟩ := side_of_cert h.2
  have hd := decided_of_sides SL SR
  rw [hR1, hR2, hL1, hL2] at hd
  exact hd

/-- The family, for any way of finding what to give for a side. Nothing is
    assumed of `find`: what it gives is checked. -/
def familyWith (find : TM m n → Cert m n) (D K : Nat) : Family m n where
  test M := testC D K (find M.reflect) (find M) M
  decide M := decideC K (find M.reflect) (find M) M
  sound _ h := decided_of_certs h

/-! ## An unverified search for a typing

A port of `typing` in `examples/structure.rs`. Nothing is proved of it: what
it gives is checked by `certB`. -/

/-- What the search remembers: the visits it has followed, the trees of
    answers numbered, the type of each tree with a word of the type, and the
    answers of the types. -/
structure Mem (m n : Nat) where
  visits : List (Fin m × List (Fin n) × Found m n)
  nodes : List (List Nat)
  sigs : List (List (Fin n) × Nat × Nat)
  types : List Nat
  reps : List (List (Fin n))
  answers : List (Nat × Fin m × Ans m)

def visitM (M : TM m n) (cells fuel : Nat) (q : Fin m) (w : List (Fin n)) (μ : Mem m n) :
    Found m n × Mem m n :=
  match μ.visits.find? fun e => e.1 == q && e.2.1 == w with
  | some e => (e.2.2, μ)
  | none =>
    let v := searchFrom M cells fuel q w
    (v, { μ with visits := (q, w, v) :: μ.visits })

/-- The place of `x` in the list, or its length. -/
def pos {α : Type} [BEq α] : List α → α → Nat
  | [], _ => 0
  | y :: ys, x => if y == x then 0 else pos ys x + 1

/-- What the word does under every sequence of `d` entering states, as the
    number of a tree. -/
def sigM (M : TM m n) (cells fuel : Nat) (ents : List (Fin m)) :
    Nat → List (Fin n) → Mem m n → Nat × Mem m n
  | 0, _, μ => (0, μ)
  | d + 1, w, μ =>
    match μ.sigs.find? fun e => e.1 == w && e.2.1 == d + 1 with
    | some e => (e.2.2, μ)
    | none =>
      let r := ents.foldl (fun (acc : List Nat × Mem m n) q =>
        let v := visitM M cells fuel q w acc.2
        match v.1 with
        | .halts => (acc.1 ++ [1, 0, 0], v.2)
        | .never _ _ _ => (acc.1 ++ [2, 0, 0], v.2)
        | .unknown => (acc.1 ++ [3, 0, 0], v.2)
        | .returns r w2 =>
          let b := sigM M cells fuel ents d w2 v.2
          (acc.1 ++ [4, r.val, b.1], b.2)) ([], μ)
      let i := pos r.2.nodes r.1
      let nodes := if i < r.2.nodes.length then r.2.nodes else r.2.nodes ++ [r.1]
      (i + 1, { r.2 with nodes := nodes, sigs := (w, d + 1, i + 1) :: r.2.sigs })

/-- The type of a word: words that do the same to depth `depth` share one. -/
def classM (M : TM m n) (cells fuel : Nat) (ents : List (Fin m)) (depth maxT : Nat)
    (w : List (Fin n)) (μ : Mem m n) : Option (Nat × Mem m n) :=
  let r := sigM M cells fuel ents depth w μ
  let i := pos r.2.types r.1
  if i < r.2.types.length then some (i, r.2)
  else if r.2.types.length = maxT then none
  else some (i, { r.2 with types := r.2.types ++ [r.1], reps := r.2.reps ++ [w] })

/-- The answer of type `t` to state `q`, read off its first word. -/
def answerM (M : TM m n) (cells fuel : Nat) (ents : List (Fin m)) (depth maxT : Nat)
    (t : Nat) (q : Fin m) (μ : Mem m n) : Option (Ans m × Mem m n) :=
  match μ.answers.find? fun e => e.1 == t && e.2.1 == q with
  | some e => some (e.2.2, μ)
  | none =>
    let v := visitM M cells fuel q (μ.reps.getD t []) μ
    match v.1 with
    | .unknown => none
    | .halts => some (.halts, { v.2 with answers := (t, q, .halts) :: v.2.answers })
    | .never _ _ _ => some (.never, { v.2 with answers := (t, q, .never) :: v.2.answers })
    | .returns r w2 =>
      match classM M cells fuel ents depth maxT w2 v.2 with
      | none => none
      | some c =>
        some (.returns r c.1, { c.2 with answers := (t, q, .returns r c.1) :: c.2.answers })

/-- Change the `i`th number of a list, which is `0` where the list ends. -/
def setAt : List Nat → Nat → (Nat → Nat) → List Nat
  | [], 0, f => [f 0]
  | [], i + 1, f => 0 :: setAt [] i f
  | a :: l, 0, f => f a :: l
  | a :: l, i + 1, f => a :: setAt l i f

/-- The types a margin has between visits, from the empty word: `todo` is a
    stack of types whose answers are still to be followed. -/
def topM (M : TM m n) (cells fuel : Nat) (ents : List (Fin m)) (depth maxT all : Nat) :
    Nat → List Nat → List Nat → List Nat → Mem m n → Option (List Nat × List Nat × Mem m n)
  | 0, _, _, _, _ => none
  | _ + 1, [], ent, tops, μ => some (ent, tops, μ)
  | k + 1, t :: todo, ent, tops, μ =>
    match ents.foldl (fun (acc : Option (List Nat × List Nat × List Nat × Mem m n)) q =>
        match acc with
        | none => none
        | some a =>
          match answerM M cells fuel ents depth maxT t q a.2.2.2 with
          | none => none
          | some (.returns _ t2, μ') =>
            if a.2.1.getD t2 0 = all then some (a.1, a.2.1, a.2.2.1, μ')
            else some (t2 :: a.1, setAt a.2.1 t2 fun _ => all, t2 :: a.2.2.1, μ')
          | some (_, μ') => some (a.1, a.2.1, a.2.2.1, μ')) (some (todo, ent, tops, μ)) with
    | none => none
    | some a => topM M cells fuel ents depth maxT all k a.1 a.2.1 a.2.2.1 a.2.2.2

/-- A run on a first cell that the search has followed. -/
structure Cmp (m n : Nat) where
  x : Fin n
  t0 : Nat
  q : Fin m
  /-- The type of the whole word. -/
  tt : Nat
  ans : Ans m
  /-- The visits it makes to the rest, as type and state. -/
  calls : List (Nat × Fin m)
  /-- What the first cell holds at the end. -/
  cell : Fin n

/-- The state of the search. -/
structure Run (m n : Nat) where
  μ : Mem m n
  step : List (Fin n × Nat × Nat)
  ent : List Nat
  comps : List (Cmp m n)

/-- Follow the run on a first cell: it holds `c`, the machine is in `s`, the
    rest has type `t`. -/
def cellM (M : TM m n) (cells fuel : Nat) (ents : List (Fin m)) (depth maxT : Nat) :
    Nat → Fin n → Fin m → Nat → List (Fin n × Fin m × Nat) → List (Nat × Fin m) → Run m n →
      Option (Ans m × List (Nat × Fin m) × Fin n × Run m n)
  | 0, _, _, _, _, _, _ => none
  | k + 1, c, s, t, seen, calls, R =>
    if seen.contains (c, s, t) then some (.never, calls, c, R)
    else
      match M.trans s c with
      | .halt => some (.halts, calls, c, R)
      | .step w d r =>
        match d with
        | .L =>
          match R.step.find? fun e => e.1 == w && e.2.1 == t with
          | some e => some (.returns r e.2.2, calls, w, R)
          | none =>
            let word := w :: R.μ.reps.getD t []
            let word := if word.all fun y => Decidable.decide (y = blank n) then [] else word
            match classM M cells fuel ents depth maxT word R.μ with
            | none => none
            | some cl =>
              some (.returns r cl.1, calls, w,
                { R with μ := cl.2, step := R.step ++ [(w, t, cl.1)] })
        | .R =>
          let ent := setAt R.ent t fun a => a ||| (1 <<< r.val)
          match answerM M cells fuel ents depth maxT t r R.μ with
          | none => none
          | some (.returns s2 t2, μ') =>
            cellM M cells fuel ents depth maxT k w s2 t2 ((c, s, t) :: seen) (calls ++ [(t, r)])
              { R with μ := μ', ent := ent }
          | some (a, μ') => some (a, calls ++ [(t, r)], w, { R with μ := μ', ent := ent })

/-- One pass over the pairs of a first cell and a type of the rest known when
    it starts: follow every run not yet followed, and compare its answer with
    the table's. The boolean says whether a run was followed. -/
def roundM (M : TM m n) (cells fuel : Nat) (ents : List (Fin m)) (depth maxT : Nat)
    (R0 : Run m n) : Option (Bool × Run m n) :=
  R0.step.foldl (fun (acc : Option (Bool × Run m n)) e =>
    match acc with
    | none => none
    | some a =>
      let allowed := a.2.ent.getD e.2.2 0
      (List.finRange m).foldl (fun (acc : Option (Bool × Run m n)) q =>
        match acc with
        | none => none
        | some a =>
          if allowed.testBit q.val &&
              !(a.2.comps.any fun c => c.x == e.1 && c.t0 == e.2.1 && c.q == q) then
            match cellM M cells fuel ents depth maxT (m * n * (maxT + 1) + 1) e.1 q e.2.1 [] []
                a.2 with
            | none => none
            | some (ans, calls, cell, R) =>
              match answerM M cells fuel ents depth maxT e.2.2 q R.μ with
              | none => none
              | some (ans', μ') =>
                if ans = ans' then
                  let cmp : Cmp m n := ⟨e.1, e.2.1, q, e.2.2, ans, calls, cell⟩
                  some (true, { R with μ := μ', comps := cmp :: R.comps })
                else none
          else some a) (some a)) (some (false, R0))

def roundsM (M : TM m n) (cells fuel : Nat) (ents : List (Fin m)) (depth maxT : Nat) :
    Nat → Run m n → Option (Run m n)
  | 0, _ => none
  | k + 1, R =>
    match roundM M cells fuel ents depth maxT R with
    | none => none
    | some (false, R') => some R'
    | some (true, R') => roundsM M cells fuel ents depth maxT k R'

/-- The visits that may leave a longer word: the least set closed under the
    runs. -/
def growsM (comps : List (Cmp m n)) : Nat → List (Nat × Fin m) → List (Nat × Fin m)
  | 0, g => g
  | k + 1, g =>
    let g' := comps.foldl (fun (g : List (Nat × Fin m)) c =>
      if c.ans.isReturns && !g.contains (c.tt, c.q) &&
          (c.calls.any (fun cl => g.contains cl) ||
            (Decidable.decide (c.x = blank n) && c.t0 == 0 &&
              !Decidable.decide (c.cell = blank n))) then
        (c.tt, c.q) :: g
      else g) g
    if g'.length = g.length then g else growsM comps k g'

/-- A nest for every visit that has one, by rounds. -/
def nestM (comps : List (Cmp m n)) (keys : List (Nat × Fin m)) :
    Nat → List ((Nat × Fin m) × Nat) → List ((Nat × Fin m) × Nat)
  | 0, ns => ns
  | k + 1, ns =>
    let add := keys.filterMap fun key =>
      if (ns.lookup key).isSome then none
      else
        (comps.foldl (fun (acc : Option Nat) c =>
          if c.tt == key.1 && c.q == key.2 then
            match acc with
            | none => none
            | some a =>
              if c.ans.isNever || c.calls.isEmpty then some a
              else
                match c.calls.foldl (fun (b : Option Nat) cl =>
                    match b, ns.lookup cl with
                    | some b, some d => some (max b d)
                    | _, _ => none) (some 0) with
                | none => none
                | some b => some (max a (b + 1))
          else acc) (some 0)).map fun d => (key, d)
    if add.isEmpty then ns else nestM comps keys k (ns ++ add)

/-- The search at one depth. -/
def typingM (M : TM m n) (cells fuel maxT depth : Nat) : Option (Cert m n) :=
  let ents := (List.finRange m).filter fun q => entryB M q
  let all := ents.foldl (fun a q => a ||| (1 <<< q.val)) 0
  match classM M cells fuel ents depth maxT [] ⟨[], [], [], [], [], []⟩ with
  | none => none
  | some c0 =>
    match topM M cells fuel ents depth maxT all (maxT + 2) [0] [all] [0] c0.2 with
    | none => none
    | some (ent, tops, μ) =>
      match roundsM M cells fuel ents depth maxT 400 ⟨μ, [(blank n, 0, 0)], ent, []⟩ with
      | none => none
      | some R =>
        let nT := R.μ.types.length
        let keys := (List.range nT).flatMap fun t =>
          ((List.finRange m).filter fun q => (R.ent.getD t 0).testBit q.val).map fun q => (t, q)
        if keys.all fun key => R.comps.any fun c => c.tt == key.1 && c.q == key.2 then
          let g := growsM R.comps (keys.length + 1) []
          let ns := nestM R.comps keys (keys.length + 1) []
          let step := (List.range nT).map fun t0 => (List.finRange n).map fun x =>
            (R.step.find? fun e => e.1 == x && e.2.1 == t0).map fun e => e.2.2
          let ent := (List.range nT).map fun t => (List.finRange m).map fun q =>
            (R.ent.getD t 0).testBit q.val
          let ans := (List.range nT).map fun t => (List.finRange m).map fun q =>
            match R.μ.answers.find? fun e => e.1 == t && e.2.1 == q with
            | some e => e.2.2
            | none => .never
          let nest := (List.range nT).map fun t => (List.finRange m).map fun q =>
            ns.lookup (t, q)
          let level := (List.range nT).map fun t => (List.finRange m).map fun q =>
            keys.contains (t, q) && !g.contains (t, q)
          some (.typed ⟨step, ent, ans, nest, level⟩ ((List.range nT).map fun t => tops.contains t))
        else none

/-- What to give for the right side of `M`: a table of `Margin` if its search
    finds one, or else a typing, looked for at depths 2, 3 and 4 and checked
    as the test will check it. -/
def find (W D K : Nat) (M : TM m n) : Cert m n :=
  match Margin.find W D K M with
  | some T => .margin T
  | none =>
    match [2, 3, 4].findSome? fun depth =>
        match typingM M 64 K 64 depth with
        | some c => if certB M D K c then some c else none
        | none => none with
    | some c => c
    | none => .margin []

/-- The test: on each side the search gives a table of `Margin` or a typing,
    and it passes its check. The bounds: at most `W` words of at most `D`
    cells in a table, and `K` steps to follow a visit. -/
def test (W D K : Nat) (M : TM m n) : Bool :=
  testC D K (find W D K M.reflect) (find W D K M) M

/-- The decider: follow the system whose margins have the states of what the
    search gives. -/
def decide (W D K : Nat) (M : TM m n) : Fin m → Tape n → Bool :=
  decideC K (find W D K M.reflect) (find W D K M) M

/-- A machine that passes the test is decided. -/
theorem machineDecidedBy (W D K : Nat) (M : TM m n) (h : test W D K M = true) :
    MachineDecidedBy M (decide W D K M) :=
  decided_of_certs h

/-- The family `Typed`, with the bounds of the tool. -/
def family : Family m n :=
  familyWith (find 64 32 4096) 32 4096

end Typed

end Utmost
