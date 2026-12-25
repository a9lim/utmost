import Utmost.Margin

/-!
# Machines whose margins hold words of finitely many types

Work in progress: section 11 of `decidability/targets/4x2-structure.md`. Not
imported from `Utmost.lean`.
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
      exact Classical.byContradiction fun hn => by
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

end Typed

end Utmost
