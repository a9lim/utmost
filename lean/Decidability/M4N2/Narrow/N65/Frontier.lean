import Decidability.M4N2.Narrow.N65.Prefix

/-!
# The right frontier of #65

At B on blank a B return on block v restarts on R v, and a D
return with word P x restarts on S x. After the prefix lemmas
the remaining case is S R x. A B return on 0x replaces x by
the returned block. Copies of T in front of x pass through this
rule. Count the copies separately from the length of x.
-/

namespace Decidability.M4N2.Narrow.N65

open Utmost Out

def Front (w : Word) : Prop := Settles (enter 1 w [])

variable {w x y : Word} {v z : Block}

theorem begin_scan (w) : Reaches machine (enter 1 w []) (start w [I]) :=
  ⟨1, by cases w <;> rfl⟩

theorem Front.of_stop (p : Scan w stop) : Front w :=
  Rank.reaches_of_reaches (begin_scan w) (p.sound _)

theorem Front.of_c (p : Scan w (c v)) : Front w :=
  Rank.reaches_of_reaches (begin_scan w) (Rank.reaches_of_reaches (p.sound _) ⟨1, rfl⟩)

theorem Front.of_d (p : Scan w (d x)) (h : Front (S x)) : Front w :=
  Rank.reaches_of_reaches ((begin_scan w).trans p.to_d) h

theorem Front.of_b (p : Scan w (b v)) (h : Front (G v)) : Front w :=
  Rank.reaches_of_reaches ((begin_scan w).trans p.to_b) h

theorem Front.br (p : Scan w (b (.r x))) : Front w := Front.of_b p ⟨0, rfl⟩

theorem Front.bs (p : Scan w (b (.s x))) (h : Front (T (S x))) : Front w :=
  Front.of_b p (Front.of_d .zz h)

theorem Front.bs_clean (p : Scan w (b (.s (G v)))) (h : Clean v) : Front w := by
  apply Front.bs p
  rcases h.first with q | ⟨_, q⟩
  · exact Front.of_stop (Scan.end0 q).s_stop
  · exact Front.br (Scan.d0 q).extra

theorem Front.second (v) : Front (S (S (G v))) := by
  cases N65.second v with
  | halt p => exact Front.of_stop p
  | bs _ p h => exact Front.bs_clean p h

theorem Front.after_d (p : Scan w (d x))
    (h : ∀ v : Block, Scan (S x) (b (.r v.word)) → Front (S (G v))) :
    Front (S w) := by
  cases shape x with
  | halt q => exact Front.of_stop (p.ds_stop q)
  | retC _ q => exact Front.of_stop (p.ds_c q)
  | br _ q => exact Front.of_d (p.ds_b q) (h _ q)
  | bs _ q _ => exact Front.of_d (p.ds_b q) (Front.second _)
  | dr t q =>
    cases first t with
    | halt g | retC _ g => exact Front.of_stop (p.ds_d q g)
    | dr _ g a => exact Front.bs_clean (p.ds_d q g) a
  | ds t q =>
    cases N65.second t with
    | halt g => exact Front.of_stop (p.ds_d q g)
    | bs _ g _ => exact Front.of_c (p.ds_d q g)

/-- A B return starting with R on S w must come from B on w. -/
theorem br_source (p : Scan (S w) (b (.r x))) :
    ∃ v : Block, Scan w (b v) ∧ x = v.word := by
  obtain ⟨u, q⟩ := scans w
  cases u with
  | stop => cases p.unique q.s_stop
  | c => cases p.unique q.s_c
  | b => cases p.unique q.extra; exact ⟨_, q, rfl⟩
  | d a =>
    obtain ⟨t, f⟩ := scans (S a)
    cases t with
    | stop => cases p.unique (q.ds_stop f)
    | c => cases p.unique (q.ds_c f)
    | b => cases p.unique (q.ds_b f)
    | d u =>
      obtain ⟨j, g⟩ := scans (S u)
      cases j <;> cases p.unique (q.ds_d f g)

theorem Front.sr (h : ∀ v, Scan (O :: x) (b v) → Front (S (G v))) :
    Front (S (R x)) := by
  apply Front.after_d .zz
  intro v p
  obtain ⟨z, q, eq⟩ := br_source p
  unfold G
  rw [eq]
  exact h z q

def stack : Nat → Word → Word
  | 0, w => w
  | k+1, w => T (stack k w)

theorem stack_t (k w) : stack k (T w) = stack (k+1) w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stack, ih]; rfl

abbrev Visit (k : Nat) (w : Word) := Front (S (R (stack k w)))

theorem visit_glider (k x) : Visit k (Z x) := by
  have a : stripe (stack k (Z x)) = true := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  exact ⟨0, a⟩

theorem visit_lift (k) (p : Scan (O :: x) (b v)) (h : Visit k v.word) :
    Visit k x := by
  suffices ∃ z, Scan (O :: stack k x) (b z) ∧ z.word = stack k v.word by
    obtain ⟨z, q, eq⟩ := this
    apply Front.of_d q.shift
    rw [eq]
    exact h
  clear h
  induction k with
  | zero => exact ⟨_, p, rfl⟩
  | succ k ih =>
    obtain ⟨z, g, a⟩ := ih
    exact ⟨_, g.lift, congrArg T a⟩


theorem visit_d (k) (p : Scan x (d y)) : Visit k x :=
  visit_lift k (.d0 p) (visit_glider k (O :: y))

def NoB (x : Word) : Prop := ∀ v, Scan (O :: x) (b v) → False

def Finish (k : Nat) : Prop := ∀ x, NoB x → Visit k x

variable {k : Nat}

theorem Finish.no_b (h : Finish k) (p : Scan (O :: x) stop) : Visit k x :=
  h _ (by intro _ q; cases q.unique p)

theorem Finish.no_b_c (h : Finish k) (p : Scan (O :: x) (c v)) : Visit k x :=
  h _ (by intro _ q; cases q.unique p)

theorem Finish.c (h : Finish k) (p : Scan x (Out.c v)) : Visit k x :=
  h _ (by intro _ q; cases q.unique (.c0 p))

theorem Finish.first (h : Finish k) (v) : Visit k (S (G v)) := by
  cases N65.first v with
  | halt p => exact h.no_b (.end0 p)
  | retC _ p => exact h.c p
  | dr _ p _ => exact visit_d k p

theorem Finish.bs (h : Finish k) (p : Scan x (b (.s (G v)))) (a : Clean v) :
    Visit k x := by
  rcases a.first with g | ⟨_, g⟩
  · exact h.no_b (.b0 p g)
  · exact visit_lift k (.b0 p g) (h.first _)

theorem Finish.second (h : Finish k) (v) : Visit k (S (S (G v))) := by
  cases N65.second v with
  | halt p => exact h.no_b (.end0 p)
  | bs _ p a => exact h.bs p a

/-- If the suffix cannot restart on B, a stack of T blocks
can be discharged one at a time. -/
theorem finish (k) : Finish k := by
  induction k with
  | zero =>
    intro x h
    exact Front.sr (fun v p => (h v p).elim)
  | succ k ih =>
    intro x h
    suffices Visit k (T x) by unfold Visit at this; rw [stack_t] at this; exact this
    cases shape (O :: x) with
    | halt p => exact ih.no_b (.end0 p)
    | retC _ p => exact ih.c p
    | br _ p =>
      obtain ⟨_, a, _⟩ := br_source p
      exact (h _ a).elim
    | bs _ p a => exact ih.bs p a
    | dr _ p | ds _ p => exact visit_d k p

/-- Only one case adds a T to the stack. It removes three cells
from the part whose length is measured. -/
theorem visits (x : Word) : ∀ k, Visit k x := by
  generalize he : x.length = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n prev =>
    intro k
    obtain ⟨u, p⟩ := scans x
    cases u with
    | stop => exact (finish k).no_b (.end0 p)
    | c => exact (finish k).c p
    | d => exact visit_d k p
    | b v =>
      cases v with
      | r t =>
        have a : t.length + 3 = x.length := p.b_len
        have h := prev t.length (by omega) t rfl (k+1)
        have g : Visit k (T t) := by unfold Visit; rw [stack_t]; exact h
        exact visit_lift k (.b0 p .zz) g
      | s t =>
        cases shape t with
        | halt q | retC _ q => exact (finish k).no_b (.b0 p q)
        | br _ q | bs _ q _ => exact (finish k).no_b_c (.b0 p q)
        | dr _ q => exact visit_lift k (.b0 p q) ((finish k).first _)
        | ds _ q => exact visit_lift k (.b0 p q) ((finish k).second _)

theorem front_s (x) : Front (S x) := by
  cases shape x with
  | halt p => exact Front.of_stop p
  | retC _ p => exact Front.of_c p
  | br _ p => exact Front.br p
  | bs _ p a => exact Front.bs_clean p a
  | dr v p => exact Front.of_d p (visits v.word 0)
  | ds _ p => exact Front.of_d p (Front.second _)

theorem frontier (w) : Front w := by
  obtain ⟨u, p⟩ := scans w
  cases u with
  | stop => exact Front.of_stop p
  | c => exact Front.of_c p
  | d => exact Front.of_d p (front_s _)
  | b v =>
    cases v with
    | r => exact Front.br p
    | s => exact Front.bs p (front_s _)

end Decidability.M4N2.Narrow.N65
