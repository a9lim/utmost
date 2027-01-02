import Upstream.Parity.Window

/-!
# Realizing any finite rule

In r reads each grower leaves one extra slot. The accumulated r slots
make a last read, which prints a spare. A drain instead shortens the
queue by one slot in every surviving read.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

open List Utmost Utmost.M7N3
open UTMs.Binary13 (Cell Face Rule plain copies copies_succ wrap)

def advanceBy (b : Bool) (n : ℕ) := if n%2 = 0 then b else !b

@[simp] theorem by_zero (b : Bool) : advanceBy b 0 = b := by simp [advanceBy]

theorem by_succ (b : Bool) (n : ℕ) : advanceBy b (n+1) = advanceBy (!b) n := by
  unfold advanceBy
  split_ifs <;> first | omega | simp

theorem by_add (b : Bool) (n m : ℕ) : advanceBy b (n+m) = advanceBy (advanceBy b n) m := by
  unfold advanceBy
  split_ifs <;> first | rfl | omega | simp

theorem by_even (b : Bool) {n : ℕ} (h : n%2 = 0) : advanceBy b n = b := by
  simp [advanceBy,h]

variable [fmt : Mode]

namespace Address

variable {S : Layout} {A E : Type} (K : Address S A E) (f : Rule A E)

abbrev grow := raw (K.packet f .grow)
abbrev drain := raw (K.packet f .drain)
abbrev blankWord := raw (K.packet f (plain .blank))
abbrev padWord := raw (K.packet f (plain .pad))

theorem grow_one (p : Bool) {k : ℕ} (hk : k ≤ S.r) :
    (Site.program K f).Read p ((K.grow_aligned f).window k) (!p)
      (raw (K.packet f (if k = S.r then plain .pad else plain .blank))) := by
  refine Program.one (K.window_trace f p (K.grow_aligned f) (by omega) hk (by omega) ?_)
    ((K.grow_aligned f).even (by omega)) (K.even f _)
  intro a
  have := a.range
  have := S.slots_eq
  have ht := Site.grow K f p a (s := wrap (S.r+1) k a.slot)
    (by unfold wrap; split <;> omega)
  have he : wrap (S.r+1) k a.slot = a.slot+1 ↔ k = S.r := by
    unfold wrap; split <;> omega
  simpa only [he] using ht

theorem grow_many (p : Bool) (n k : ℕ) (h : k+n = S.r) :
    (Site.program K f).Read p ((K.grow_aligned f).rest k ++ copies n (K.grow f))
      (advanceBy p (n+1)) (copies n (K.blankWord f) ++ K.padWord f) := by
  induction n generalizing p k with
  | zero =>
    rw [Nat.add_zero] at h
    subst k
    have hg := K.grow_one f p (le_refl S.r)
    rw [Aligned.window,Nat.sub_self,zero_mul,take_zero,ite_eq_left rfl] at hg
    rw [by_succ,by_zero]
    exact hg
  | succ n ih =>
    have hk : k < S.r := by omega
    have hg := K.grow_one f p hk.le
    rw [ite_eq_right hk.ne] at hg
    have he := (K.grow_aligned f).split (k := k) (by omega)
    rw [show S.r+1-(S.r-k) = k+1 by omega] at he
    rw [copies_succ,copies_succ,← append_assoc, grow, he, append_assoc,append_assoc,by_succ]
    exact hg.append (ih (!p) (k+1) (by omega))

theorem train (p : Bool) :
    (Site.program K f).Flow p 0 (copies S.r (K.grow f)) (!p) 0
      (copies S.r (K.blankWord f) ++ K.padWord f) := by
  have h := K.grow_many f p S.r 0 (zero_add _)
  rw [by_succ,by_even _ S.even,Aligned.rest_zero,nil_append] at h
  exact h.aligned

theorem drain_one (p : Bool) (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ S.r-1) :
    Trace false ((Site.program K f).part p) ((K.drain_aligned f).window k) (K.drain f) := by
  apply K.window_trace f p _ hu (by omega) (by omega)
  intro a
  have := a.range
  have := S.slots_eq
  exact Site.drain K f p a (by unfold wrap; split <;> omega)

def Ends (p : Bool) (n k : ℕ) := Opt.Halts tick ((Site.program K f).start p
    ((K.drain_aligned f).rest k ++ copies n (K.drain f)))

theorem drain_step (p : Bool) (n k : ℕ) (hk : k+1 ≤ S.r-1) (h : K.Ends f (!p) n k) :
    K.Ends f p n (k+1) := by
  let R := K.drain_aligned f
  let P := Site.program K f
  let w := R.rest (k+1) ++ copies n (K.drain f)
  let v := R.rest k ++ copies n (K.drain f)
  have hw : parity w = false := by
    have hc : parity (copies n (K.drain f)) = false := by
      clear h
      induction n with
      | zero => rfl
      | succ n ih => rw [copies_succ,parity_append,ih,K.even]; rfl
    rw [show w = _ from rfl,parity_append,hc,R.rest_even]; rfl
  have he : w ++ K.drain f = R.window (k+1) ++ v := by
    have hh := R.split (k := k+1) (by omega)
    rw [show S.r-1-(S.r-(k+1)) = k by omega] at hh
    unfold w v
    rw [append_assoc,← UTMs.Binary13.copies_succ',copies_succ,← append_assoc]
    exact (congrArg (· ++ copies n (K.drain f)) hh).trans (append_assoc ..)
  by_contra hn
  have ht := (K.drain_one f p (k+1) (by omega) hk).run (P.part (!p)) hw he (.inr hn)
  have hr : Opt.Reaches tick (P.start p w) (P.start (!p) v) := by
    refine ⟨(P.part p).length,?_⟩
    unfold Program.start
    rw [Bool.not_not]
    exact ht
  exact hn (Opt.halts_of_reaches hr h)

theorem stop (p : Bool) (n : ℕ) : Opt.Halts tick ((Site.program K f).start p
    (copies n (K.drain f))) := by
  have hh (n k : ℕ) (p : Bool) (hk : k ≤ S.r-1) : K.Ends f p n k := by
    induction n generalizing p k with
    | zero =>
      induction k generalizing p with
      | zero =>
        rw [Ends,Aligned.rest_zero,Program.start]
        exact empty_halts (Site.probes K f p) S.positive (Site.starts K f p _) _
      | succ k ih => exact K.drain_step f p 0 k hk (ih (!p) (by omega))
    | succ n ih =>
      induction k generalizing p with
      | zero =>
        have g := ih (S.r-1) p le_rfl
        rw [Ends,Aligned.rest_all] at g
        rwa [Ends,Aligned.rest_zero,nil_append,copies_succ]
      | succ k ih' => exact K.drain_step f p _ k hk (ih' (!p) (by omega))
  simpa only [Ends,Aligned.rest_zero,nil_append] using hh n 0 p (by omega)

def build : Hardware f where
  program := Site.program K f
  r := S.r
  evenR := S.even
  fine e := width*K.fine e
  zero := by rw [K.zero,mul_zero]
  word x := raw (K.packet f x)
  even := K.even f
  nonempty := K.positive f
  normal := by
    intro p x e i o e' h
    apply Site.normal K f p x e i o e'
    rcases widths with hh | hh <;> rw [hh] at h <;> omega
  train := K.train f
  stop := K.stop f

end Address

def compile {A E : Type} [Listing A] [Listing E] [DecidableEq A] [DecidableEq E]
    (f : Rule A E) : Hardware f :=
  (Address.choose A E).2.build f

end Upstream.Parity
