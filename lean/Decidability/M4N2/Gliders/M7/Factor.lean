import Decidability.M4N2.Gliders.M7.OddPair

/-!
# Factoring the return on a word with the two forced odd runs

For the word with parameters a, b, i, j and tail t, in order from
the outside in, the formula is

    J^a(0 J^b(0^(2i) J(00 J(0^(2j) J(0t))))).

This includes the domain of the partial operation.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant

variable {x y z : Word} {a b i j k : Nat}

theorem pairs (k x y) :
    R turn (zeros (2*k) x) y ↔ ∃ t, R turn x t ∧ Power turn k t y := by
  induction k generalizing y with
  | zero =>
    refine ⟨fun h => ⟨_,h,.refl⟩, ?_⟩
    rintro ⟨_,h,p⟩
    cases p
    exact h
  | succ k ih =>
    constructor
    · intro p
      cases p with
      | pair h r =>
        obtain ⟨_,q,s⟩ := (ih _).mp h
        exact ⟨_,q,s.last r⟩
    · rintro ⟨_,p,h⟩
      obtain ⟨_,s,r⟩ := h.tail
      exact .pair ((ih _).mpr ⟨_,p,s⟩) r

theorem inner_power (p : inner (zeros (2*k) (I :: x)) y) :
    ∃ t, Power turn (k+1) x t ∧ y = O :: t := by
  generalize e : zeros (2*k) (I :: x) = w at p
  cases p with
  | odd =>
    have := (zeros_unique e).1
    exfalso
    omega
  | even h =>
    subst w
    exact ⟨_,(power_iff (by decide : turn ≠ plain)).mpr
      ((r_iff (by decide : turn ≠ plain)).mp h),rfl⟩

theorem unpack (p : R turn (P (evenRun b (oddRun i x))) y) :
    ∃ t, Power turn (b+2) (middle i x) t ∧ y = O :: t := by
  cases p with
  | pair h r =>
    have g : R turn (evenRun b (oddRun i x)) (zeros (2*(b+1)) (I :: middle i x)) := by
      rw [show 2*(b+1) = 1+(2*b+1) by omega, zeros_add 1 (2*b+1)]
      exact .one ((first _).shift (2*b+1))
    rw [dest h g] at r
    exact inner_power r

theorem undo (k : Nat) (p : twice (T (ones k x)) y) :
    ∃ t, twice (T x) t ∧ y = zeros k t := by
  induction k generalizing y with
  | zero => exact ⟨_,p,rfl⟩
  | succ k ih =>
    cases p with
    | more f h =>
      have e := dest (.one f) (.one (first (ones k x)).inc)
      rw [e] at h
      cases h with
      | more r rest =>
        cases rest
        obtain ⟨t,g,rfl⟩ := inner_power (k := 1) (x := T (ones k x)) r
        obtain ⟨_,q,rfl⟩ := ih g
        exact ⟨_,q,rfl⟩

theorem middle_iff :
    twice (T (O :: oddRun j x)) y ↔
    ∃ u v, inner (O :: x) u ∧ inner (zeros (2*j) u) v ∧ inner (P v) y := by
  constructor
  · intro p
    cases p with
    | more r h =>
      obtain ⟨_,q,rfl⟩ := strip_ones 1 r
      obtain ⟨v,f,rfl⟩ := inner_power (k := 1) q
      cases f with
      | more s t =>
        obtain ⟨u,g,rfl⟩ := strip_ones (2*j) s
        cases t with
        | more a b =>
          cases b
          cases h with
          | more c d =>
            cases d
            exact ⟨u,_,g,a,c⟩
  · rintro ⟨u,v,p,q,r⟩
    exact .two (Power.two (p.shift (2*j)) q).inner.inc r

def Factors (a b i j : Nat) (x y : Word) : Prop :=
  ∃ u v w t, inner (O :: x) u ∧ inner (zeros (2*j) u) v ∧ inner (P v) w ∧
    Power turn b (zeros (2*i) w) t ∧ Power turn a (O :: t) y

theorem factors_iff : R turn (oddPair a b i j x) y ↔ Factors a b i j x y := by
  have e : oddPair a b i j x = zeros (2*a) (P (evenRun b (oddRun i (oddRun j x)))) := by
    unfold oddPair frame
    rw [show 2*a+2 = 2+2*a by omega, zeros_add 2 (2*a)]
    rfl
  rw [e,pairs]
  constructor
  · rintro ⟨_,r,h⟩
    obtain ⟨_,f,rfl⟩ := unpack r
    cases f with
    | more s p =>
      cases p with
      | more t g =>
        obtain ⟨w,m,rfl⟩ := undo (2*i) (Power.two s t)
        obtain ⟨u,v,c,d,l⟩ := middle_iff.mp m
        exact ⟨u,v,w,_,c,d,l,g,h⟩
  · rintro ⟨_,_,_,_,c,d,l,g,h⟩
    have r := promote_n (middle_iff.mpr ⟨_,_,c,d,l⟩) (2*i)
    exact ⟨_,start (r.swap g),h⟩

theorem needs_tail (p : R turn (oddPair a b i j x) y) :
    ∃ k t, x = zeros k (I :: t) := by
  obtain ⟨_,_,_,_,h,_⟩ := factors_iff.mp p
  cases h with
  | odd k t => exact ⟨2*k,t,rfl⟩
  | even r =>
    obtain ⟨k,t,e⟩ := domain r
    cases k with
    | zero => cases e
    | succ k => exact ⟨2*k+1,t,(List.cons.inj e).2⟩

end Decidability.M4N2.Gliders.M7
