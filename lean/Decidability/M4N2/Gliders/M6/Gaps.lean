import Decidability.M4N2.Gliders.M6.Cut

/-!
# Runs after a return with positive initial zero count on M6

An E run has positive even length, D positive odd, B odd at
least three. All include a final zero. A train consists of
single ones separated by zeros. The first run after a train
can be E, or B followed by E.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

abbrev E (n : Nat) (x : Word) := ones (2*n+2) (O :: x)
abbrev D (n : Nat) (x : Word) := ones (2*n+1) (O :: x)
abbrev B (n : Nat) (x : Word) := ones (2*n+3) (O :: x)
abbrev start (a b : Nat) (t : Word) := zeros (2*a+2) (B b t)

inductive Gaps : Word → Prop where
  | even (n x) : Gaps (E n x)
  | odd (n m x) : Gaps (B n (E m x))
  | add : Gaps x → Gaps (T x)

def Fits (b : Nat) (x : Word) : Prop :=
  Gaps x ∧ (b ≠ 0 → ∃ m y, x = E m y)

/-- The second run, if odd, forces the first to have length
three and there must be at least three leading zeros. -/
inductive Rich : Word → Prop where
  | even (k b) : Fits n x → Rich (zeros k (B b (E n x)))
  | odd (k) : Fits n x → Rich (zeros (k+3) (A (D n x)))

variable {a b k n m : Nat} {x y z : Word}

theorem Fits.odd (p : Fits n x) : Gaps (D n x) := by
  cases n with
  | zero => exact .add p.1
  | succ n =>
    obtain ⟨m,y,rfl⟩ := p.2 (Nat.succ_ne_zero _)
    exact .odd n m y

theorem Rich.zero (p : Rich x) : Rich (O :: x) := by
  cases p with
  | even k b g => exact .even (k+1) b g
  | odd k g => exact .odd (k+1) g

/-- Auxiliary fact for J on 0x. When the result has an odd
number of leading zeros its first run already has the required tail. -/
def Marked (w : Word) : Prop :=
  ∃ k b t, w = zeros k (B b t) ∧ (k % 2 = 1 → Fits b t)

theorem Rich.marked (p : Rich x) : Marked x := by
  cases p with
  | even k b g =>
    exact ⟨k,b,_,rfl,fun _ => ⟨.even _ _,fun _ => ⟨_,_,rfl⟩⟩⟩
  | odd k g =>
    exact ⟨k+3,0,_,rfl,fun _ => ⟨g.odd,fun h => False.elim (h rfl)⟩⟩

theorem outer_unique (p : R clear x y) (q : R clear x z) : y = z :=
  ((r_iff (by decide : clear ≠ plain)).mp p).unique
    ((r_iff (by decide : clear ≠ plain)).mp q)

theorem inner_unique (p : inner x y) (q : inner x z) : y = z :=
  outer_unique (.one p) (.one q)

theorem outer_size (p : R clear x y) : y.length = x.length + 1 :=
  ((r_iff (by decide : clear ≠ plain)).mp p).size

theorem inner_size (p : inner x y) : y.length = x.length + 2 :=
  outer_size (.one p)

theorem inner_even (p : inner (zeros (2*k) (I :: x)) y) :
    ∃ t, R clear (zeros (2*k) (I :: x)) t ∧ y = O :: t := by
  generalize e : zeros (2*k) (I :: x) = w at p
  cases p with
  | odd n u =>
    obtain ⟨h,_⟩ := zeros_unique e
    exfalso
    omega
  | even h => exact ⟨_,h,rfl⟩

theorem inner_run (p : inner (ones k x) y) :
    ∃ t, inner x t ∧ y = zeros k t := by
  induction k generalizing y with
  | zero => exact ⟨_,p,rfl⟩
  | succ k ih =>
    obtain ⟨t,h,rfl⟩ := inner_even (k := 0) p
    cases h with
    | one j =>
      obtain ⟨u,q,rfl⟩ := ih j
      exact ⟨_,q,rfl⟩

theorem inner_odd (p : inner (zeros (2*k+1) (B b x)) y) :
    y = B k (E b x) :=
  inner_unique p (.odd k _)

end Decidability.M4N2.Gliders.M6
