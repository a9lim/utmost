import Decidability.M4N2.Gliders.M6.Aligned

/-!
# The two tests at the end of a train

An odd train asks for the parity of the result of J² on
the word after the first one. When the following run is
odd, an even train asks the same question one run later.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

abbrev short (a r n : Nat) (x : Word) := start a 0 (train r (E n x))

variable {a b k n m s : Nat} {t x y z : Word}

theorem afterOdd (a s : Nat)
    (e : OddPair x → Acc Step (start a 0 (train (2*s+1) (I :: x))))
    (q : ∀ r b n t, a = 2*r+1 → Acc Step (long r r b n t)) :
    Acc Step (start a 0 (train (2*s+1) (I :: x))) := by
  constructor
  intro y f
  obtain ⟨u,v,p,j,r⟩ := odd_iff.mp f.2
  rw [show 4*s+3 = 2*(2*s)+3 by omega] at j
  rcases to_block p j with t | ⟨c,b,t,h⟩
  · exact (e t).inv f
  rw [h] at r
  apply block_acc r
  intro i eq
  rw [Nat.zero_add]
  exact q _ _ _ _ eq

theorem OddLines.afterEven (q : OddLines) (a s b : Nat)
    (e : OddPair x → Acc Step (start a 0 (train (2*s) (B b (I :: x))))) :
    Acc Step (start a 0 (train (2*s) (B b (I :: x)))) := by
  constructor
  intro y f
  obtain ⟨z,p,h⟩ := even_iff.mp f.2
  obtain ⟨_,g,r⟩ := split_power (a := 2*s) (b := 2) p
  obtain ⟨u,v,j,i,rfl⟩ := (peel_run (x := x) (2*b+1)).mp g
  rcases to_block (s := 0) j i with o | ⟨c,d,t,eq⟩
  · exact (e o).inv f
  have t : Aligned (O :: v) := ⟨0,0,c,d,t,eq⟩
  have l : Aligned (zeros (2*b+1) v) := by
    rw [show 2*b+1 = 1+2*b by omega,zeros_add]
    exact t.zeros b
  exact ((l.even r).zeros 1).acc q h

theorem OddLines.afterShort (q : OddLines) (a s n : Nat)
    (e : OddPair (D n x) → Acc Step (short a (2*s+1) n x)) :
    Acc Step (short a (2*s+1) n x) :=
  afterOdd a s e (fun _ _ _ _ _ => q.all _ _ _ _ _)

theorem OddLines.afterLong (q : OddLines) (a s b n : Nat)
    (e : OddPair (D n x) → Acc Step (start a 0 (train (2*s) (B b (E n x))))) :
    Acc Step (start a 0 (train (2*s) (B b (E n x)))) :=
  q.afterEven a s b e

theorem oddPairD (p : OddPair (D n x)) : OddStart x := by
  obtain ⟨y,h,k,t,e⟩ := p
  obtain ⟨_,f,j⟩ := two_iff.mp h
  obtain ⟨_,g,rfl⟩ := inner_run (k := 2*n+1) f
  generalize eq : O :: x = w at g
  cases g with
  | odd b z =>
    have r := inner_odd (k := n) (b := b) j
    rw [r] at e
    have ht := (zeros_unique (n := 0) (m := 2*k+1) e).1
    exfalso
    omega
  | even p =>
    obtain ⟨i,u,v⟩ := domain p
    rw [← eq] at v
    cases i with
    | zero => cases v
    | succ i => exact ⟨_,_,(List.cons.inj v).2⟩

end Decidability.M4N2.Gliders.M6
