import Decidability.M4N2.Gliders.M7.Tests

/-!
# One input family for M7

It suffices to check arbitrary powers of J on single(a,i,x), with
one optional zero after the first application. Only three fixed
pairs of parameters need this insertion.
-/

namespace Decidability.M4N2.Gliders.M7.Only

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m i j : Nat} {x y z u v : Word}

def Plain (a i : Nat) : Prop :=
  ∀ x n y, Power turn n (single a i x) y → Acc Step y

def Extra (a i : Nat) : Prop :=
  ∀ x y, inner (single a i x) y → ∀ n z, Power turn n (O :: y) z → Acc Step z

structure Tests : Prop where
  plain : ∀ a i, Plain a i
  short : Extra 0 0
  middle : Extra 1 0
  last : Extra 1 1

theorem Tests.singles (t : Tests) : Singles :=
  fun a i x => t.plain a i x 0 _ .refl

theorem forward (t : Tests) (h : Power turn (n+1) (P (core i j 0 (I :: x))) y) :
    Acc Step y :=
  t.plain i j x (n+1) _ h

theorem through (t : Tests) (e : Extra i j)
    (h : Power turn n (triple 0 i j 0 (I :: x)) y) : Acc Step y := by
  cases h with
  | refl =>
    constructor
    intro z r
    exact forward t (core_power r.2)
  | more d g =>
    constructor
    intro w q
    obtain ⟨v,r⟩ := power_returns (.more d g) q.2
    have h := dest (.one d) (.one (.even r))
    rw [h] at g
    have f := core_power r
    cases f with
    | more p s =>
      cases s
      exact (e _ _ p _ _ g).inv q

theorem pair (p : R turn x y) (q : R turn y z) : inner (P x) (P z) :=
  .even (.pair p (.even q))

theorem peel (d : inner x y) (g : Power turn (n+1) x z) : Power turn n y z := by
  cases g with
  | more h t =>
    obtain rfl := dest (.one d) (.one h)
    exact t

theorem direct4 (v : Word) :
    inner (triple 0 0 0 1 (A v)) (triple 0 1 0 0 (I :: O :: A v)) := by
  exact pair (two 0 0 0 (I :: I :: O :: A v)) (four 0 0 0 (I :: O :: A v))

theorem at4 (t : Tests) (h : Power turn n (triple 0 0 0 1 (A v)) y) :
    Acc Step y := by
  cases n with
  | zero =>
    cases h
    constructor
    intro w q
    constructor
    intro z r
    have e := dest (.one (.even q.2)) (.one (direct4 v))
    have f : Off w := ⟨1,_,(List.cons.inj e).2⟩
    exact False.elim (f.stop r.2)
  | succ k => exact through t t.middle (peel (direct4 v) h)

theorem at2 (t : Tests) (h : Power turn n (P (P (H
    (oddRun 1 (A (oddRun 0 (oddRun 0 v))))))) y) : Acc Step y :=
  through (x := O :: v) t t.last h

theorem at5 (t : Tests) (h : Power turn n (P (P (H
    (copies (k+3) (oddRun 1 v))))) y) : Acc Step y := by
  cases k with
  | zero => exact through (x := I :: I :: O :: v) t t.short h
  | succ k => exact through (x := O :: copies k (oddRun 1 v)) t t.short h

theorem high (t : Tests) (h : Power turn (n+1) (P (runs 1 (k+2) 0 m x)) y)
    (e : k+2 ≠ 3) : Acc Step y := by
  have g := peel (pair (four (k+2) 0 m x) (many k 1 0 0 _)) h
  match k with
  | 0 => exact at2 t g
  | 1 => contradiction
  | 2 => exact at4 t g
  | k+3 => exact at5 t g

theorem one (d : Ends (n+1) (runs 1 1 0 m x)) : False :=
  (d.next (four 1 0 m x)).not_glider (i := 0)

theorem low (t : Tests) (h : Power turn (n+1) (P (runs 1 0 0 m x)) y)
    (d : Ends (2*n+4) (runs 1 0 0 m x)) (e : m = 0 → ∃ t, x = I :: t) : Acc Step y := by
  have p := four 0 0 m x
  have q := two 1 0 0 (ones (2*m) (O :: x))
  have g := peel (pair p q) h
  have f := (d.next p).next q
  cases m with
  | zero =>
    obtain ⟨v,rfl⟩ := e rfl
    exact t.plain 2 0 v n y g
  | succ m =>
    obtain ⟨_,_,u,v⟩ := f.two
    exact False.elim (strip_blocked 0 0 0 0 0 (ones (2*m+1) (O :: x)) u v)

theorem regular (t : Tests) (h : Power turn (n+1) (P (runs 1 j 0 m x)) y)
    (d : Ends (2*n+4) (runs 1 j 0 m x)) (e : m = 0 → ∃ t, x = I :: t)
    (f : j ≠ 3) : Acc Step y := by
  match j with
  | 0 => exact low t h d e
  | 1 => exact (one d).elim
  | k+2 => exact high t h f

theorem third (t : Tests) (g : TripleTest a i j m x)
    (p : R turn (triple a i j m x) y) (q : R turn y z) : Acc Step y := by
  obtain ⟨avoid,allow,d⟩ := g
  have h := core_power p
  rcases allow with ⟨rfl,u,rfl⟩ | ⟨rfl,f,_⟩
  · exact forward t h
  cases m with
  | zero =>
    obtain ⟨v,r⟩ := power_returns h q
    obtain ⟨k,u,e⟩ := needs_tail (a := 1) (b := 1) (i := j) (j := 0)
      (x := O :: x) r
    match k with
    | 0 => cases e
    | 1 =>
      obtain rfl : x = I :: u := (List.cons.inj e).2
      exact forward t h
    | 2 =>
      obtain rfl : x = O :: I :: u := (List.cons.inj e).2
      exact regular (m := 1) (x := u) t h d (by simp) f
    | k+3 => exact False.elim (avoid rfl _ (List.cons.inj e).2)
  | succ m =>
    exact regular (m := 0) (x := ones (2*m+1) (O :: x)) t h d
      (fun _ => ⟨_,rfl⟩) f

theorem all (d : Termination) (w : Word) : Acc Step w := by
  constructor
  intro u p
  constructor
  intro v q
  obtain ⟨a,b,t,rfl⟩ := consecutive (by decide : turn ≠ plain) p.2 q.2
  exact (d a b t).inv q

theorem tests_iff : Tests ↔ Termination := by
  constructor
  · intro t
    apply tested_iff.mp
    refine ⟨fun a i x _ => t.singles a i x,?_⟩
    intro a i j m x g
    constructor
    intro y p
    constructor
    intro z q
    exact (third t g p.2 q.2).inv q
  · intro term
    have d := all term
    exact ⟨fun _ _ _ _ _ _ => d _,fun _ _ _ _ _ _ => d _,
      fun _ _ _ _ _ _ => d _,fun _ _ _ _ _ _ => d _⟩

theorem decided_of_tests (t : Tests) :
    MachineDecidedBy (TM.ofCode 4 2 255486813) (decider (tests_iff.mp t)) :=
  decided_of_termination _

end Decidability.M4N2.Gliders.M7.Only
