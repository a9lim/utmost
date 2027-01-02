import Decidability.M4N2.Gliders.T19M7.Tiles.M7Recursive

/-!
# Sending the loop across data

A suitable suffix makes the self-call advance through stored tiles.
Each two calls on the row PRP* consume a P before the recursive
evaluation and put one P on the result as the calls return.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Tiles.Pass

open Utmost Val

variable {a b v : Val} {w x y z u : Word} {n i k : Nat}

def tail (x : Word) : Word := [R,R,P,R,R,P,R] ++ x
def body (i : Nat) (x : Word) := put R (2*i+1) (P :: tail x)
def key (i : Nat) (x : Word) := P :: body i x
def sub (i : Nat) (x : Word) := put P (i+1) ([R,R,R,P,R,R,P,R] ++ x)
def mid (x : Word) : Word := [P,P,R,R,R,P,R] ++ x

theorem same (i : Nat) : key i [] = loopArg i := rfl

theorem seed (i : Nat) (x : Word) : H (body i x) (d (sub i x)) := by
  have g : carry (put R (2*i) (P :: tail x)) =
      d (put P i ([R,R,R,P,R,R,P,R] ++ x)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.mul_succ,put,put,carry,if_neg (by decide : R ≠ P),carry,
        if_neg (by decide : R ≠ P),ih]
      rfl
  have t := H.last (put R (2*i) (P :: tail x))
  rw [g] at t
  exact t

theorem spread (p : H (mid x) (d (P :: tail y))) (i : Nat) :
    H (sub i x) (c (body i y)) := by
  induction i with
  | zero =>
    exact .pair (H.last ([R,R,P,R,R,P,R] ++ x)) (.call p) (.keep _)
  | succ i ih =>
    rw [body,Nat.mul_succ,show 2*i+2+1 = 2*i+1+2 by omega,put,put]
    exact .pair ih (.keep _) (.keep _)

theorem crosses (p : H (mid x) (d (P :: tail y))) (i : Nat) :
    Child (key i y) (key i x) := .right (seed i x) (.call (spread p i))

theorem pass (p : H (mid x) (d (P :: tail y))) (i : Nat) (v : Val) :
    H (key i x) v ↔ ∃ z, H (key i y) z ∧ v = turn z := by
  have g : One (d (sub i x)) (d (key i y)) := .call (spread p i)
  constructor
  · intro h
    cases h with
    | pair d f r =>
      cases (seed i x).unique d
      cases g.unique f
      cases r with
      | call e => exact ⟨_,e,rfl⟩
  · rintro ⟨z,e,rfl⟩
    exact .pair (seed i x) g (.call e)

theorem even (p : carry x = d y) (k : Nat) :
    H (put R (2*k+2) x) (c (put P (k+1) y)) := by
  have g : carry (put R (2*k) x) = d (put P k y) := by
    induction k with
    | zero => exact p
    | succ k ih =>
      rw [Nat.mul_succ,put,put,carry,if_neg (by decide : R ≠ P),carry,
        if_neg (by decide : R ≠ P),ih]
      rfl
  have t := H.last (R :: put R (2*k) x)
  rw [carry,if_neg (by decide : R ≠ P),g] at t
  exact t

theorem pass_even (p : carry x = d y) (k : Nat) :
    H (mid (put R (2*k) x)) (d (P :: tail (put P k y))) := by
  let t := put P k y
  have h : H (P :: P :: R :: R :: put R (2*k) x) (c ([R,R,R,R,P] ++ t)) :=
    .pair (.pair (even p k) (.keep _) (.keep _)) (.keep _) (.keep _)
  have f : H ([P,R,R,R,R,P] ++ t) (c ([R,R,P,P,R] ++ t)) :=
    .pair (H.last ([R,R,R,P] ++ t)) (.keep _) (.keep _)
  have q : H ([P,R,R,P,P,R] ++ t) (c ([R,R,P,R,P,R] ++ t)) :=
    .pair (H.last ([R,P,P,R] ++ t)) (.keep _) (.keep _)
  have s : H ([P,R,R,P,R,P,R] ++ t) (c ([R,R,P,R,R,P,R] ++ t)) :=
    .pair (H.last ([R,P,R,P,R] ++ t)) (.keep _) (.keep _)
  exact .pair (.pair (H.last ([R,R,P,R] ++ put R (2*k) x)) (.call h) (.call f))
    (.call q) (.call s)

def load (i : Nat) (x : Word) := key i (P :: R :: x)

def pad (n : Nat) : Val → Val
  | halt => halt
  | c x => c (put P n x)
  | d x => d (put P n x)

theorem pad_next (n : Nat) (a : Val) : turn (turn (pad n a)) = pad (n+1) a := by
  cases a <;> rfl

theorem advance (x : Word) :
    H (mid (P :: R :: P :: x)) (d (P :: tail (R :: R :: P :: x))) :=
  pass_even (x := P :: R :: P :: x) (y := R :: R :: P :: x) rfl 0

theorem restore (x : Word) :
    H (mid (R :: R :: P :: x)) (d (P :: tail (P :: R :: x))) :=
  pass_even (x := P :: x) (y := R :: x) rfl 1

theorem row (i n : Nat) (x : Word) (v : Val) :
    H (load i (put P n x)) v ↔ ∃ z, H (load i x) z ∧ v = pad n z := by
  induction n generalizing v with
  | zero =>
    constructor
    · exact fun h => ⟨_,h,by cases v <;> rfl⟩
    · rintro ⟨z,h,rfl⟩; cases z <;> exact h
  | succ n ih =>
    rw [put,load,pass (advance _) i]
    constructor
    · rintro ⟨b,h,rfl⟩
      obtain ⟨a,p,rfl⟩ := (pass (restore _) i _).mp h
      obtain ⟨z,t,rfl⟩ := (ih a).mp p
      exact ⟨_,t,pad_next _ _⟩
    · rintro ⟨z,h,rfl⟩
      refine ⟨_,(pass (restore _) i _).mpr ⟨_,(ih _).mpr ⟨_,h,rfl⟩,rfl⟩,?_⟩
      exact (pad_next _ _).symm

theorem read_row (i n : Nat) (p : H (load i x) v) :
    H (load i (put P n x)) (pad n v) := (row i n x _).mpr ⟨_,p,rfl⟩

theorem halt_row (i n : Nat) (x : Word) :
    HaltsFrom Sister.M 0 ⟨bits (load i (put P n x)),I,[]⟩ ↔ H (load i x) halt := by
  rw [test_left,row]
  constructor
  · rintro ⟨z,h,e⟩
    cases z <;> first | exact h | contradiction
  · exact fun h => ⟨_,h,rfl⟩

theorem no_prefix (h : ¬ Acc Child x) (k : Nat) : ¬ Acc Child (put P k x) := by
  induction k with
  | zero => exact h
  | succ k ih => exact fun g => ih (g.inv (.sub _))

theorem hard_end (i : Nat) : ¬ Acc Child (key i [R,P,R]) := by
  intro h
  have g : Acc Child (sub i [R,P,R]) := h.inv (.left (seed _ _))
  have e : sub i [R,P,R] = put P i (loopArg 1) := by
    rw [sub,put,← put_end]; rfl
  rw [e] at g
  exact no_prefix (repeats (loop 1)) i g

theorem drift (i : Nat) : ¬ Acc Child (load i [R,R,P]) := by
  intro h
  have a : Acc Child (key i [R,R,R,R,P]) :=
    h.inv (crosses (pass_even (x := [P,R,R,R,P]) (y := [R,R,R,R,P]) rfl 0) i)
  have b : Acc Child (key i [P,P,R]) :=
    a.inv (crosses (pass_even (x := [P]) (y := [R]) rfl 2) i)
  exact hard_end i (b.inv (crosses (pass_even (x := [P,P,R]) (y := [R,P,R]) rfl 0) i))

theorem no_return (i n : Nat) (r : Word) :
    ¬ Halts M (beginH (load i (put P n [R,R,P])) r) := by
  apply no_answer
  rintro ⟨_,q⟩
  obtain ⟨_,g,_⟩ := (row i _ _ _).mp q
  exact drift i g.access

def resultD : Word := [P,R,P,R,R,P,R,R,R,P,R,R,R,P,R,R,P,R,R,P,R,P]
def resultC : Word := [P,R,P,R,R,P,P,R,P,P,R,P,R,R,R,R,P,P,R,P]

theorem stopping (n : Nat) : H (load 0 (put P n [])) halt :=
  read_row 0 n (v := halt) (probe_ok 48 _ _ (by decide +kernel))

theorem ansD (n : Nat) : H (load 0 (put P n [R,P,P,P,R])) (d (put P n resultD)) :=
  read_row 0 n (v := d resultD) (probe_ok 48 _ _ (by decide +kernel))

theorem ansC (n : Nat) : H (load 0 (put P n [R,P,P,P,P,R])) (c (put P n resultC)) :=
  read_row 0 n (v := c resultC) (probe_ok 48 _ _ (by decide +kernel))

end Decidability.M4N2.Gliders.Scan.T19.Power.Tiles.Pass
