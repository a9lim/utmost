import Decidability.M4N2.Gliders.T19M7.Shared.T19Twin

/-!
# C excursions into the left of M7

Such an excursion always returns to its starting cut. The first
zero terminates a carry, whose direction of return alternates.
Using Fibonacci digit weights, the excursion adds exactly one.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Fib

open Utmost

abbrev M := Sister.machine

/-- True for a D return, false for a C return. -/
def state (d : Bool) : Fin 4 := if d then 3 else 2
def digit (d : Bool) : Fin 2 := if d then I else O

def inc : Word → Bool × Word
  | [] => (true,[I])
  | i :: x =>
    if i = O then (true,I :: x)
    else let v := inc x; (!v.1,digit (!v.1) :: v.2)

def span : Word → Nat
  | [] => 1
  | i :: x => if i = O then 1 else span x + 2

def enter (l r : Word) : Config 4 2 := .running 2 (Tape.atL l r)
def answer (s : Bool × Word) (r : Word) : Config 4 2 :=
  .running (state s.1) (Tape.atR s.2 r)

theorem physical (l r : Word) :
    run M (span l) (enter l r) = answer (inc l) r := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · cases r <;> rfl
    simp only [span,inc,show I ≠ O by decide,if_false]
    rw [show span l + 2 = 1 + span l + 1 by omega,run_add,run_add]
    rw [show run M 1 (enter (I :: l) r) = enter l (O :: r) by cases l <;> rfl]
    rw [ih]
    obtain ⟨q,y,h⟩ : ∃ q y, inc l = (q,y) := ⟨_,_,(Prod.eta _).symm⟩
    rw [h]
    cases q <;> cases r <;> rfl

def value : Word → Nat → Nat → Nat
  | [], _, _ => 0
  | i :: x, a, b => i.val * a + value x b (a+b)

theorem gain (l : Word) (a b : Nat) :
    value (inc l).2 a b + (if (inc l).1 then 0 else a) =
      value l a b + (if (inc l).1 then a else b) := by
  induction l generalizing a b with
  | nil => simp [inc,value,I]
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · simp [value,inc,O,I,Nat.add_comm]
    have h := ih b (a+b)
    cases e : inc l with
    | mk q y =>
      rw [e] at h
      cases q <;> simp [value,inc,e,digit,I,O] at h ⊢ <;> omega

theorem unit (l : Word) : value (inc l).2 1 2 = value l 1 2 + 1 := by
  have g := gain l 1 2
  split at g <;> omega

/-- Repeated excursions. Each caller has to re-enter in C. -/
inductive Calls : Word → List Bool → Word → Prop where
  | nil (x) : Calls x [] x
  | cons {x y z d t} : inc x = (d,y) → Calls y t z → Calls x (d :: t) z

variable {x y z : Word} {d : Bool} {v u : List Bool}

theorem Calls.cost (p : Calls x v y) : value y 1 2 = value x 1 2 + v.length := by
  induction p with
  | nil => simp
  | @cons x y z d v e p ih =>
    have h := unit x
    rw [e] at h
    change value y 1 2 = _ at h
    rw [List.length_cons]; omega

theorem Calls.append (p : Calls x v y) (q : Calls y u z) : Calls x (v ++ u) z := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

def back : List Bool → List Bool
  | [] => []
  | true :: v => false :: true :: back v
  | false :: v => true :: back v

theorem Calls.lift (p : Calls x v y) : Calls (I :: x) (back v) (I :: y) := by
  induction p with
  | nil => exact .nil _
  | @cons x y z d v e p ih =>
    cases d
    · exact .cons (y := I :: y) (by simp [inc,e,digit,I,O]) ih
    · exact .cons (y := O :: y) (by simp [inc,e,digit,I,O]) (.cons rfl ih)

def replies : Nat → List Bool
  | 0 => []
  | n+1 => true :: back (replies n)

theorem fill (n : Nat) : Calls [] (replies n) (put I n []) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .cons rfl ih.lift

def fib : Nat → List Bool
  | 0 => [true]
  | 1 => [true,false]
  | n+2 => fib (n+1) ++ fib n

def subst : List Bool → List Bool
  | [] => []
  | true :: v => true :: false :: subst v
  | false :: v => true :: subst v

theorem subst_append (v u : List Bool) : subst (v ++ u) = subst v ++ subst u := by
  induction v with
  | nil => rfl
  | cons d _ ih => cases d <;> simp only [List.cons_append, subst, ih]

theorem shift (v : List Bool) : true :: back v = subst v ++ [true] := by
  induction v with
  | nil => rfl
  | cons d _ ih => cases d <;> simp only [back,subst,List.cons_append] <;> rw [ih]

theorem fib_next (n : Nat) : subst (fib n) = fib (n+1) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    rw [fib,subst_append,fib_next (n+1),fib_next n]
    rfl

theorem trace (n : Nat) :
    fib (n+1) = replies n ++ [decide (n%2 = 0),decide (n%2 = 1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← fib_next,ih,subst_append,replies,shift,List.append_assoc]
    have h : n%2 = 0 ∨ n%2 = 1 := by omega
    rcases h with h | h <;> simp [subst,h,show (n+1)%2 = 1-n%2 by omega]

def alt : Nat → Word
  | 0 => [I]
  | n+1 => digit (decide ((n+1)%2 = 0)) :: alt n

theorem flip_reply (n : Nat) :
    inc (put I n []) = (decide (n%2 = 0),alt n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [put,inc,ih,alt]
    have h : n%2 = 0 ∨ n%2 = 1 := by omega
    rcases h with h | h <;> simp [h,show (n+1)%2 = 1-n%2 by omega,I,O]

theorem more (n : Nat) :
    Calls [] (replies n ++ [decide (n%2 = 0)]) (alt n) :=
  (fill n).append (.cons (flip_reply n) (.nil _))

theorem count (n : Nat) :
    (replies n).length + 2 = (fib (n+1)).length := by simp [trace]

def tryAB (n : Nat) (r : Word) : Config 4 2 :=
  .running (if n%2 = 0 then 0 else 1) (Tape.atL (alt n) r)

theorem shuts (n : Nat) (r : Word) :
    (run M (n+3) (tryAB n r)).isHalted = true := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+3 = 1+(n+3) by omega,run_add]
    rw [show run M 1 (tryAB (n+1) r) = tryAB n (I :: r) by
      unfold tryAB
      have h : n%2 = 0 ∨ n%2 = 1 := by omega
      rcases h with h | h <;> simp only [alt,h,show (n+1)%2 = 1-n%2 by omega] <;>
        cases n <;> rfl]
    exact ih _

end Decidability.M4N2.Gliders.Scan.T19.Power.Fib
