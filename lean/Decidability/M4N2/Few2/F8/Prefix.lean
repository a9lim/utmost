import Decidability.M4N2.Few2.F8.Scan

/-!
# Consecutive C returns with three leading ones

Write K(w) = y if the D scan of w returns in C with 111y.
A seven-state quotient of the first four bits (zero-padded)
bounds the length of every K chain by two. This includes
words on which no return has yet been established.
-/

namespace Decidability.M4N2.Few2.F8

open Out

/-- In order, 000, 10, (010 or 0110), 110, 001, 111, 0111. -/
abbrev Head := Fin 7

def z : Head → Head
  | 0 | 4 => 0
  | 1 | 3 => 2
  | 2 | 6 => 4
  | _ => 6

def o : Head → Head
  | 1 => 3
  | 3 | 5 => 5
  | _ => 1

def head : Word → Head
  | [] => 0
  | i :: w => if i = O then z (head w) else o (head w)

abbrev o2 (i : Head) := o (o i)
abbrev three (i : Head) := o (o2 i)

def height : Head → Nat
  | 2 => 2
  | 0 | 6 => 1
  | _ => 0

def A (i j : Head) : Prop := i = 2 ∧ j = 6

def B : Head → Head → Bool
  | 3, j => j == 0 || j == 4 || j == 5 || j == 6
  | 4, j => j == 6
  | 5, j => j == 2 || j == 6
  | _, _ => false

def C : Head → Head → Bool
  | 0, j => j == 0 || j == 4 || j == 5 || j == 6
  | 1, j => j == 2 || j == 6
  | 2, j | 6, j => j == 4 || j == 5
  | 4, j => j == 0 || j == 6
  | _, j => j == 6

theorem passC : ∀ i j, C i j → C (z i) (z j) ∧ B (o2 i) j := by decide +kernel
theorem passA : ∀ i j, A i j → B (z i) j := by unfold A; decide +kernel
theorem passB : ∀ i j, B i j → C (o2 i) (z (three j)) := by decide +kernel
theorem nestedB : ∀ i j k, B i j → B j k → A (z i) (z (three k)) := by
  unfold A
  decide +kernel

theorem nestedC : ∀ i j k, B i j → C j k →
    C (z i) (three k) ∧ height k < height (z i) := by decide +kernel

def Bound (i : Head) : Out → Prop
  | stop => True
  | a x => A i (head x)
  | b x => B i (head x)
  | c x => C i (head x) ∧ ∀ y, x = Q y → height (head y) < height i

variable {w x y : Word} {r : Out}

theorem Eval.bound (p : Eval w r) : Bound (head w) r := by
  induction p with
  | nil => trivial
  | one => exact ⟨rfl,fun _ e => nomatch e⟩
  | ten =>
    exact ⟨(by decide +kernel : ∀ i, C (o (z i)) (z (o i))) _,fun _ e => nomatch e⟩
  | two p ih =>
    cases ‹Out› with
    | stop | a => trivial
    | b => exact ⟨passB _ _ ih,fun _ e => nomatch e⟩
    | c => exact (passC _ _ ih.1).2
  | end0 => trivial
  | onA _ ih => exact passA _ _ ih
  | onC _ ih => exact ⟨(passC _ _ ih.1).1,fun _ e => nomatch e⟩
  | call p q ih jh =>
    cases ‹Out› with
    | stop | a => trivial
    | b => exact nestedB _ _ _ ih jh
    | c =>
      have u := nestedC _ _ _ ih jh.1
      exact ⟨u.1,fun _ e => by cases e; exact u.2⟩

def K (y w : Word) : Prop := Eval w (c (Q y))

theorem K.falls (p : K y w) : height (head y) < height (head w) :=
  Eval.bound p |>.2 y rfl

theorem no_three {v : Word} (p : K x w) (q : K y x) (t : K v y) : False := by
  have h := (by decide : ∀ i, height i ≤ 2) (head w)
  have := p.falls
  have := q.falls
  have := t.falls
  omega

theorem sharp :
    K [O,I,I,I,O,O,I] [O,I,I,O,I,O,I,I] ∧ K [O,O,I,I] [O,I,I,I,O,O,I] :=
  ⟨.call (.two (.onC .ten)) (.onC (.call (.two .one) (.onC .one))),
   .call (.two .ten) (.onC .ten)⟩


/-- The scan of 01111w can ask for the scan of 01111y when
w returns with tag B and payload 1y. -/
def Link (y w : Word) : Prop := Eval w (b (I :: y))

theorem triple (p : Eval w (c (I :: x))) : ∃ t, x = P t := by
  generalize e : c (I :: x) = r at p
  cases p with
  | two q => cases ‹Out› <;> cases e
  | call _ q =>
    cases ‹Out› <;> cases e
    exact ⟨_,rfl⟩
  | _ => cases e

theorem Link.split (h : Link y w) :
    ∃ v u, w = P v ∧ y = P u ∧ K u v := by
  unfold Link at h
  generalize e : b (I :: y) = r at h
  cases h with
  | onA p =>
    cases e
    have h := p.bound
    have m : ∀ i, o i ≠ 6 := by decide
    exact False.elim (m _ h.2)
  | two p =>
    cases ‹Out› <;> cases e
    obtain ⟨_,rfl⟩ := triple p
    exact ⟨_,_,rfl,rfl,p⟩
  | call => cases ‹Out› <;> cases e
  | _ => cases e

theorem Link.next (h : Link y w) :
    Edge (L (I :: y)) (L (I :: w)) :=
  .nested (.two (.two h))

theorem K.link (p : K y w) : Link (P y) (P w) := Eval.two p

theorem Link.no_three {v : Word} (p : Link x w) (q : Link y x) (t : Link v y) : False := by
  obtain ⟨_,_,rfl,rfl,a⟩ := p.split
  obtain ⟨_,_,e,rfl,b⟩ := q.split
  cases e
  obtain ⟨_,_,e,rfl,c⟩ := t.split
  cases e
  exact F8.no_three a b c

end Decidability.M4N2.Few2.F8
