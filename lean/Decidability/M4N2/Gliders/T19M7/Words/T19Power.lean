import Decidability.M4N2.Gliders.T19M7.Words.T19LongGap

/-!
# The T19 scan with two leading ones absorbed

J v = y means H (11v) = 11y. An absent value is a certified stop.
The rules for J use only an even leading run or a positive even or odd
gap after an odd run. They never call the original scan.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power

open Utmost LongGap

/-- 1^(2r+1) 0^(s+1) 1 v -/
abbrev arg (r s : Nat) (v : Word) : Word :=
  put I (2*r) (chunk (s+1) v)

mutual
  inductive J : Word → Option Word → Prop where
    | eof (r : Nat) : J (put I (2*r) []) (some (even r []))
    | zero (r : Nat) (t : Word) : J (put I (2*r) (O :: t)) (some (even r t))
    | last (r s : Nat) : J (put I (2*r) (I :: put O s [])) none
    | wall : J (chunk 2 []) none
    | inner {v} (r s : Nat) : J v none → J (arg r s v) none
    | call {v y z} (r s : Nat) : J v (some y) → Many (r+1) (put I s y) z →
        J (arg r s v) (z.map (List.cons I))

  inductive Many : Nat → Word → Option Word → Prop where
    | nil (x : Word) : Many 0 x (some x)
    | halt {x} (n : Nat) : J x none → Many (n+1) x none
    | cons {x y z n} : J x (some y) → Many n y z → Many (n+1) x z
end

variable {x y w v u : Word} {n k : Nat} {b : Option Word} {a : Out}

def Result (v : Word) : Option Word → Prop
  | none => Run (chunk 0 v) .done
  | some y => H (chunk 0 v) (chunk 0 y)

def out : Option Word → Out
  | none => .done
  | some y => .a (chunk 0 y)

def Iter (n : Nat) (x : Word) (b : Option Word) : Prop :=
  ∀ w, Run w (.a (chunk 0 x)) → Run (put I (2*n) w) (out b)

theorem start (h : H (chunk 0 v) (chunk 0 y)) (s : Nat) :
    Run (chunk (s+1) v) (.a (chunk 0 (put I s y))) := by
  cases h with
  | d a =>
    rcases inv a with ⟨_,_,e⟩ | ⟨_,e⟩ | ⟨_,d,e⟩ | ⟨_,b,_,_,e⟩
    · contradiction
    · contradiction
    · cases e
      show Run _ (.a (I :: I :: put I s _))
      rw [← put_end I s, ← put_end I s]
      exact .back (s+1) d
    · cases b <;> contradiction
  | a a =>
    rcases inv a with ⟨_,_,e⟩ | ⟨_,e⟩ | ⟨_,_,e⟩ | ⟨_,b,p,q,e⟩
    · contradiction
    · contradiction
    · contradiction
    · cases b with
      | done => contradiction
      | a | d =>
        cases e
        show Run _ (.a (I :: I :: put I s _))
        rw [← put_end]
        exact .again (s+1) p q

theorem startStop (h : Run (chunk 0 v) .done) (s : Nat) :
    Run (chunk (s+1) v) .done := by
  rcases inv h with ⟨_,rfl,_⟩ | ⟨d,_⟩ | ⟨_,_,e⟩ | ⟨_,b,p,q,e⟩
  · exact .again _ (show Run (chunk 2 []) (.a (wall .t19)) from .back 2 .blank) .wall
  · exact .done _ d
  · contradiction
  · cases b with
    | done => exact .again _ p q
    | a | d => contradiction

theorem sound (h : J v b) : Result v b := by
  refine J.rec (motive_1 := fun v b _ => Result v b)
    (motive_2 := fun n x b _ => Iter n x b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro r
    exact H.d (.back 0 (pairs_d .blank r))
  · intro r t
    exact H.d (.back 0 (pairs_d (.zero t) r))
  · intro r s
    exact Eval.done 0 (pairs_done (.last s) r)
  · exact Eval.wall
  · intro v r s _ ih
    exact Eval.done 0 (pairs_done (startStop ih s) r)
  · intro v y z r s _ _ a it
    have d := it _ (start a s)
    rw [Nat.mul_succ] at d
    cases z with
    | none => exact d
    | some z => exact H.a d
  · intro x w a
    exact a
  · intro x n _ ih w a
    rw [Nat.mul_succ, put_add]
    exact pairs_done (.again 0 a (show Run _ .done from ih)) n
  · intro x y z n _ _ h it w a
    rw [Nat.mul_succ, put_add]
    exact it _ (pair_a a h)

theorem solved (h : J v b) : Solved v := by
  apply child (k := 0)
  have e := sound h
  cases b with
  | none => exact ⟨_, e⟩
  | some y =>
    change H _ _ at e
    cases e with
    | d a => exact ⟨_, a⟩
    | a a => exact ⟨_, a⟩

theorem Many.snoc (p : Many n x (some y)) (e : J y b) : Many (n+1) x b := by
  induction n generalizing x with
  | zero =>
    cases p
    cases b with
    | none => exact .halt 0 e
    | some w => exact .cons e (.nil w)
  | succ n ih =>
    cases p with
    | cons t q => exact .cons t (ih q)

theorem Many.snocStop (p : Many n x none) : Many (n+1) x none := by
  induction n generalizing x with
  | zero => cases p
  | succ n ih =>
    cases p with
    | cons t q => exact .cons t (ih q)
    | halt _ d => exact .halt _ d

theorem J.raise (a : J w none) : J (chunk 0 w) none := by
  generalize e : (none : Option Word) = z at a
  cases a with
  | eof | zero => contradiction
  | last r s =>
    have d := J.last (r+1) s
    rw [Nat.mul_succ] at d
    exact d
  | wall =>
    exact J.call 1 1 (J.eof 0) (Many.halt 1 J.wall)
  | inner r s a =>
    have d := J.inner (r+1) s a
    rw [arg, Nat.mul_succ] at d
    exact d
  | @call v y b r s a c =>
    cases b with
    | some => contradiction
    | none =>
      have d := J.call (r+1) s a (Many.snocStop c)
      rw [arg, Nat.mul_succ] at d
      exact d

def Reading (w x : Word) : Prop :=
  ∃ r s v y u, w = arg r s v ∧ J v (some y) ∧
    Many r (put I s y) (some u) ∧ x = chunk 0 u

def Evidence (w : Word) : Out → Prop
  | .done => J w none ∧ (∀ t, w = chunk 0 t → J t none)
  | .d x => ∀ t, w = chunk 0 t → J t (some x)
  | .a x => Reading w x

def Next (w : Word) : Out → Prop
  | .done => J w none
  | .d x => J w (some x)
  | .a x => ∃ u, x = I :: u ∧ J w (some u)

theorem readPair (d : Evidence (chunk 0 w) a) : Next w a := by
  cases a with
  | done => exact d.2 w rfl
  | d x => exact d w rfl
  | a x =>
    obtain ⟨r,s,v,y,u,e,j,h,rfl⟩ := d
    cases r with
    | zero => simp [chunk, arg, put, O, I] at e
    | succ r =>
      rw [arg,Nat.mul_succ] at e
      have l : w = arg r s v := (List.cons.inj (List.cons.inj e).2).2
      exact ⟨_,rfl,l.symm ▸ J.call r s j h⟩

theorem stopEvidence (h : J w none) (k : Nat) :
    Evidence (chunk k w) .done := by
  cases k with
  | zero =>
    refine ⟨h.raise, fun t e => ?_⟩
    cases (List.cons.inj (List.cons.inj e).2).2
    exact h
  | succ k =>
    refine ⟨J.inner 0 k h, fun t e => ?_⟩
    simp [chunk, put, O, I] at e

theorem frontEvidence (h : J w (some x)) (k : Nat) :
    Evidence (chunk (k+1) w) (.a (put I k (chunk 0 x))) := by
  have e : put I k (chunk 0 x) = chunk 0 (put I k x) := by
    change put I k (I :: I :: x) = _
    rw [put_end, put_end]
    rfl
  exact ⟨0, k, w, x, _, rfl, h, .nil _, e⟩

theorem backEvidence (d : Run w (.d x)) (k : Nat) :
    Evidence (chunk k w) (turn .t19 k x) := by
  have q : J w (some (O :: O :: x)) := by
    obtain ⟨n,t,rfl,g⟩ := d_form d
    rcases g with ⟨rfl,rfl⟩ | rfl
    · exact .eof n
    · exact .zero n _
  cases k with
  | zero =>
    intro t e
    cases (List.cons.inj (List.cons.inj e).2).2
    exact q
  | succ k => exact frontEvidence q k

theorem crossed (h : Reading w x) (q : Evidence x a) (k : Nat) :
    Evidence (chunk k w) (cross .t19 k a) := by
  obtain ⟨r,s,v,y,u,rfl,j,p,rfl⟩ := h
  have z := readPair q
  have aux : ∀ t, J u (some t) →
      Reading (chunk k (arg r s v)) (put I k (chunk 0 t)) := by
    intro t ht
    have d := p.snoc ht
    cases k with
    | zero =>
      have e : chunk 0 (arg r s v) = arg (r+1) s v := by
        rw [arg,arg,Nat.mul_succ]; rfl
      exact ⟨r+1,s,v,y,t,e,j,d,rfl⟩
    | succ k =>
      have h : J (arg r s v) (some (I :: t)) := .call _ _ j d
      have g := frontEvidence h k
      change Reading _ (put I k (I :: I :: I :: t)) at g
      rw [put_end] at g
      exact g
  cases a with
  | done =>
    have h : J (arg r s v) none := J.call _ _ j (p.snoc z)
    exact stopEvidence h k
  | a t =>
    obtain ⟨_,rfl,u⟩ := z
    exact aux _ u
  | d t => exact aux _ z

theorem evidence (h : Run w a) : Evidence w a := by
  induction h with
  | blank => intro t e; contradiction
  | zero => intro t e; simp [chunk,O,I] at e
  | last k =>
    refine ⟨J.last 0 k, fun t e => ?_⟩
    exact (nil_ne_gap k 0 t (List.cons.inj e).2).elim
  | wall => exact stopEvidence .wall 0
  | long e => contradiction
  | done k _ ih => exact stopEvidence ih.1 k
  | back k h _ => exact backEvidence h k
  | again k _ _ ih it => exact crossed ih it k

theorem complete (h : Run (chunk 0 w) a) : ∃ b, J w b := by
  have q := readPair (evidence h)
  cases a with
  | done => exact ⟨none,q⟩
  | d x => exact ⟨some x,q⟩
  | a x =>
    obtain ⟨_,_,p⟩ := q
    exact ⟨_,p⟩

def TotalJ : Prop := ∀ w, ∃ b, J w b

theorem total_iff : TotalJ ↔ Total .t19 := by
  constructor
  · intro j w
    obtain ⟨_,h⟩ := j w
    exact solved h
  · intro t w
    obtain ⟨_,h⟩ := t (chunk 0 w)
    exact complete h

theorem decided_of_J (h : TotalJ) :
    MachineDecidedBy (TM.ofCode 4 2 3854597411) (decider (total_iff.mp h)) :=
  code_decided _

end Decidability.M4N2.Gliders.Scan.T19.Power
