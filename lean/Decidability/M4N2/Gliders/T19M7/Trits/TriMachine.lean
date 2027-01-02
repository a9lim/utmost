import Decidability.M4N2.Gliders.T19M7.Trits.TriCross

/-!
# Checked finite calculations with a free data suffix and continuation

A step either interprets the next program bit or unfolds one leading
trit of a requested call. Equality after any number of steps certifies
both directions of a calculation, also on the partial M7 convention.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Engine

open Utmost W Result Joint Suffix Cross

inductive State
 | go : Tri.Result → State
 | callT : W → State

open State
abbrev Pair := State × Word

def Meaning (b : W) : State → Word → Tri.Result → Prop
 | go r => Suffix.Run (jump b) r
 | callT x => Finish b x

def Same (b : W) (u v : Pair) : Prop :=
  ∀ p r, Meaning b u.1 (u.2 ++ p) r ↔ Meaning b v.1 (v.2 ++ p) r

def step (b : W) : Pair → Pair
 | (callT e, w) => (go hit, w)
 | (callT (o x), w) => (callT x, O :: O :: w)
 | (callT (i x), w) => (callT x, I :: O :: w)
 | (callT (t x), w) => (go (nextW (t (jump b x))), w)
 | (go r, []) => (go r, [])
 | (go r, d :: w) =>
   if d = I then (go (turn r), w)
   else match r with
        | hit => (go hit, w)
        | nextW x => (go (nextW (jump b x)), w)
        | exit x => (callT x, I :: w)

def steps (b : W) : Nat → Pair → Pair
 | 0, c => c
 | n+1, c => steps b n (step b c)

variable {a b x y : W} {r v : Tri.Result} {w u z p : Word}
  {c d f : Pair} {s l : State} {n : Nat}

theorem correct (b : W) (c : Pair) : Same b c (step b c) := by
  intro p v
  rcases c with ⟨s,w⟩
  cases s with
  | callT x =>
    cases x with
    | e =>
      constructor
      · rintro ⟨r,h,g⟩
        cases h
        exact g
      · exact fun g => ⟨_,.endWord,g⟩
    | o x => exact Cross.zero
    | i x => exact Cross.one
    | t x => exact Cross.marker
  | go r =>
    cases w with
    | nil => exact Iff.rfl
    | cons j w =>
      rcases bit j with rfl|rfl
      · cases r with
        | hit =>
          constructor
          · intro h
            cases h with
            | zero h g => cases h; exact g
          · exact Suffix.Run.zero .stay
        | nextW _ => exact Cross.onD
        | exit _ => exact Cross.onN
      · exact bitI

theorem Same.chain (h : Same b c d) (g : Same b d f) : Same b c f :=
  fun p v => (h p v).trans (g p v)

theorem Same.append (h : Same b (s,w) (l,u)) (p : Word) :
    Same b (s,w ++ p) (l,u ++ p) := by
  intro z v
  change Meaning _ _ ((w ++ p) ++ z) _ ↔ Meaning _ _ ((u ++ p) ++ z) _
  rw [List.append_assoc,List.append_assoc]
  exact h _ _

theorem calculate (n : Nat) (h : steps b n c = d) : Same b c d := by
  subst d
  induction n generalizing c with
  | zero => exact fun _ _ => Iff.rfl
  | succ n ih => exact (correct b c).chain (ih (c := step b c))

theorem Same.finish (h : Same b (go r,w) (go v,[])) :
    Suffix.Run (jump b) r w v := by
  have g : Suffix.Run (jump b) r (w ++ []) v := (h [] v).mpr (Suffix.Run.nil _)
  rwa [List.append_nil] at g

theorem Same.run_iff (h : Same b (s,w) (l,u)) :
    Meaning b s w r ↔ Meaning b l u r := by
  simpa only [List.append_nil] using h [] r

theorem Same.at (h : Same b (s,w) (l,u)) :
    Meaning b s (w ++ p) r ↔ Meaning b l (u ++ p) r := h _ _

theorem empty : Same b (callT e,w) (go hit,w) := correct _ _

theorem stopped (b : W) (w : Word) : Suffix.Run (jump b) hit w hit := by
  induction w with
  | nil => exact .nil _
  | cons j _ ih =>
    rcases bit j with rfl|rfl
    · exact .zero .stay ih
    · exact .one ih

theorem discard (b : W) (w : Word) : Same b (go hit,w) (go hit,[]) := by
  intro p r
  constructor
  · intro h
    cases (stopped b (w ++ p)).det h
    exact stopped b _
  · intro h
    cases (stopped b p).det h
    exact stopped b _

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Engine
