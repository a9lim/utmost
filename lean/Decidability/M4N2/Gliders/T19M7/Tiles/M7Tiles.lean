import Decidability.M4N2.Gliders.T19M7.Shared.T19Twin

/-!
# The other direction of M7

Read a finite right program exactly once. Store a word of tiles lying
to the left, nearest first. Tile R is the digit 1 and tile P is 01.
The two return states C and D correspond to prefixes 01 and 1.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Tiles

open Utmost

abbrev M := Sister.machine
abbrev Cfg := Config 4 2
abbrev R : Fin 2 := I
abbrev P : Fin 2 := O

def bits : Word → Word
  | [] => []
  | i :: x => if i = P then O :: I :: bits x else I :: bits x

inductive Val where
  | halt
  | c (x : Word)
  | d (x : Word)
  deriving DecidableEq, Repr

open Val

/-- Effect of an additional zero on the right. -/
def turn : Val → Val
  | halt => halt
  | c x => d (P :: x)
  | d x => c x

/-- C on an encoded left word. -/
def carry : Word → Val
  | [] => d []
  | i :: x => if i = P then d (R :: x) else turn (carry x)

mutual
  /-- Enter in A on the 1 immediately before the tiles. -/
  inductive H : Word → Val → Prop where
    | empty : H [] halt
    | last (x) : H (R :: x) (turn (turn (carry x)))
    | pair {x a b v} : H x a → One a b → One b v → H (P :: x) v
  /-- Execute a program 1. -/
  inductive One : Val → Val → Prop where
    | stop : One halt halt
    | keep (x) : One (c x) (c (R :: x))
    | call {x v} : H x v → One (d x) (turn v)
end

def beginH (x r : Word) : Cfg := .running 0 ⟨bits x, I, r⟩

def out : Val → Word → Cfg
  | halt, _ => .halted Tape.blank
  | c x, r => .running 2 (Tape.atR (O :: I :: bits x) r)
  | d x, r => .running 3 (Tape.atR (I :: bits x) r)

def enterC (x r : Word) : Cfg := .running 2 (Tape.atL (bits x) r)

variable {a b v : Val} {w x y z r : Word} {s t u : Cfg} {n : Nat}

theorem bitRP (i : Fin 2) : i = R ∨ i = P := (bit i).symm

theorem on0 (v : Val) (r : Word) :
    run M 1 (out v (O :: r)) = out (turn v) r := by
  cases v <;> cases r <;> rfl

theorem onC (x r : Word) :
    run M 3 (out (c x) (I :: r)) = out (c (R :: x)) r := by
  cases r <;> rfl

theorem onD (x r : Word) :
    run M 1 (out (d x) (I :: r)) = beginH x (O :: r) := rfl

theorem onCarry (x r : Word) : Reaches M (enterC x r) (out (carry x) r) := by
  induction x generalizing r with
  | nil => exact ⟨1,by cases r <;> rfl⟩
  | cons i x ih =>
    rcases bitRP i with rfl | rfl
    · have h : run M 1 (enterC (R :: x) r) = enterC x (O :: r) := by
        cases e : bits x <;> simp only [enterC,bits,e,show R ≠ P by decide,if_false] <;> rfl
      exact Reaches.trans ⟨1,h⟩ ((ih _).trans ⟨1,on0 _ _⟩)
    · exact ⟨1,by cases r <;> rfl⟩

theorem onLast (x r : Word) : Reaches M (beginH (R :: x) r)
    (out (turn (turn (carry x))) r) := by
  have h : run M 4 (beginH (R :: x) r) = enterC x (O :: O :: r) := by
    cases e : bits x <;> simp only [beginH,enterC,bits,e,show R ≠ P by decide,if_false] <;> rfl
  exact Reaches.trans ⟨4,h⟩
    ((onCarry _ _).trans ((show Reaches M _ _ from ⟨1,on0 _ _⟩).trans ⟨1,on0 _ _⟩))

theorem onPair (x r : Word) : run M 2 (beginH (P :: x) r) = beginH x (I :: I :: r) := rfl

abbrev Seen (n : Nat) (s : Cfg) := (run M n s).isHalted = true

/-- A compressed computation can only reduce the remaining time. -/
structure Works (s t : Cfg) : Prop where
  forward : ∀ {n}, Seen n s → Seen n t
  back : Halts M t → Halts M s

theorem Works.trans (p : Works s t) (q : Works t u) : Works s u :=
  ⟨fun h => q.forward (p.forward h), fun h => p.back (q.back h)⟩

theorem Works.iff (p : Works s t) : Halts M s ↔ Halts M t :=
  ⟨fun ⟨n,h⟩ => ⟨n,p.forward h⟩,p.back⟩

theorem works (h : Reaches M s t) : Works s t := by
  refine ⟨?_,h.halts_of⟩
  intro n g
  obtain ⟨k,rfl⟩ := h
  unfold Seen at *
  rw [← run_add,Nat.add_comm,run_add]
  cases e : run M n s with
  | running => rw [e] at g; contradiction
  | halted => rw [run_halted]; rfl

theorem first : Works (beginH [] r) (out halt r) := by
  refine ⟨fun {n} _ => ?_,fun _ => ⟨3,rfl⟩⟩
  unfold Seen out
  rw [run_halted]
  rfl

def ValidH (x : Word) (v : Val) := ∀ r, Works (beginH x r) (out v r)
def ValidOne (a b : Val) := ∀ r, Works (out a (I :: r)) (out b r)

theorem H.sound (h : H x v) : ValidH x v := by
  refine H.rec (motive_1 := fun x v _ => ValidH x v)
    (motive_2 := fun a b _ => ValidOne a b) ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun _ => first
  · exact fun _ _ => works (onLast _ _)
  · intro x a b v _ _ _ p q z r
    exact (works ⟨2,onPair x r⟩).trans ((p _).trans ((q _).trans (z _)))
  · exact fun _ => works ⟨0,rfl⟩
  · exact fun _ _ => works ⟨3,onC _ _⟩
  · intro x v _ p r
    exact (works ⟨1,onD x r⟩).trans ((p _).trans (works ⟨1,on0 _ _⟩))

theorem One.sound (p : One a b) : ValidOne a b := by
  cases p with
  | stop => exact fun _ => works ⟨0,rfl⟩
  | keep => exact fun _ => works ⟨3,onC _ _⟩
  | call p =>
    intro r
    exact (works ⟨1,onD _ _⟩).trans ((p.sound _).trans (works ⟨1,on0 _ _⟩))

def Has (k : Nat) := ∀ w r, Seen k (beginH w r) → ∃ v, H w v

theorem required_one {k : Nat} (ih : ∀ j, j < k → Has j) (a : Val) (r : Word)
    (h : Seen k (out a (I :: r))) : ∃ b, One a b := by
  cases a with
  | halt => exact ⟨_,.stop⟩
  | c x => exact ⟨_,.keep x⟩
  | d x =>
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨_,e⟩ := ih k (by omega) x (O :: r) h
      exact ⟨_,.call e⟩

theorem required (k : Nat) : Has k := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro w r h
    cases w with
    | nil => exact ⟨_,.empty⟩
    | cons i w =>
      rcases bitRP i with rfl | rfl
      · exact ⟨_,.last w⟩
      have g := (works ⟨2,onPair w r⟩).forward h
      have hv : ∃ a, H w a := by
        cases k with
        | zero => contradiction
        | succ k =>
          cases k with
          | zero => contradiction
          | succ k => exact ih k (by omega) w (I :: I :: r) h
      obtain ⟨a,p⟩ := hv
      have e := (p.sound _).forward g
      obtain ⟨b,t⟩ := required_one ih a _ e
      obtain ⟨v,u⟩ := required_one ih b _ ((t.sound _).forward e)
      exact ⟨v,.pair p t u⟩

theorem no_answer (h : ¬∃ v, H x v) (r : Word) : ¬ Halts M (beginH x r) :=
  fun ⟨n,g⟩ => h (required n x r g)

theorem H.unique (h : H x v) : ∀ {a}, H x a → v = a := by
  refine H.rec (motive_1 := fun x v _ => ∀ {a}, H x a → v = a)
    (motive_2 := fun a b _ => ∀ {v}, One a v → b = v) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ e; cases e; rfl
  · intro _ _ e; cases e; rfl
  · intro x a b v _ _ _ p q z _ e
    cases e with
    | pair g j k =>
      cases p g
      cases q j
      exact z k
  · intro _ e; cases e; rfl
  · intro _ _ e; cases e; rfl
  · intro x v _ p _ e
    cases e with
    | call h => exact congrArg turn (p h)

theorem One.unique (g : One a b) {v} (h : One a v) : b = v := by
  cases g with
  | stop => cases h; rfl
  | keep => cases h; rfl
  | call p =>
    cases h with
    | call q => exact congrArg turn (p.unique q)

/-- A finite input word is a program. Only a halt counts as acceptance. -/
inductive Accept : Val → Word → Prop where
  | done : Accept halt []
  | zero {v : Val} {w : Word} : Accept (turn v) w → Accept v (O :: w)
  | one {a b : Val} {w : Word} : One a b → Accept b w → Accept a (I :: w)

theorem no_more (v : Val) (h : Halts M (out v [])) : v = halt := by
  cases v with
  | halt => rfl
  | c x =>
    have e : Halts M (CDScan.scan [] (I :: O :: I :: bits x)) :=
      halts_of_halts_run M 1 _ h
    exact (CDScan.walks .turn _ e).elim
  | d x => exact (CDScan.walks .turn (I :: bits x) h).elim

theorem accept_iff (v : Val) (w : Word) : Accept v w ↔ Halts M (out v w) := by
  constructor
  · intro a
    induction a with
    | done => exact ⟨0,rfl⟩
    | zero _ ih => exact (works ⟨1,on0 _ _⟩).back ih
    | one p _ ih => exact (p.sound _).back ih
  · induction w generalizing v with
    | nil =>
      intro h
      cases no_more v h
      exact .done
    | cons i w ih =>
      intro h
      rcases bit i with rfl | rfl
      · exact .zero (ih _ ((works ⟨1,on0 _ _⟩).iff.mp h))
      obtain ⟨k,h⟩ := h
      obtain ⟨a,p⟩ := required_one (k := k) (fun j _ => required j) v w h
      exact .one p (ih _ ((p.sound _).iff.mp ⟨_,h⟩))

def entry (w : Word) : Tape 2 := ⟨[],O,w⟩
def Script (w : Word) := Accept (d []) w

theorem program (w : Word) : Script w ↔ HaltsFrom Sister.M 2 (entry w) := by
  rw [Sister.machine_eq]
  exact (accept_iff _ _).trans (works (s := .running 2 (entry w)) (t := out (d []) w) ⟨1,by cases w <;> rfl⟩).iff.symm

def right (w : Word) := O :: Sister.frame w

theorem sister (w : Word) : Script (right w) ↔ Sister.Accepts w := by
  rw [program,Sister.machine_eq]
  exact ⟨fun ⟨n,h⟩ => Sister.sound n w h,Sister.complete⟩

def Guard (f : Word → Bool) := ∀ w, f w = true ↔ Script w

variable {f : Word → Bool}

theorem reduce (e : Guard f) : Sister.Oracle (fun w => f (right w)) :=
  fun w => (e _).trans (sister w)

theorem decided (e : Guard f) : MachineDecidedBy Sister.M (Sister.decideWith (reduce e)) :=
  Sister.decided _

theorem guard_of_decided {g} (h : MachineDecidedBy Sister.M g) :
    Guard (fun w => g 2 (entry w)) := fun w => (h 2 _).trans (program w).symm

theorem test_left (x : Word) : HaltsFrom Sister.M 0 ⟨bits x, I, []⟩ ↔ H x halt := by
  rw [Sister.machine_eq]
  change Halts M (beginH x []) ↔ _
  constructor
  · intro h
    obtain ⟨n,t⟩ := h
    obtain ⟨v,p⟩ := required n _ _ t
    cases no_more v ((p.sound _).iff.mp ⟨_,t⟩)
    exact p
  · intro h
    exact (h.sound _).back ⟨0,rfl⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Tiles
