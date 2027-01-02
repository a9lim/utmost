import Decidability.M4N2.Gliders.T19M7.Control.T19Formula

/-!
# A uniform finite-state interpreter

One fixed block size and one coding of transition tables suffice for every
alphabet, automaton, word length and assignment of accepting states.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Automata

open Utmost Control Formula

abbrev Q := Fin 6
abbrev Map6 := Q → Q
def Realizes (p : Word) (f : Map6) :=
  ∀ i, Sends p (state i.val) (state (f i).val)

variable {p q : Word} {f g : Map6}

theorem Realizes.next (h : Realizes p f) (k : Realizes q g) :
    Realizes (p ++ q) (g ∘ f) := fun i => (h i).thenDo (k (f i))

def copies : Nat → Word → Word
  | 0, _ => []
  | n+1, p => p ++ copies n p

theorem neutral (h : Realizes p id) (n : Nat) : Realizes (copies n p) id := by
  induction n with
  | zero => exact fun _ => ⟨[],fun _ => .nil _⟩
  | succ n ih => exact h.next ih

theorem size (n : Nat) (p : Word) :
    (stream (copies n p)).length = n * (stream p).length := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [copies,stream_append,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

def small := cycle ++ back
def big := expand (rotations [3,2,2,2,6])

theorem big_id : Realizes big id := by
  intro i
  have h := script (rotations [3,2,2,2,6]) i.val (by omega)
  rw [(by decide +kernel : ∀ i : Q, run (rotations [3,2,2,2,6]) i.val = i.val) i] at h
  exact h

def pad (n : Nat) : Word :=
  let b := (10*n)%21
  copies ((n-145*b)/21) small ++ copies b big

theorem pad_id (n : Nat) : Realizes (pad n) id :=
  (neutral (p := small) restore _).next (neutral big_id _)

theorem pad_size (n : Nat) (h : 2900 ≤ n) : (stream (pad n)).length = n := by
  simp only [pad,stream_append,List.length_append,size,
    show (stream small).length = 21 by decide +kernel,
    show (stream big).length = 145 by decide +kernel]
  omega

/-- Explicit enumeration keeps the choice of interpreter constructive. -/
def maps : List Q → List Map6
  | [] => [id]
  | i :: l => (maps l).flatMap fun f => (List.finRange 6).map fun a k =>
      if k = i then a else f k

theorem cover (f : Map6) (l : List Q) :
    ∃ g ∈ maps l, ∀ i ∈ l, g i = f i := by
  induction l with
  | nil => exact ⟨id,.head _,by simp⟩
  | cons i l ih =>
    obtain ⟨g,h,w⟩ := ih
    refine ⟨(fun k => if k = i then f i else g k),?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨g,h,List.mem_map.mpr ⟨f i,by simp,rfl⟩⟩
    · intro k e
      rcases List.mem_cons.mp e with rfl | m
      · simp
      simp only [w k m]
      split
      · subst k; rfl
      · rfl

theorem listed (f : Map6) : f ∈ maps (List.finRange 6) := by
  obtain ⟨g,h,w⟩ := cover f (List.finRange 6)
  have e : g = f := funext fun i => w i (by simp)
  exact e ▸ h

theorem finite_code (l : List Map6) :
    ∃ n : Nat, ∃ c : Map6 → Word, ∀ f ∈ l,
      Realizes (c f) f ∧ (stream (c f)).length ≤ n := by
  induction l with
  | nil => exact ⟨0,fun _ => [],by simp⟩
  | cons g l ih =>
    obtain ⟨n,c,h⟩ := ih
    obtain ⟨p,a⟩ := all_maps g
    refine ⟨max n (stream p).length,
      fun f => if ∀ i, g i = f i then p else c f,fun f m => ?_⟩
    dsimp only
    split
    · rename_i e
      have v : g = f := funext e
      subst f
      exact ⟨a,Nat.le_max_right _ _⟩
    · rename_i e
      have t := h f ((List.mem_cons.mp m).resolve_left (by rintro rfl; exact e fun _ => rfl))
      exact ⟨t.1,Nat.le_trans t.2 (Nat.le_max_left _ _)⟩

theorem uniform :
    ∃ n : Nat, 0 < n ∧ ∃ c : Map6 → Word, ∀ f,
      Realizes (c f) f ∧ (stream (c f)).length = n := by
  obtain ⟨n,c,h⟩ := finite_code (maps (List.finRange 6))
  refine ⟨n+2900,by omega,fun f => c f ++ pad (n+2900-(stream (c f)).length),fun f => ?_⟩
  obtain ⟨a,t⟩ := h f (listed f)
  refine ⟨a.next (pad_id _),?_⟩
  rw [stream_append,List.length_append,pad_size _ (by omega)]
  omega

variable {α : Type}

def execute (delta : α → Map6) : List α → Map6
  | [], i => i
  | a :: w, i => execute delta w (delta a i)

theorem sequence_ok {c : Map6 → Word} (h : ∀ f, Realizes (c f) f)
    (delta : α → Map6) (w : List α) :
    Realizes (w.flatMap (fun a => c (delta a))) (execute delta w) := by
  induction w with
  | nil => exact fun _ => ⟨[],fun _ => .nil _⟩
  | cons a w ih => exact (h (delta a)).next ih

theorem stream_flat (g : α → Word) (w : List α) :
    stream (w.flatMap g) = w.flatMap (fun a => stream (g a)) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.flatMap_cons,stream_append,ih]; rfl

def finalState (accept : Q → Bool) : Map6 :=
  fun i => ⟨(test (accept i) 0).val,by omega⟩

/-- Header sets the starting state, then one uniformly sized block per
letter and one final block to test acceptance. Nearest bit first. -/
def program (c : Map6 → Word) (start : Q) (delta : α → Map6)
    (accept : Q → Bool) (w : List α) : Word :=
  c (fun _ => start) ++ w.flatMap (fun a => c (delta a)) ++ c (finalState accept)

theorem program_size {n : Nat} {c : Map6 → Word} (h : ∀ f, (c f).length = n)
    (start : Q) (delta : α → Map6) (accept : Q → Bool) (w : List α) :
    (program c start delta accept w).length = (w.length+2) * n := by
  have a : (w.flatMap (fun x => c (delta x))).length = w.length * n := by
    induction w with
    | nil => exact (Nat.zero_mul _).symm
    | cons x w ih =>
      rw [List.flatMap_cons,List.length_append,ih,h,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [program,List.length_append,List.length_append,a,h,h,Nat.add_mul]
  omega

/-- One codebook, independent even of the alphabet. No input symbol
depends on the preceding or following symbols. The right tape is fixed. -/
theorem interpreter :
    ∃ n : Nat, 0 < n ∧ ∃ c : Map6 → Word, (∀ f, (c f).length = n) ∧
      ∀ (β : Type) (start : Q) (delta : β → Map6) (accept : Q → Bool) (w : List β) x,
        HaltsFrom (TM.ofCode 4 2 3854597411) 0
          (Formula.init (program c start delta accept w) x) ↔
        accept (execute delta w start) = true := by
  obtain ⟨n,d,c,h⟩ := uniform
  refine ⟨n,d,fun f => stream (c f),fun f => (h f).2,?_⟩
  intro β start delta accept w x
  have a := (h (fun _ => start)).1
  have g := sequence_ok (c := c) (fun f => (h f).1) delta w
  have t := (a.next g).next (h (finalState accept)).1
  have u := signal_iff (b := accept (execute delta w start)) (t 0) x
  rw [stream_append,stream_append,stream_flat] at u
  exact u

end Decidability.M4N2.Gliders.Scan.T19.Power.Automata
