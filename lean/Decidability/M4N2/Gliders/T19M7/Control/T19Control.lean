import Decidability.M4N2.Gliders.T19M7.Words.T19Program

/-!
# Finite control in the T19 evaluator

An instruction sequence is read from left to right. I prepends 1, O invokes J.
A partial evaluator inspects only a specified prefix, refusing any step
that might need a bit of the unknown suffix.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Control

open Utmost

inductive Acts : Word → Word → Word → Prop where
  | nil (x : Word) : Acts [] x x
  | push {p x y} : Acts p (I :: x) y → Acts (I :: p) x y
  | call {p x y z} : J x (some y) → Acts p y z → Acts (O :: p) x z

variable {p q w x y z v : Word} {n i j : Nat} {b c : Fin 2}

theorem Acts.append (a : Acts p w x) (h : Acts q x y) : Acts (p ++ q) w y := by
  induction a with
  | nil => exact h
  | push _ ih => exact .push (ih h)
  | call t _ ih => exact .call t (ih h)

def runLength (b : Fin 2) : Word → Option (Nat × Word)
  | [] => none
  | a :: w =>
    if a = b then (runLength b w).map fun (i,t) => (i+1,t)
    else some (0,w)

theorem read (q : runLength b w = some (i,x)) (h : b ≠ c) :
    w = put b i (c :: x) := by
  induction w generalizing i with
  | nil => contradiction
  | cons a w ih =>
    rw [runLength] at q
    split at q
    · rename_i d
      subst a
      cases g : runLength b w with
      | none => rw [g] at q; contradiction
      | some r =>
        obtain ⟨j,t⟩ := r
        rw [g] at q
        cases q
        exact congrArg (List.cons b) (ih g)
    · rename_i d
      cases q
      have : a = c := by
        rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl <;>
          rcases bit c with rfl | rfl <;> first | rfl | contradiction
      rw [this]
      rfl

theorem put_append (b : Fin 2) (i : Nat) (x w : Word) :
    put b i x ++ w = put b i (x ++ w) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [put,List.cons_append,ih]; rfl

def repeatCall (fn : Word → Option Word) : Nat → Word → Option Word
  | 0, w => some w
  | n+1, w => (fn w).bind (repeatCall fn n)

/-- Failure includes insufficient prefix, insufficient fuel and actual stops. -/
def prefixJ : Nat → Word → Option Word
  | 0, _ => none
  | k+1, w => do
    let (a,t) ← runLength I w
    if a % 2 = 0 then return put O (a+2) (I :: t)
    let (s,x) ← runLength O t
    let y ← prefixJ k x
    let z ← repeatCall (prefixJ k) (a/2+1) (put I s y)
    return I :: z

def Valid (fn : Word → Option Word) : Prop :=
  ∀ {w y}, fn w = some y → ∀ t, J (w ++ t) (some (y ++ t))

theorem repeat_ok {fn} (a : Valid fn) (q : repeatCall fn n w = some y) (t : Word) :
    Many n (w ++ t) (some (y ++ t)) := by
  induction n generalizing w with
  | zero => cases q; exact .nil _
  | succ n ih =>
    rw [repeatCall] at q
    cases e : fn w with
    | none => rw [e] at q; contradiction
    | some x =>
      rw [e] at q
      exact .cons (a e _) (ih (w := x) q)

theorem prefix_ok (n : Nat) : Valid (prefixJ n) := by
  induction n with
  | zero => intro w y q; contradiction
  | succ n ih =>
    intro w y h t
    rw [prefixJ] at h
    cases a : runLength I w with
    | none => rw [a] at h; contradiction
    | some u =>
      obtain ⟨m,v⟩ := u
      rw [a] at h
      simp only [Option.bind_eq_bind,Option.bind_some] at h
      rw [read a (show I ≠ O by decide),put_append,List.cons_append]
      split at h
      · rename_i p
        cases h
        rw [put_append,List.cons_append,show m = 2*(m/2) by omega]
        exact .zero _ _
      · rename_i p
        cases b : runLength O v with
        | none => rw [b] at h; contradiction
        | some z =>
          obtain ⟨s,x⟩ := z
          rw [b] at h
          simp only [Option.bind_some] at h
          cases c : prefixJ n x with
          | none => rw [c] at h; contradiction
          | some u =>
            rw [c] at h
            simp only [Option.bind_some] at h
            cases d : repeatCall (prefixJ n) (m/2+1) (put I s u) with
            | none => rw [d] at h; contradiction
            | some z =>
              rw [d] at h
              cases h
              have many := repeat_ok ih d t
              rw [put_append] at many
              rw [read b (show O ≠ I by decide),put_append,List.cons_append,
                show m = 2*(m/2)+1 by omega,put,← put_end]
              exact .call _ _ (ih c t) many

def runPrefix (n : Nat) : Word → Word → Option Word
  | [], w => some w
  | a :: p, w =>
    if a = I then runPrefix n p (I :: w)
    else (prefixJ n w).bind (runPrefix n p)

theorem run_ok (h : runPrefix n p w = some y) (t : Word) :
    Acts p (w ++ t) (y ++ t) := by
  induction p generalizing w with
  | nil => cases h; exact .nil _
  | cons a p ih =>
    rcases bit a with rfl | rfl
    · change (prefixJ n w).bind (runPrefix n p) = some y at h
      cases g : prefixJ n w with
      | none => rw [g] at h; contradiction
      | some x =>
        rw [g] at h
        exact .call (prefix_ok n g _) (ih (w := x) h)
    · exact .push (ih (w := I :: w) h)

def Sends (p x y : Word) : Prop :=
  ∃ r, ∀ t, Acts p (x ++ t) (y ++ (r ++ t))

theorem sends (n : Nat) (r : Word) (h : runPrefix n p x = some (y ++ r)) :
    Sends p x y := by
  refine ⟨r,fun t => ?_⟩
  rw [← List.append_assoc]
  exact run_ok h t

theorem Sends.thenDo (h : Sends p x y) (g : Sends q y z) : Sends (p ++ q) x z := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,g⟩ := g
  refine ⟨v ++ u,fun t => ?_⟩
  rw [List.append_assoc v]
  exact (h t).append (g _)

/-- Seven disjoint state prefixes. -/
def state : Nat → Word
  | 0 => [I,I,I,I,I,O,O,O,O,I,O,O,O,I,O,I,O,I]
  | 1 => [I,I,O,O,O,O,I,O,O,O,I,O,O]
  | 2 => [I,O,O,O,O,I,O,O,O,I,O,O,O,I,O,O]
  | 3 => [I,I,I,O,O,O,O,I,O,O,O,I,O,O,O,I,O,I]
  | 4 => [I,I,I,I,O,O,O,O,I,O,O,O,I,O,O]
  | 5 => [I,O,O,O,O,O,O,I,O,O,O,I,O,O,O,I,O,O]
  | 6 => [I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,O,O]
  | _ => []

def cycle : Word := [O,I]
def cycleTo : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 0
  | _ => 0

theorem cycle_acts (i : Nat) (h : i < 7) :
    Sends cycle (state i) (state (cycleTo i)) := by
  cases i
  · exact sends 24 [O,I,O,I,O,I,I,I] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [O] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [O,I,O,I,I,I] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [I,O,I,O] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [I,O] (by decide +kernel)
  rename_i i
  exfalso
  omega

def move : Word := [I,I,O,O,I,O,I,O,O,I,I,I,O,O,I,O,I]
def moveTo : Nat → Nat
  | 0 => 6
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 2
  | _ => 0

theorem move_acts (i : Nat) (h : i < 7) :
    Sends move (state i) (state (moveTo i)) := by
  cases i
  · exact sends 24 [I,O,I,I,O,I,I,O,I,O,O,O,I,O,I,O,I,I,O,I,O,I,O,I,I,I] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [O,I,O,I,O,I,I,O,I,O,I,O,I,I,O,I,O,I,O,I,I,O,I,O,O] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [O,I,O,O,O,O,O,I,O,I,O,O,I,O,I,O,I,O,I,O,I,I,I,I,O] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [O,O,I,O,I,O,I,I,O,I,O,O,O,I,O,I,I,I,O,O,I,O,I,I,I] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [O,I,O,I,I,I,I,O,I,I,O,I,O,O,O,I,O,I,O,I,I,O,I,O,O] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [O,I,O,I,I,I,I,O,O,I,O,I,O,O,I,O,I,O,I,I,O,I,O,I,O] (by decide +kernel)
  rename_i i
  cases i
  · exact sends 24 [O,I,O,I,O,I,I,O,I,O,I,I,O,I,I,O,I,O,I,I,O,I,I,I,I,O] (by decide +kernel)
  rename_i i
  exfalso
  omega

/-- Macro words use false for one cycle and true for the second instruction. -/
abbrev Script := List Bool

def expand : Script → Word
  | [] => []
  | false :: p => cycle ++ expand p
  | true :: p => move ++ expand p

def run : Script → Nat → Nat
  | [], i => i
  | false :: p, i => run p (cycleTo i)
  | true :: p, i => run p (moveTo i)

theorem stays : ∀ i : Fin 7, cycleTo i.val < 7 ∧ moveTo i.val < 7 := by decide +kernel

theorem script (p : Script) (i : Nat) (h : i < 7) :
    Sends (expand p) (state i) (state (run p i)) := by
  induction p generalizing i with
  | nil => exact ⟨[],fun _ => .nil _⟩
  | cons b p ih =>
    cases b with
    | false => exact (cycle_acts i h).thenDo (ih _ (stays ⟨i,h⟩).1)
    | true => exact (move_acts i h).thenDo (ih _ (stays ⟨i,h⟩).2)

abbrev S := Fin 6
def Known (f : S → S) : Prop :=
  ∃ p, ∀ i : S, Sends p (state i.val) (state (f i).val)

theorem via (p : Script) {f : S → S} (e : ∀ i : S, run p i.val = (f i).val) : Known f := by
  refine ⟨expand p,fun i => ?_⟩
  rw [← e]
  exact script p _ (Nat.lt_trans i.isLt (by decide))

theorem ident : Known id := ⟨[],fun _ => ⟨[],fun _ => .nil _⟩⟩

theorem Known.next {f g : S → S} (h : Known f) (t : Known g) : Known (g ∘ f) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,t⟩ := t
  exact ⟨p ++ q,fun i => (h i).thenDo (t (f i))⟩

def swap (i j k : S) := if k = i then j else if k = j then i else k
def setTo (i j k : S) := if k = i then j else k

def rotations : List Nat → Script
  | [] => []
  | [n] => List.replicate n false
  | n :: k :: l => List.replicate n false ++ true :: rotations (k :: l)

def star : Nat → Script
  | 0 => []
  | 1 => rotations [3,6,2,2,2,6,6,2,2,6]
  | 2 => rotations [0,6,2,2,2,6,2,2,6,6,2,2,6]
  | 3 => rotations [0,6,2,2,2,6,2,2,2,6]
  | 4 => rotations [0,2,2,2,6,2,2,2,6,2,2,6]
  | 5 => rotations [0,6,2,2,6,2,2,2,6,6,2,2,6]
  | _ => []

theorem star_ok : ∀ i k : S, run (star i.val) k.val = (swap 0 i k).val := by
  decide +kernel

theorem star_known (i : S) : Known (swap 0 i) := via _ (star_ok i)

theorem set_known : Known (setTo 0 2) := via [true,true] (by decide +kernel)

theorem Known.congr {f g : S → S} (h : Known f) (q : ∀ i, f i = g i) : Known g :=
  (funext q : f = g) ▸ h

theorem swap_known (i j : S) : Known (swap i j) := by
  by_cases e : j = 0
  · subst j
    exact (star_known i).congr
      ((by decide +kernel : ∀ a x : S, swap 0 a x = swap a 0 x) i)
  have eq : ∀ a b : S, b ≠ 0 → ∀ x : S,
      swap 0 a (swap 0 b (swap 0 a x)) = swap a b x ∨ a = b := by decide +kernel
  by_cases d : i = j
  · subst i
    exact ident.congr ((by decide +kernel : ∀ a x : S, x = swap a a x) j)
  exact (((star_known i).next (star_known j)).next (star_known i)).congr
    (fun x => (eq i j e x).resolve_right d)

theorem setTo_known (i j : S) : Known (setTo i j) := by
  by_cases e : i = j
  · subst i
    exact ident.congr ((by decide +kernel : ∀ a x : S, x = setTo a a x) j)
  have eq : ∀ a b : S, a ≠ b → ∀ x : S,
      let p := swap 0 a
      let q := swap (p 2) b
      q (p (setTo 0 2 (p (q x)))) = setTo a b x := by decide +kernel
  have p := star_known i
  have q := swap_known (swap 0 i 2) j
  exact ((((q.next p).next set_known).next p).next q).congr (eq i j e)

theorem swap_inj : ∀ a b x y : S, swap a b x = swap a b y → x = y := by decide +kernel

/-- Set the requested values on l. Unassigned inputs retain distinct
images that are free for use in subsequent steps. -/
theorem partial_map (f : S → S) (l : List S) :
    ∃ g, Known g ∧ (∀ i ∈ l, g i = f i) ∧ (∀ i ∉ l, ∀ j, g i = g j → i = j) := by
  induction l with
  | nil => exact ⟨id,ident,by simp,fun _ _ _ a => a⟩
  | cons i l ih =>
    obtain ⟨g,k,h,d⟩ := ih
    by_cases m : i ∈ l
    · exact ⟨g,k,by simpa [h i m] using h,fun a b => d a (fun t => b (.tail _ t))⟩
    by_cases q : ∃ j ∈ l, g j = f i
    · obtain ⟨j,t,r⟩ := q
      refine ⟨_,k.next (setTo_known (g i) (f i)),?_,?_⟩
      · intro x a
        rcases List.mem_cons.mp a with rfl | a
        · simp [setTo]
        have ne : g x ≠ g i := fun eq => m ((d i m x eq.symm) ▸ a)
        simp [setTo,h x a,show f x ≠ g i by rw [← h x a]; exact ne]
      · intro x a y b
        have ne : x ≠ i := fun e => a (List.mem_cons.mpr (.inl e))
        have u : x ∉ l := fun t => a (.tail _ t)
        have nx : g x ≠ g i := fun eq => ne (d x u i eq)
        simp only [Function.comp_apply,setTo,if_neg nx] at b
        split at b
        · have e := d x u j (b.trans r.symm)
          exact (u (e.symm ▸ t)).elim
        · exact d x u y b
    · refine ⟨_,k.next (swap_known (g i) (f i)),?_,?_⟩
      · intro x a
        rcases List.mem_cons.mp a with rfl | a
        · simp [swap]
        have ne : g x ≠ g i := fun eq => m ((d i m x eq.symm) ▸ a)
        have u : g x ≠ f i := fun eq => q ⟨x,a,eq⟩
        simp only [Function.comp_apply,swap,if_neg ne,if_neg u]
        exact h x a
      · intro x a y b
        exact d x (fun t => a (.tail _ t)) y (swap_inj _ _ _ _ b)

theorem all_maps (f : S → S) : Known f := by
  obtain ⟨g,k,h,_⟩ := partial_map f (List.finRange 6)
  exact k.congr fun i => h i (by simp)

open Program

theorem Acts.parts (a : Acts (p ++ q) x y) : ∃ w, Acts p x w ∧ Acts q w y := by
  induction p generalizing x with
  | nil => exact ⟨_,.nil _,a⟩
  | cons b p ih =>
    rw [List.cons_append] at a
    cases a with
    | push h =>
      obtain ⟨_,f,g⟩ := ih h
      exact ⟨_,.push f,g⟩
    | call t h =>
      obtain ⟨_,f,g⟩ := ih h
      exact ⟨_,.call t f,g⟩

theorem Acts.rev (a : Acts p x y) (t : execute q w (some x)) :
    execute (p.reverse ++ q) w (some y) := by
  induction a generalizing q with
  | nil => exact t
  | push _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih
    exact ⟨_,t,rfl⟩
  | call j _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih
    exact Or.inr ⟨_,t,.cons j (.nil _)⟩

theorem as_input (a : Acts (cycle ++ p ++ cycle) x y) :
    J (I :: pack (I :: p).reverse x) (some y) := by
  rw [compile]
  obtain ⟨u,h,g⟩ := a.parts
  change Acts (O :: I :: p) _ _ at h
  cases h with
  | call j r =>
    have t := r.rev (w := x) (q := []) j
    rw [List.append_nil] at t
    change Acts [O,I] _ _ at g
    cases g with
    | call j s =>
      cases s with
      | push z =>
        cases z
        exact ⟨_,.inr ⟨_,t,.cons j (.nil _)⟩,rfl⟩

def back : Word := expand (List.replicate 6 false)

theorem restore (i : S) : Sends (cycle ++ back) (state i.val) (state i.val) := by
  have t := script (List.replicate 7 false) i.val (by omega)
  rw [(by decide +kernel : ∀ i : S, run (List.replicate 7 false) i.val = i.val) i] at t
  exact t

theorem wrap (h : Sends p (state i) (state j)) (a : i < 6) (b : j < 6) :
    Sends (cycle ++ (back ++ p ++ back) ++ cycle) (state i) (state j) := by
  have u := ((restore ⟨i,a⟩).thenDo h).thenDo (restore ⟨j,b⟩)
  have e : cycle ++ (back ++ p ++ back) ++ cycle =
      (cycle ++ back) ++ p ++ (cycle ++ back) := by
    have l : back ++ cycle = cycle ++ back := by rfl
    simp only [List.append_assoc,l]
  rw [e]
  exact u

theorem distinguish (i j : Fin 7) (h : state i.val ++ w = state j.val ++ x) : i = j := by
  have len : ∀ k : Fin 7, 6 ≤ (state k.val).length := by decide +kernel
  have d : ∀ i j : Fin 7, (state i.val).take 6 = (state j.val).take 6 → i = j :=
    by decide +kernel
  have e := congrArg (List.take 6) h
  rw [List.take_append_of_le_length (len i),List.take_append_of_le_length (len j)] at e
  exact d i j e

/-- One program for each transition table. Every starting state is accepted
with any suffix. Extra bits separate the final state from the old suffix. -/
theorem one_input (f : S → S) :
    ∃ p, ∀ i : S, ∃ r, ∀ t,
      J (I :: pack p (state i.val ++ t)) (some (state (f i).val ++ (r ++ t))) := by
  obtain ⟨p,h⟩ := all_maps f
  refine ⟨(I :: (back ++ p ++ back)).reverse,fun i => ?_⟩
  obtain ⟨r,g⟩ := wrap (h i) i.isLt (f i).isLt
  exact ⟨r,fun t => as_input (g t)⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Control
