import Decidability.M4N2.Gliders.T19M7.Control.T19Control

/-!
# Finite space for the two-rule evaluator

On a successful J call every implicit blank increases the answer length
by one beyond the usual two. Supplying exactly that many trailing zeros
makes the evaluation valid for every suffix. The prefix evaluator needs
at most the length of the supplied word as its recursion depth.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Space

open Utmost Control

variable {m n i j r s : Nat} {w x y z u v t : Word} {b : Option Word}

theorem read_all {a b : Fin 2} (h : a ≠ b) (n : Nat) (w : Word) :
    runLength a (put a n (b :: w)) = some (n,w) := by
  induction n with
  | zero => simp [put,runLength,Ne.symm h]
  | succ n ih => simp [put,runLength,ih]

theorem even_run (n i : Nat) (t : Word) :
    prefixJ (n+1) (put I (2*i) (O :: t)) = some (even i t) := by
  rw [prefixJ,read_all (show I ≠ O by decide)]
  simp only [Option.bind_eq_bind,Option.bind_some,show 2*i%2 = 0 by omega,if_true]
  rfl

theorem odd_run (a : prefixJ n w = some y)
    (h : repeatCall (prefixJ n) (r+1) (put I s y) = some z) :
    prefixJ (n+1) (arg r s w) = some (I :: z) := by
  have g : arg r s w = put I (2*r+1) (O :: put O s (I :: w)) := by
    rw [put,← put_end]; rfl
  rw [g,prefixJ,read_all (show I ≠ O by decide)]
  simp only [Option.bind_eq_bind,Option.bind_some,show (2*r+1)%2 ≠ 0 by omega,
    if_false,read_all (show O ≠ I by decide),a,show (2*r+1)/2=r by omega,h]
  rfl

def Account (k : Nat) (f : Nat → Word → Option Word) (w : Word) (b : Option Word) : Prop :=
  ∀ y, b = some y → ∃ j, y.length = w.length + 2*k + j ∧
    ∀ n, y.length ≤ n+2 → ∀ t, f n (w ++ put O j t) = some (y ++ t)

def reps (k n : Nat) := repeatCall (prefixJ n) k
abbrev One := Account 1 prefixJ
abbrev Several (k : Nat) := Account k (reps k)

theorem join (a : One w (some x)) (h : Several m x (some y)) :
    Several (m+1) w (some y) := by
  intro z e
  cases e
  obtain ⟨i,g,d⟩ := a _ rfl
  obtain ⟨j,p,f⟩ := h _ rfl
  refine ⟨i+j,by omega,fun n r t => ?_⟩
  rw [reps,repeatCall,put_add,d n (by omega),Option.bind_some]
  exact f n r t

theorem call (a : One w (some x)) (h : Several (r+1) (put I s x) (some y)) :
    One (arg r s w) (some (I :: y)) := by
  intro z e
  cases e
  obtain ⟨i,g,d⟩ := a _ rfl
  obtain ⟨j,p,f⟩ := h _ rfl
  rw [length_put] at p
  refine ⟨i+j,?_,fun n v t => ?_⟩
  · simp only [arg,chunk,length_put,List.length_cons]
    omega
  · rw [List.length_cons] at v
    cases n with
    | zero => omega
    | succ n =>
      have q := f n (by omega) t
      rw [put_append] at q
      rw [arg,chunk,put_append,List.cons_append,put_append,List.cons_append,
        put_add O i j,List.cons_append]
      exact odd_run (d n (by omega) _) q

theorem one (h : J w b) : One w b := by
  refine J.rec (motive_1 := fun w b _ => One w b)
    (motive_2 := fun n x b _ => Several n x b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro r y e
    cases e
    refine ⟨1,by simp [even,gap,length_put],fun n t u => ?_⟩
    simp only [even,gap,length_put,List.length_cons,List.length_nil] at t
    cases n with
    | zero => omega
    | succ n =>
      rw [put_append,List.nil_append,even,gap,put_append,List.cons_append,List.nil_append]
      exact even_run _ _ _
  · intro r x y e
    cases e
    refine ⟨0,?_,fun n t u => ?_⟩
    · simp only [even,gap,length_put,List.length_cons]
      omega
    simp only [even,gap,length_put,List.length_cons] at t
    cases n with
    | zero => omega
    | succ n =>
      rw [put_append,List.cons_append,even,gap,put_append,List.cons_append]
      exact even_run _ _ _
  · intro _ _ _ e; contradiction
  · intro _ e; contradiction
  · intro _ _ _ _ _ _ e; contradiction
  · intro v y z r s _ _ a g
    cases z with
    | none => intro _ e; contradiction
    | some => exact call a g
  · intro x y e
    cases e
    exact ⟨0,by omega,fun _ _ _ => rfl⟩
  · intro _ _ _ _ _ e; contradiction
  · intro x y z n _ _ a g
    cases z with
    | none => intro _ e; contradiction
    | some => exact join a g

/-- Remove the last explicit blank. It may already have been used by
the computation, or it may still be present on the answer. -/
def Trim (f : Word → Option Word → Prop) (w : Word) (b : Option Word) :=
  ∀ x y, w = x ++ [O] → b = some y → ∃ z, f x (some z) ∧ (y = z ∨ y = z ++ [O])

theorem last_cell (w : Word) : w = [] ∨ ∃ u a, w = u ++ [a] := by
  induction w with
  | nil => exact .inl rfl
  | cons a w ih =>
    rcases ih with rfl | ⟨u,b,rfl⟩
    · exact .inr ⟨[],a,rfl⟩
    exact .inr ⟨a :: u,b,rfl⟩

theorem matching {a b : Fin 2} (h : x ++ [a] = y ++ [b]) : x = y ∧ a = b := by
  have t := congrArg List.reverse h
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at t
  exact ⟨List.reverse_inj.mp t.2,t.1⟩

theorem trim_ones (n : Nat) (h : put I n [] = x ++ [O]) : False := by
  cases n with
  | zero => cases x <;> contradiction
  | succ n =>
    have g : put I n [] ++ [I] = x ++ [O] := by
      rw [put_append,List.nil_append,put_end]
      exact h
    have := (matching g).2
    contradiction

theorem trim_zero (r : Nat) (w : Word) :
    Trim J (put I (2*r) (O :: w)) (some (even r w)) := by
  intro x y g e
  cases e
  rcases last_cell w with rfl | ⟨u,b,rfl⟩
  · have a : put I (2*r) [] ++ [O] = x ++ [O] := by
      rw [put_append,List.nil_append]; exact g
    rw [← (matching a).1]
    exact ⟨_,.eof _,.inl rfl⟩
  have a : put I (2*r) (O :: u) ++ [b] = x ++ [O] := by
    rw [put_append,List.cons_append]; exact g
  obtain ⟨rfl,rfl⟩ := matching a
  exact ⟨_,.zero _ _,.inr (by rw [even,gap,even,gap,put_append,List.cons_append])⟩

theorem trim_arg (h : arg r s v = x ++ [O]) :
    ∃ t, v = t ++ [O] ∧ x = arg r s t := by
  rcases last_cell v with rfl | ⟨u,b,rfl⟩
  · have g : put I (2*r) (I :: put O (s+1) []) ++ [I] = x ++ [O] := by
      rw [put_append,List.cons_append,put_append,List.nil_append]
      exact h
    have := (matching g).2
    contradiction
  have g : arg r s u ++ [b] = x ++ [O] := by
    rw [arg,chunk,put_append,List.cons_append,put_append,List.cons_append]
    exact h
  obtain ⟨rfl,rfl⟩ := matching g
  exact ⟨u,rfl,rfl⟩

theorem trim (h : J w b) : Trim J w b := by
  refine J.rec (motive_1 := fun w b _ => Trim J w b)
    (motive_2 := fun n x b _ => Trim (Many n) x b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro r x y g; exact (trim_ones (2*r) g).elim
  · exact trim_zero
  · intro _ _ _ _ _ e; cases e
  · intro _ _ _ e; cases e
  · intro _ _ _ _ _ _ _ _ e; cases e
  · intro v y z r s _ t a g x u e d
    obtain ⟨w,rfl,rfl⟩ := trim_arg e
    cases z with
    | none => cases d
    | some z =>
      cases d
      obtain ⟨q,h,j⟩ := a w y rfl rfl
      rcases j with rfl | rfl
      · exact ⟨_,.call _ _ h t,.inl rfl⟩
      obtain ⟨p,hp,r⟩ := g (put I s q) z (put_append _ _ _ _).symm rfl
      refine ⟨_,.call _ _ h hp,?_⟩
      rcases r with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  · intro w x y g e
    cases e
    exact ⟨_,.nil _,.inr g⟩
  · intro _ _ _ _ _ _ _ e; cases e
  · intro x y z n _ t a g u v e d
    cases d
    obtain ⟨q,h,j⟩ := a u y e rfl
    rcases j with rfl | rfl
    · exact ⟨_,.cons h t,.inl rfl⟩
    obtain ⟨p,hp,r⟩ := g q _ rfl rfl
    exact ⟨_,.cons h hp,r⟩

theorem suffix (h : J (w ++ put O n []) (some y)) :
    ∃ z, J w (some z) ∧ z.length ≤ y.length := by
  induction n generalizing y with
  | zero =>
    rw [put,List.append_nil] at h
    exact ⟨_,h,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨v,g,t⟩ := trim h (w ++ put O n []) y (by
      rw [List.append_assoc,put_append,List.nil_append,put_end]; rfl) rfl
    obtain ⟨z,k,d⟩ := ih g
    refine ⟨z,k,?_⟩
    rcases t with rfl | rfl
    · exact d
    rw [List.length_append]
    omega

def Cost (k : Nat) (f : Word → Option Word) :=
  ∀ {w y}, f w = some y → y.length = w.length + 2*k

theorem times_cost {f : Word → Option Word} (h : Cost 1 f) (n : Nat) :
    Cost n (repeatCall f n) := by
  induction n with
  | zero =>
    intro x y g
    cases g
    omega
  | succ n ih =>
    intro x y g
    rw [repeatCall] at g
    cases e : f x with
    | none => rw [e] at g; contradiction
    | some z =>
      rw [e] at g
      have u := ih (w := z) g
      have t := h e
      omega

theorem prefix_cost (n : Nat) : Cost 1 (prefixJ n) := by
  induction n with
  | zero => intro w y h; contradiction
  | succ n ih =>
    intro w y h
    rw [prefixJ] at h
    cases a : runLength I w with
    | none => rw [a] at h; contradiction
    | some u =>
      obtain ⟨m,v⟩ := u
      rw [a] at h
      simp only [Option.bind_eq_bind,Option.bind_some] at h
      rw [Control.read a (show I ≠ O by decide)]
      split at h
      · cases h
        simp only [length_put,List.length_cons]
        omega
      · cases b : runLength O v with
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
              have i := ih c
              have j := times_cost ih _ d
              rw [length_put] at j
              rw [Control.read b (show O ≠ I by decide)]
              simp only [length_put,List.length_cons]
              omega

theorem unique (h : J w (some x)) (g : J w (some y)) : x = y := by
  have a : H _ _ := sound h
  have b : H _ _ := sound g
  cases a with
  | a t =>
    cases b with
    | a u =>
      have q := LongGap.unique t u
      cases q
      rfl
    | d u => have := LongGap.unique t u; contradiction
  | d t =>
    cases b with
    | a u => have := LongGap.unique t u; contradiction
    | d u => exact Out.d.inj (LongGap.unique t u)

theorem enough (g : prefixJ n w = some y) (m : Nat) (h : w.length ≤ m) :
    prefixJ m w = some y := by
  have t := prefix_ok _ g []
  rw [List.append_nil,List.append_nil] at t
  obtain ⟨k,e,p⟩ := one t _ rfl
  have a := prefix_cost _ g
  have d := p m (by omega) []
  rw [show k = 0 by omega,put,List.append_nil,List.append_nil] at d
  exact d

def probe (w : Word) (k : Nat) :=
  prefixJ (w.length+k) (w ++ put O k [])

theorem padded (h : J w (some y)) (e : y.length = w.length + 2 + i)
    (a : i ≤ j) :
    probe w j = some (y ++ put O (j-i) []) := by
  obtain ⟨k,d,p⟩ := one h _ rfl
  have t := p (w.length+j) (by omega) (put O (j-i) [])
  rw [← put_add,show k+(j-i)=j by omega] at t
  exact t

/-- Prefix success with k extra blanks is equivalent to an ordinary
successful call with the given answer length bound. The surplus blanks
are unchanged on the answer. -/
theorem calibrated (w z : Word) (k : Nat) :
    probe w k = some z ↔
      ∃ (y : Word) (i : Nat), J w (some y) ∧ y.length = w.length + 2 + i ∧
        i ≤ k ∧ z = y ++ put O (k-i) [] := by
  constructor
  · intro h
    have d := prefix_ok _ h []
    rw [List.append_nil,List.append_nil] at d
    obtain ⟨y,g,p⟩ := suffix d
    obtain ⟨i,e,_⟩ := one g _ rfl
    have b := prefix_cost _ h
    rw [List.length_append,length_put,List.length_nil] at b
    have a : i ≤ k := by omega
    exact ⟨y,i,g,e,a,Option.some.inj (h.symm.trans (padded g e a))⟩
  · rintro ⟨y,i,g,e,a,rfl⟩
    exact padded g e a

theorem minimum (h : J w (some y)) :
    ∃ i, y.length = w.length + 2 + i ∧ probe w i = some y ∧
      (∀ j, j < i → probe w j = none) ∧
      (∀ t, J (w ++ put O i t) (some (y ++ t))) := by
  obtain ⟨i,e,p⟩ := one h _ rfl
  refine ⟨i,e,?_,?_,?_⟩
  · have a := padded h e (Nat.le_refl i)
    rw [Nat.sub_self,put,List.append_nil] at a
    exact a
  · intro j a
    cases t : probe w j with
    | none => rfl
    | some z =>
      obtain ⟨v,k,d,r,u,_⟩ := (calibrated _ _ _).mp t
      have g := unique h d
      subst v
      exfalso
      omega
  · intro t
    have g := prefix_ok _ (p y.length (by omega) t) []
    rw [List.append_nil,List.append_nil] at g
    exact g

theorem finite_prefix (w : Word) :
    (∃ y, J w (some y)) ↔ ∃ i y, probe w i = some y := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨i,_,p,_⟩ := minimum h
    exact ⟨i,y,p⟩
  · rintro ⟨i,z,h⟩
    obtain ⟨y,_,g,_⟩ := (calibrated _ _ _).mp h
    exact ⟨y,g⟩

/-- Exact cutoff even if a different way of evaluating prefixes is used.
With a smaller gap, appending blanks already contradicts the required
unchanged suffix. -/
theorem least_gap (h : J w (some y)) :
    ∃ i, y.length = w.length + 2 + i ∧
      (∀ t, J (w ++ put O i t) (some (y ++ t))) ∧
      ∀ j, (∀ t, J (w ++ put O j t) (some (y ++ t))) → j = i := by
  obtain ⟨i,e,_,_,a⟩ := minimum h
  refine ⟨i,e,a,fun j g => ?_⟩
  have t := a (put O j [])
  have d := g (put O i [])
  rw [← put_add,Nat.add_comm i j] at t
  rw [← put_add] at d
  have b := congrArg List.length (unique t d)
  simp only [List.length_append,length_put,List.length_nil] at b
  omega

theorem limit (w : Word) (k : Nat) :
    (∃ z, probe w k = some z) ↔
      ∃ y, J w (some y) ∧ y.length ≤ w.length+2+k := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨y,i,g,e,a,_⟩ := (calibrated _ _ _).mp h
    exact ⟨_,g,by omega⟩
  · rintro ⟨y,h,g⟩
    obtain ⟨i,e,_⟩ := one h _ rfl
    exact ⟨_,padded h e (j := k) (by omega)⟩

/-- 1011011110111101111000001100011111111000110000110111111000110111101 -/
def exampleIn : Word := [I,O,I,I,O,I,I,I,I,O,I,I,I,I,O,I,I,I,I,O,O,O,O,O,I,I,O,O,O,I,I,I,I,I,I,I,I,O,O,O,I,I,O,O,O,O,I,I,O,I,I,I,I,I,I,O,O,O,I,I,O,I,I,I,I,O,I]

/-- 111000010100010001000101011000001011100100010001010000101100001000100000001011 -/
def exampleOut : Word := [I,I,I,O,O,O,O,I,O,I,O,O,O,I,O,O,O,I,O,O,O,I,O,I,O,I,I,O,O,O,O,O,I,O,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,O,O,O,O,I,O,I,I,O,O,O,O,I,O,O,O,I,O,O,O,O,O,O,O,I,O,I,I]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem example_check :
    probe exampleIn 8 = none ∧ probe exampleIn 9 = some exampleOut := by
  decide +kernel

theorem nine : J exampleIn (some exampleOut) ∧
    exampleIn.length = 67 ∧ exampleOut.length = 78 := by
  obtain ⟨y,i,g,e,a,d⟩ := (calibrated _ _ _).mp example_check.2
  have n : i = 9 := by
    have q : ¬ i ≤ 8 := by
      intro b
      have t := padded g e b
      rw [example_check.1] at t
      contradiction
    omega
  rw [n,Nat.sub_self,put,List.append_nil] at d
  exact ⟨d.symm ▸ g,rfl,rfl⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Space
