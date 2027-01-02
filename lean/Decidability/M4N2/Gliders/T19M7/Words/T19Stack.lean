import Decidability.M4N2.Gliders.T19M7.Words.T19Power

/-!
# Visits to a blank in the two-rule T19 evaluator

State s,w represents a call J(w) with pending outer calls on the stack s.
Each frame k prepends k ones to the result and calls J again. The frame
nearest the right end of the expression comes first in s.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power

open Utmost

inductive End : List Nat → Word → Prop where
  | halt {s w} : J w none → End s w
  | finish {w y} : J w (some y) → End [] w
  | resume {k s w y} : J w (some y) → End s (put I k y) → End (k :: s) w

def Continue : List Nat → Option Word → Prop
  | _, none => True
  | [], some _ => True
  | k :: s, some y => End s (put I k y)

def bump : List Nat → List Nat
  | [] => []
  | k :: s => (k+1) :: s

variable {s : List Nat} {v w x y : Word} {k r n : Nat} {z : Option Word}

theorem End.result (e : End s w) : ∃ z, J w z ∧ Continue s z := by
  cases e with
  | halt h => exact ⟨_, h, trivial⟩
  | finish h => exact ⟨_, h, trivial⟩
  | resume h r => exact ⟨_, h, r⟩

theorem End.start (h : J w z) (c : Continue s z) : End s w := by
  cases z with
  | none => exact .halt h
  | some _ =>
    cases s with
    | nil => exact .finish h
    | cons _ _ => exact .resume h c

theorem Continue.one (c : Continue (bump s) z) :
    Continue s (z.map (List.cons I)) := by
  cases z with
  | none => trivial
  | some y =>
    cases s with
    | nil => trivial
    | cons k s =>
      change End s (put I k (I :: y))
      rw [put_end]
      exact c

theorem End.repeated (e : End (List.replicate r 0 ++ s) w) :
    ∃ z, Many (r+1) w z ∧ Continue s z := by
  induction r generalizing w with
  | zero =>
    obtain ⟨z,h,t⟩ := e.result
    cases z with
    | none => exact ⟨_, .halt 0 h, t⟩
    | some _ => exact ⟨_, .cons h (.nil _), t⟩
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append] at e
    obtain ⟨z,h,t⟩ := e.result
    cases z with
    | none => exact ⟨_, .halt _ h, trivial⟩
    | some y =>
      obtain ⟨z,p,q⟩ := ih (w := y) t
      exact ⟨z, .cons h p, q⟩

theorem End.push (e : End (k :: (List.replicate r 0 ++ bump s)) w) :
    End s (arg r k w) := by
  obtain ⟨z,h,t⟩ := e.result
  cases z with
  | none => exact .halt (.inner r k h)
  | some y =>
    obtain ⟨z,q,c⟩ := End.repeated
      (show End (List.replicate r 0 ++ bump s) (put I k y) from t)
    exact .start (.call r k h q) c.one

/-- Each J contributes 2 raised to the total width to its right.
A J has width two. Other symbols have width one. -/
def marks : List Nat → Nat
  | [] => 1
  | k :: s => 1 + 2^(k+2) * marks s

def measure (s : List Nat) (w : Word) : Nat := marks s * 2^w.length

theorem lower (r) : marks (List.replicate r 0 ++ bump s) < 2^(2*r+1) * marks s := by
  induction r with
  | zero =>
    cases s with
    | nil => decide
    | cons k s =>
      simp only [List.replicate_zero, List.nil_append, bump, marks, Nat.mul_zero,
        Nat.zero_add, Nat.pow_one, show k+1+2 = k+2+1 by omega, Nat.pow_succ _ (k+2)]
      rw [Nat.mul_comm (2^(k+2)) 2, Nat.mul_assoc 2]
      omega
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, marks,
      show 2*(r+1)+1 = 2+(2*r+1) by omega, Nat.pow_add 2 2 (2*r+1),Nat.mul_assoc (2^2)]
    omega

theorem smallerOdd (s w r k) :
    measure (k :: (List.replicate r 0 ++ bump s)) w < measure s (arg r k w) := by
  have h := lower (s := s) r
  have h' := Nat.mul_le_mul_left (2^(k+2)) (show _+1 ≤ _ from h)
  have f : 1 + 2^(k+2) * marks (List.replicate r 0 ++ bump s) <
      2^(k+2) * (2^(2*r+1) * marks s) := by
    rw [Nat.mul_add,Nat.mul_one] at h'
    have g : 1 < 2^(k+2) := Nat.one_lt_pow (by omega) (by decide)
    omega
  unfold measure
  rw [marks, arg, length_put, length_chunk,
      show 2*r+(w.length+(k+1)+2) = ((k+2)+(2*r+1))+w.length by omega,
      Nat.pow_add 2 ((k+2)+(2*r+1)) w.length, Nat.pow_add 2 (k+2) (2*r+1), ← Nat.mul_assoc, Nat.mul_comm (marks s),
      Nat.mul_assoc (2^(k+2))]
  exact Nat.mul_lt_mul_of_pos_right f (Nat.pow_pos (by decide))

theorem smallerEven (s w r k) :
    measure s (put I k (even r w)) < measure (k :: s) (put I (2*r) (O :: w)) := by
  simp only [measure, marks, even, gap, length_put, List.length_cons]
  rw [show k+(2*r+2+(w.length+1)) = k+2+(2*r+(w.length+1)) by omega,
      Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm (marks s)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))

def Blanks : Prop := ∀ (s : List Nat) (r : Nat), End s (put I (2*r) [])

theorem natCases (k : Nat) : (∃ i, k = 2*i) ∨ ∃ i, k = 2*i+1 := by
  rcases Nat.lt_or_ge (k%2) 1 with h | h
  · exact .inl ⟨k/2, by omega⟩
  · exact .inr ⟨k/2, by omega⟩

theorem allStacks (h : Blanks) (s : List Nat) (w : Word) : End s w := by
  generalize e : measure s w = n
  induction n using Nat.strongRecOn generalizing s w with
  | _ n ih =>
    subst n
    rcases leading w with ⟨i,rfl⟩ | ⟨i,w,rfl⟩
    · rcases natCases i with ⟨r,rfl⟩ | ⟨r,rfl⟩
      · exact h s r
      · rw [put, ← put_end] at ih ⊢
        exact .halt (.last r 0)
    · rcases natCases i with ⟨r,rfl⟩ | ⟨r,rfl⟩
      · cases s with
        | nil => exact .finish (.zero _ _)
        | cons k s => exact .resume (.zero _ _) (ih _ (smallerEven s w r k) _ _ rfl)
      · rw [put, ← put_end] at ih ⊢
        rcases split w with ⟨j,rfl⟩ | ⟨j,t,rfl⟩
        · exact .halt (.last r (j+1))
        · exact .push (ih _ (smallerOdd s t r j) _ _ rfl)

theorem stacksOfTotal (h : TotalJ) (s : List Nat) (w : Word) : End s w := by
  induction s generalizing w with
  | nil =>
    obtain ⟨z,e⟩ := h w
    cases z with
    | none => exact .halt e
    | some _ => exact .finish e
  | cons k s ih =>
    obtain ⟨z,e⟩ := h w
    cases z with
    | none => exact .halt e
    | some _ => exact .resume e (ih _)

theorem blanks_iff : Blanks ↔ TotalJ := by
  refine ⟨fun h w => ?_, fun h s r => stacksOfTotal h s _⟩
  obtain ⟨_,q,_⟩ := (allStacks h [] w).result
  exact ⟨_,q⟩

theorem J.raisePairs (a : J w none) (n : Nat) : J (put I (2*n) w) none := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Nat.mul_succ]
    exact ih.raise

theorem raised (q : J (chunk 2 w) none) (a : Nat) : J (put I (2*a+1) (even 0 w)) none := by
  rw [put, ← put_end]
  exact q.raisePairs a

theorem singleStop (r b : Nat) : J (put I (2*r+1) (even b [])) none := by
  rw [put, ← put_end]
  exact J.call r (2*b+1) (J.eof 0) (.halt r (raised J.wall b))

theorem stopGap (i : Nat) : J (chunk 2 (gap i [])) none := by
  induction i with
  | zero => exact .inner 0 1 (.last 0 0)
  | succ i ih => exact J.call 0 1 (J.zero 0 (gap i [])) (.halt 0 ih)

theorem doubleStop (r a b : Nat) :
    J (put I (2*r+1) (even a (odd b []))) none := by
  rw [put, ← put_end]
  exact J.call r (2*a+1) (J.zero 0 (gap (2*b) []))
    (.halt r (raised (stopGap (2*b)) a))

theorem short1 (s : List Nat) (r b : Nat) :
    End ((2*r+1) :: s) (put I (2*b) []) :=
  .resume (.eof b) (.halt (singleStop r b))

theorem short2 (s : List Nat) (r a b : Nat) :
    End (2*a :: (2*r+1) :: s) (put I (2*b) []) :=
  .resume (.eof b) (.resume (.zero a (odd b [])) (.halt (doubleStop r a b)))

/-- The suffix after the last three J symbols has even one runs. -/
def Three : Prop := ∀ (s : List Nat) (a b c : Nat),
  End (2*b :: 2*a :: s) (put I (2*c) [])

theorem three_blanks (h : Three) : Blanks := by
  intro s c
  match s with
  | [] => exact .finish (.eof c)
  | k :: s =>
    rcases natCases k with ⟨b,rfl⟩ | ⟨r,rfl⟩
    · match s with
      | [] => exact .resume (.eof c) (.finish (.zero b (odd c [])))
      | k :: s =>
        rcases natCases k with ⟨a,rfl⟩ | ⟨r,rfl⟩
        · exact h s a b c
        · exact short2 s r b c
    · exact short1 s r c

theorem three_iff : Three ↔ Total .t19 :=
  ⟨fun h => total_iff.mp (blanks_iff.mp (three_blanks h)),
   fun t _ _ _ _ => stacksOfTotal (total_iff.mpr t) _ _⟩

theorem decided_of_three (h : Three) :
    MachineDecidedBy (TM.ofCode 4 2 3854597411) (decider (three_iff.mp h)) :=
  code_decided _

/-- Append k ones to the pending prefix, omitting unused leading ones. -/
def addOnes (k : Nat) : List Nat → List Nat
  | [] => []
  | j :: s => (j+k) :: s

theorem addBump (k : Nat) (s : List Nat) :
    addOnes k (bump s) = addOnes (k+1) s := by
  cases s with
  | nil => rfl
  | cons j s =>
    change (j+1+k) :: s = (j+(k+1)) :: s
    rw [show j+1+k = j+(k+1) by omega]

/-- Each zero on the right becomes a pending one between two calls. -/
theorem moveGap (i : Nat) (t : Word) (s : List Nat)
    (h : End (1 :: addOnes i s) (I :: t)) : End (1 :: s) (gap i t) := by
  induction i generalizing s with
  | zero => cases s <;> exact h
  | succ i ih =>
    rw [← addBump] at h
    exact .resume (J.zero 0 _) (.push (r := 0) (k := 1) (ih _ h))

/-- The expression U 1 J^r 1 J^a 1^(2b) J 11 J 1^(2c) J. -/
def afterTriple (s : List Nat) (r a b c : Nat) :=
  2*c :: 2 :: addOnes (2*b) (List.replicate a 0 ++ bump (List.replicate r 0 ++ bump s))

theorem transfer (s : List Nat) (r a b c : Nat) (t : Word)
    (h : End (afterTriple s r a b c) t) :
    End s (put I (2*r+1) (even a (odd b (odd c t)))) := by
  let S := List.replicate r 0 ++ bump s
  let K := List.replicate a 0 ++ bump S
  have b1 : End (1 :: addOnes (2*b) K) (I :: odd c t) :=
    .push (r := 0) (k := 2*c) h
  have b2 := moveGap (2*b) (odd c t) K b1
  have b3 : End S (put I (2*a+1) (even 0 (gap (2*b) (odd c t)))) := by
    rw [put, ← put_end]
    exact .push (r := a) (k := 1) b2
  have b4 : End ((2*a+1) :: S) (odd b (odd c t)) := .resume (.zero 0 _) b3
  rw [put, ← put_end]
  exact .push (r := r) (k := 2*a+1) b4

/-- At the right blank the transform takes one growth step. -/
theorem triple (s : List Nat) (r a b c : Nat)
    (h : End (afterTriple s r a b c) []) :
    End (2*b :: 2*a :: (2*r+1) :: s) (put I (2*c) []) :=
  .resume (.eof c) (.resume (.zero b _) (.resume (.zero a _) (transfer s r a b c [] h)))

/-- The same transform works internally, consuming a zero. -/
theorem tripleInner (s : List Nat) (r a b c : Nat) (t : Word)
    (h : End (afterTriple s r a b c) t) :
    End (2*b :: 2*a :: (2*r+1) :: s) (put I (2*c) (O :: t)) :=
  .resume (.zero c _) (.resume (.zero b _) (.resume (.zero a _) (transfer s r a b c t h)))

/-- Suffixes made entirely of odd zero gaps, each followed by a one. -/
inductive Odds : Word → Prop where
  | nil : Odds []
  | cons (i : Nat) {t : Word} : Odds t → Odds (odd i t)

def Targets : Prop := ∀ s r a b c t, Odds t → End (afterTriple s r a b c) t

theorem resume3 (h : Targets) (s : List Nat) (a b c : Nat) (t : Word) (ht : Odds t) :
    Continue s (some (even a (odd b (odd c t)))) := by
  induction s generalizing a b c t with
  | nil => trivial
  | cons k s ih =>
    change End s (put I k (even a (odd b (odd c t))))
    rcases natCases k with ⟨i,rfl⟩ | ⟨r,rfl⟩
    · exact .start (.zero i (odd a (odd b (odd c t)))) (ih i a b (odd c t) (.cons c ht))
    · exact transfer s r a b c t (h s r a b c t ht)

theorem targets_three (h : Targets) : Three := by
  intro s a b c
  exact .resume (.eof c) (.resume (.zero b _)
    (.start (.zero a _) (resume3 h s a b c [] .nil)))

theorem targets_iff : Targets ↔ Total .t19 :=
  ⟨fun h => three_iff.mp (targets_three h),
   fun t _ _ _ _ _ _ _ => stacksOfTotal (total_iff.mpr t) _ _⟩

end Decidability.M4N2.Gliders.Scan.T19.Power
