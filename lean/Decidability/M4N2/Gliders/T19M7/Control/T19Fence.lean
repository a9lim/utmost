import Decidability.M4N2.Gliders.T19M7.Control.T19FIFO

/-!
# Changing the first unused blank into one

A finite prefix analysis either completes with no use of further cells,
or certifies a stop on at least one of the two endings ε and 1.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Fence

open Utmost Live Control

variable {w v x y z : Word} {n k i : Nat}

def Split (f : Word → Option Word → Prop) (n : Nat) (w : Word) : Prop :=
  f w none ∨ f (w ++ [I]) none ∨
    ∃ y, y.length = w.length + 2*n ∧ ∀ t, f (w ++ t) (some (y ++ t))

theorem many (a : ∀ v : Word, v.length < k → Split J 1 v)
    (e : w.length + 2*n ≤ k+1) : Split (Many n) n w := by
  induction n generalizing w with
  | zero => exact .inr (.inr ⟨_,rfl,fun _ => .nil _⟩)
  | succ n ih =>
    rcases a w (by omega) with s | s | ⟨u,h,t⟩
    · exact .inl (.halt _ s)
    · exact .inr (.inl (.halt _ s))
    rcases ih (w := u) (by omega) with s | s | ⟨r,j,b⟩
    · have g := t []
      rw [List.append_nil,List.append_nil] at g
      exact .inl (.cons g s)
    · exact .inr (.inl (.cons (t _) s))
    · exact .inr (.inr ⟨_,by omega,fun x => .cons (t x) (b x)⟩)

theorem split (w : Word) : Split J 1 w := by
  generalize e : w.length = k
  induction k using Nat.strongRecOn generalizing w with
  | _ k ih =>
    have a : ∀ v : Word, v.length < k → Split J 1 v := fun v h => ih _ h v rfl
    rcases leading w with ⟨i,rfl⟩ | ⟨i,u,rfl⟩
    · rcases natCases i with ⟨r,rfl⟩ | ⟨r,rfl⟩
      · apply Or.inr; apply Or.inl
        rw [put_append,List.nil_append]
        exact .last r 0
      · rw [put,← put_end]
        exact .inl (.last r 0)
    rcases natCases i with ⟨r,rfl⟩ | ⟨r,rfl⟩
    · refine .inr (.inr ⟨even r u,?_,fun t => ?_⟩)
      · simp only [even,gap,length_put,List.length_cons]
        omega
      · rw [put_append,List.cons_append,even,gap,put_append,List.cons_append]
        exact .zero _ _
    rw [put,← put_end] at e ⊢
    rcases Scan.split u with ⟨j,rfl⟩ | ⟨s,v,rfl⟩
    · exact .inl (.last r (j+1))
    change Split J 1 (arg r s v)
    simp only [length_put,List.length_cons] at e
    rcases a v (by omega) with g | g | ⟨y,h,t⟩
    · exact .inl (.inner _ _ g)
    · apply Or.inr; apply Or.inl
      rw [arg,chunk,put_append,List.cons_append,put_append,List.cons_append]
      exact .inner _ _ g
    have d : (put I s y).length + 2*(r+1) ≤ k+1 := by rw [length_put]; omega
    rcases many a d with g | g | ⟨z,f,b⟩
    · have p := t []
      rw [List.append_nil,List.append_nil] at p
      exact .inl (.call _ _ p g)
    · apply Or.inr; apply Or.inl
      rw [arg,chunk,put_append,List.cons_append,put_append,List.cons_append]
      rw [put_append] at g
      exact .call _ _ (t _) g
    · refine .inr (.inr ⟨I :: z,?_,fun x => ?_⟩)
      · simp only [arg,chunk,length_put,List.length_cons] at f ⊢
        omega
      · rw [arg,chunk,put_append,List.cons_append,put_append,List.cons_append]
        have g := b x
        rw [put_append] at g
        exact .call _ _ (t x) g

theorem exclusive (h : J w none) (p : Success w) : False := by
  obtain ⟨y,g⟩ := p
  have t : H _ _ := sound g
  cases t with
  | a u | d u => have := LongGap.unique (sound h) u; contradiction

theorem check0 (w : Word) :
    Success w ∧ Success (w ++ [I]) ↔ ∃ z, Space.probe w 0 = some z := by
  constructor
  · rintro ⟨h,g⟩
    rcases split w with s | s | ⟨y,t,b⟩
    · exact (exclusive s h).elim
    · exact (exclusive s g).elim
    · have a := b []
      rw [List.append_nil,List.append_nil] at a
      exact (Space.limit _ _).mpr ⟨_,a,by omega⟩
  · rintro ⟨v,h⟩
    rw [Space.probe,put,List.append_nil] at h
    have d := prefix_ok _ h []
    rw [List.append_nil,List.append_nil] at d
    exact ⟨⟨_,d⟩,⟨_,prefix_ok _ h [I]⟩⟩

/-- If the call returns, the extra one forces a certified stop exactly
when it occupies a blank cell which the call uses. -/
theorem before (h : J w (some y)) (d : y.length = w.length + 2 + i)
    (e : k < i) : J (w ++ put O k [I]) none := by
  obtain ⟨m,a,b,_,_⟩ := Space.minimum h
  have u : i = m := by omega
  subst m
  have q := prefix_ok _ b []
  rw [List.append_nil,List.append_nil] at q
  have append (x : Word) : w ++ put O k x = w ++ put O k [] ++ x := by
    rw [List.append_assoc,put_append,List.nil_append]
  rw [show i = k+(i-k) by omega,put_add,append] at q
  obtain ⟨_,r,_⟩ := Space.suffix q
  rcases split (w ++ put O k []) with s | s | ⟨v,t,p⟩
  · exact (exclusive s ⟨_,r⟩).elim
  · rw [append]; exact s
  · have g := p []
    rw [List.append_nil,List.append_nil] at g
    obtain ⟨_,l,c⟩ := Space.suffix g
    rw [← Space.unique h l] at c
    rw [List.length_append,length_put,List.length_nil] at t
    exfalso
    omega

theorem after (h : J w (some y)) (d : y.length = w.length + 2 + i)
    (e : i ≤ k) (t : Word) :
    J (w ++ put O k t) (some (y ++ put O (k-i) t)) := by
  obtain ⟨j,f,_,_,a⟩ := Space.minimum h
  have g := a (put O (k-i) t)
  rw [← put_add,show j+(k-i) = k by omega] at g
  exact g

theorem cutoff (h : J w (some y)) (k : Nat) :
    Success (w ++ put O k [I]) ↔ y.length ≤ w.length+2+k := by
  obtain ⟨i,d,_⟩ := Space.minimum h
  constructor
  · intro g
    by_cases e : k < i
    · exact (exclusive (before h d e) g).elim
    omega
  · intro e; exact ⟨_,after h d (by omega) _⟩

def Back (f : Word → Option Word → Prop) (w : Word) (b : Option Word) :=
  ∀ x, w = x ++ [O] → b = none → f x none

theorem trim (h : J w z') : Back J w z' := by
  refine J.rec (motive_1 := fun w b _ => Back J w b)
    (motive_2 := fun n x b _ => Back (Many n) x b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ e; contradiction
  · intro _ _ _ _ e; contradiction
  · intro r s x g _
    cases s with
    | zero =>
      have t : put I (2*r) [] ++ [I] = x ++ [O] := by
        rw [put_append,List.nil_append]; exact g
      have := (Space.matching t).2
      contradiction
    | succ s =>
      have t : put I (2*r) (I :: put O s []) ++ [O] = x ++ [O] := by
        rw [put_append,List.cons_append,put_append,List.nil_append,put_end O]
        exact g
      rw [← (Space.matching t).1]
      exact .last _ _
  · intro x g _
    have t : [I,O,O] ++ [I] = x ++ [O] := g
    have := (Space.matching t).2
    contradiction
  · intro v r s _ ih x g _
    obtain ⟨_,rfl,rfl⟩ := Space.trim_arg g
    exact .inner _ _ (ih _ rfl rfl)
  · intro v y z r s h m _ ih x g e
    obtain ⟨u,rfl,rfl⟩ := Space.trim_arg g
    cases z with
    | some => contradiction
    | none =>
      obtain ⟨_,q,t⟩ := Space.trim h u _ rfl rfl
      rcases t with rfl | rfl
      · exact .call _ _ q m
      · exact .call _ _ q (ih _ (put_append _ _ _ _).symm rfl)
  · intro _ _ _ e; contradiction
  · intro v n _ ih x g _
    exact .halt _ (ih _ g rfl)
  · intro x y z n h t _ ih u g e
    cases e
    obtain ⟨_,q,p⟩ := Space.trim h u _ g rfl
    rcases p with rfl | rfl
    · exact .cons q t
    · exact .cons q (ih _ rfl rfl)

theorem shorten (t : J (w ++ put O k []) none) : J w none := by
  induction k with
  | zero => rw [put,List.append_nil] at t; exact t
  | succ k ih =>
    exact ih (trim t _ (by rw [List.append_assoc,put_append,List.nil_append,put_end]; rfl) rfl)

theorem alternatives (w : Word) (k : Nat) :
    J w none ∨ J (w ++ put O k [I]) none ∨ ∃ z, Space.probe w k = some z := by
  rcases split (w ++ put O k []) with s | s | ⟨y,e,b⟩
  · exact .inl (shorten s)
  · rw [List.append_assoc,put_append,List.nil_append] at s
    exact .inr (.inl s)
  have p := b []
  rw [List.append_nil,List.append_nil] at p
  obtain ⟨z,h,t⟩ := Space.suffix p
  rw [List.length_append,length_put,List.length_nil] at e
  exact .inr (.inr ((Space.limit _ _).mpr ⟨_,h,by omega⟩))

theorem both (w : Word) (k : Nat) :
    Success w ∧ Success (w ++ put O k [I]) ↔ ∃ z, Space.probe w k = some z := by
  constructor
  · rintro ⟨⟨y,h⟩,g⟩
    exact (Space.limit _ _).mpr ⟨_,h,(cutoff h k).mp g⟩
  · intro a
    obtain ⟨y,h,e⟩ := (Space.limit _ _).mp a
    exact ⟨⟨_,h⟩,(cutoff h k).mpr e⟩

theorem divergent (h : ¬∃ b, J w b) (k : Nat) : J (w ++ put O k [I]) none := by
  rcases alternatives w k with s | s | d
  · exact (h ⟨_,s⟩).elim
  · exact s
  obtain ⟨v,q,_⟩ := (Space.limit _ _).mp d
  exact (h ⟨_,q⟩).elim

theorem stable {α : Type} (P : α → Prop) (code : α → Word) (margin : α → Nat)
    (test : ∀ a, Success (code a) ↔ P a)
    (ext : ∀ a, P a → Success (code a ++ put O (margin a) [I])) (a : α) :
    (Space.probe (code a) (margin a)).isSome = true ↔ P a := by
  rw [Option.isSome_iff_exists,← both,test]
  exact ⟨And.left,fun h => ⟨h,ext _ h⟩⟩

theorem no_extra (s : FIFO.State) (cs : List FIFO.Command) (x : Word) :
    ∃ z, Space.probe (FIFO.packed s cs x) 0 = some z ∧
      z[4]? = some (if FIFO.acceptState (FIFO.runProgram s cs) then O else I) := by
  have a (os : List FIFO.Op) (u : Word) : FIFO.spaced os u ++ [I] = FIFO.spaced os (u ++ [I]) := by
    induction os with
    | nil => rfl
    | cons o r ih => simp only [FIFO.spaced,List.append_assoc,ih]
  have b (os : List FIFO.Op) (u : Word) : FIFO.content os u ++ [I] = FIFO.content os (u ++ [I]) := by
    cases os <;> simp only [FIFO.content,List.append_assoc,a]
  have g : FIFO.packed s cs x ++ [I] = FIFO.packed s cs (x ++ [I]) := by
    cases s <;> simp only [FIFO.packed,FIFO.seedWord,List.append_assoc,List.cons_append,b]
  obtain ⟨y,h,r⟩ := FIFO.fifth s cs x
  have a : Success (FIFO.packed s cs x ++ [I]) := by
    rw [g]
    obtain ⟨_,e⟩ := FIFO.single s cs (x ++ [I])
    exact ⟨_,e⟩
  obtain ⟨z,e⟩ := (check0 _).mp ⟨⟨_,h⟩,a⟩
  have q := prefix_ok _ e []
  rw [put,List.append_nil,List.append_nil,List.append_nil] at q
  exact ⟨z,e,Space.unique h q ▸ r⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Fence
