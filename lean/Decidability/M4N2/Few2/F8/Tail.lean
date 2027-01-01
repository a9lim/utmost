import Decidability.M4N2.Few2.F8.Wall

/-!
# Discarding the unused end of the left word

Appending 0 or 01 never changes the tag of a scan. Appending a
single 1 can affect it only after a halt, and a new return then
ends in 010. The three cells 010 can in turn be discarded.
-/

namespace Decidability.M4N2.Few2.F8

open Tag

variable {w x y : Word} {r : Tag}

theorem G.unique (p : G w r) : ∀ {s}, G w s → r = s := by
  induction p with
  | nil | zero | short | zeros | hit => intro _ h; cases h; rfl
  | skip _ ih | onB _ ih | onD _ ih =>
    intro _ h
    cases h with
    | skip g | onB g | onD g => cases ih g <;> rfl
  | end1 _ ih | pass _ ih =>
    intro _ h
    cases h with
    | end1 g | pass g | cut g _ | backB g _ | backD g _ => cases ih g <;> rfl
  | cut _ _ ih jh | backB _ _ ih jh | backD _ _ ih jh =>
    intro _ h
    cases h with
    | end1 g | pass g => cases ih g
    | cut g f | backB g f | backD g f => cases ih g; cases jh f <;> rfl

def Tag.extend (z : Word) : Tag → Tag
  | halt => halt
  | b x => b (x ++ z)
  | d x => d (x ++ z)

def Alive : Tag → Prop
  | halt => False
  | _ => True

def Safe (z : Word) := z = [O] ∨ z = [O,I]

theorem G.extend (p : G w r) (z) (e : Alive r ∨ Safe z) :
    G (w ++ z) (r.extend z) := by
  induction p with
  | nil =>
    rcases e with h | rfl | rfl
    · exact False.elim h
    · exact .zero
    · exact .short
  | zero =>
    rcases e with h | rfl | rfl
    · exact False.elim h
    · exact .zeros
    · exact .zeros
  | zeros => exact .zeros
  | short =>
    rcases e with h | rfl | rfl
    · exact False.elim h
    · exact .skip .nil
    · exact .skip (.end1 .nil)
  | hit => exact .hit
  | skip _ ih => exact .skip (ih e)
  | onB _ ih => exact .onB (ih (.inl trivial))
  | onD _ ih => exact .onD (ih (.inl trivial))
  | end1 _ ih => exact .end1 (ih e)
  | pass _ ih => exact .pass (ih e)
  | cut _ _ ih jh => exact .cut (ih (.inl trivial)) (jh e)
  | backB _ _ ih jh => exact .backB (ih (.inl trivial)) (jh (.inl trivial))
  | backD _ _ ih jh => exact .backD (ih (.inl trivial)) (jh (.inl trivial))

def Ends (x : Word) := ∃ y, x = y ++ X []

def Suffix (r : Tag) : Prop :=
  match r with
  | halt => True
  | b x | d x => Ends x

theorem Ends.keep (h : Ends w) (g : G w r) : Suffix r := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨t,p⟩ := left_out v
  have q := (p.extend [O,I] (.inr (.inr rfl))).extend [O] (.inr (.inl rfl))
  rw [List.append_assoc] at q
  cases g.unique q
  cases t with
  | halt => trivial
  | b | d => exact ⟨_,List.append_assoc _ _ _⟩

theorem Ends.cons (h : Ends x) (i) : Ends (i :: x) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨i :: v,rfl⟩

/-- Either a return ends in 010 or it takes place unchanged
with the last input cell left out. -/
def Cut (w : Word) : Tag → Prop
  | halt => True
  | b x => Ends x ∨ ∃ u v i, w = u ++ [i] ∧ x = v ++ [i] ∧ G u (b v)
  | d x => Ends x ∨ ∃ u v i, w = u ++ [i] ∧ x = v ++ [i] ∧ G u (d v)

theorem G.tail (p : G w r) : Cut w r := by
  induction p with
  | nil | zero | zeros | short | skip | end1 | cut => trivial
  | @hit v =>
    have e := List.reverse_reverse v
    cases t : v.reverse <;> rw [t] at e
    case nil =>
      simp only [List.reverse_nil] at e
      subst v
      exact .inl ⟨[],rfl⟩
    case cons i u =>
      simp only [List.reverse_cons] at e
      subst v
      exact .inr ⟨Z u.reverse,X u.reverse,i,rfl,rfl,.hit⟩
  | onB _ ih =>
    rcases ih with h | ⟨u,v,i,rfl,rfl,g⟩
    · exact .inl (((h.cons O).cons I).cons O)
    · exact .inr ⟨X u,X v,i,rfl,rfl,.onB g⟩
  | onD _ ih =>
    rcases ih with h | ⟨u,v,i,rfl,rfl,g⟩
    · exact .inl (((h.cons I).cons O).cons I)
    · exact .inr ⟨X u,Y v,i,rfl,rfl,.onD g⟩
  | pass _ ih =>
    rcases ih with h | ⟨u,v,i,rfl,rfl,g⟩
    · exact .inl (h.cons I)
    · exact .inr ⟨I :: u,I :: v,i,rfl,rfl,.pass g⟩
  | backB _ q ih jh | backD _ q ih jh =>
    rcases ih with h | ⟨u,v,i,rfl,rfl,g⟩
    · exact .inl (Ends.cons (h.keep q) _)
    rcases jh with h | ⟨x,y,j,e,rfl,f⟩
    · exact .inl (h.cons _)
    have h := congrArg List.reverse e
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil] at h
    cases List.cons.inj h with
    | intro e1 e2 =>
      cases e1
      cases List.reverse_inj.mp e2
      first
      | exact .inr ⟨I :: u,O :: y,_,rfl,rfl,.backB g f⟩
      | exact .inr ⟨I :: u,I :: y,_,rfl,rfl,.backD g f⟩


theorem G.fresh (p : G w halt) (g : G (w ++ [I]) (d x)) : Ends x := by
  rcases g.tail with h | ⟨u,v,i,e,_,f⟩
  · exact h
  have a := congrArg List.reverse e
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil] at a
  cases List.reverse_inj.mp (List.cons.inj a).2
  cases p.unique f

theorem Jump.unique (p : Jump x w) (g : Jump y w) : x = y := by
  obtain ⟨_,u,rfl⟩ := p
  obtain ⟨_,v,rfl⟩ := g
  cases u.unique v
  rfl

theorem acc_of (p : Jump x w) (h : Acc Jump x) : Acc Jump w :=
  .intro _ fun _ g => (p.unique g) ▸ h

theorem pad {z} (h : Acc Jump w) (hz : Safe z) : Acc Jump (w ++ z) := by
  induction h with
  | intro w _ prev =>
    obtain ⟨t,g⟩ := left_out w
    have e := g.extend z (.inr hz)
    constructor
    rintro _ ⟨x,p,rfl⟩
    cases t with
    | halt | b => cases e.unique p
    | d =>
      cases e.unique p
      exact prev _ ⟨_,g,rfl⟩

/-- Only consider a halt changed into a d return by reading
one additional cell. Omit the inert 010 at the far end. -/
def Fresh : Prop :=
  ∀ (w x : Word), G w halt → G (w ++ [I]) (d (x ++ X [])) → Acc Jump (I :: x)

theorem Fresh.one (h : Fresh) (a : Acc Jump w) : Acc Jump (w ++ [I]) := by
  induction a with
  | intro w _ prev =>
    obtain ⟨t,g⟩ := left_out w
    constructor
    rintro _ ⟨x,p,rfl⟩
    cases t with
    | b => cases (g.extend [I] (.inl trivial)).unique p
    | d =>
      cases (g.extend [I] (.inl trivial)).unique p
      exact prev _ ⟨_,g,rfl⟩
    | halt =>
      obtain ⟨u,rfl⟩ := g.fresh p
      have q := pad (pad (h w u g p) (.inr rfl)) (.inl rfl)
      rw [List.append_assoc] at q
      exact q

theorem termination_iff : Termination ↔ Fresh := by
  refine ⟨fun h _ _ _ _ => h _,?_⟩
  intro h w
  rw [← List.reverse_reverse w]
  induction w.reverse with
  | nil =>
    constructor
    rintro _ ⟨_,p,_⟩
    cases p
  | cons i w ih =>
    rw [List.reverse_cons]
    rcases bit i with rfl | rfl
    · exact pad ih (.inl rfl)
    · exact h.one ih

theorem code_decided_of_fresh (h : Fresh) :
    Utmost.MachineDecidedBy (Utmost.TM.ofCode 4 2 257707655)
      (wallDecider (termination_iff.mpr h)) :=
  code_decided_of_termination (termination_iff.mpr h)

end Decidability.M4N2.Few2.F8
