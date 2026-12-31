import Decidability.M4N2.Narrow.N43.Digits

/-!
# Where a digit jump writes

Every A jump changes an input prefix ending in 1 to an output
prefix ending in 00 and keeps the remaining suffix verbatim.
It also adds exactly one unit of weight with costs 0 ↦ 1 and 1 ↦ 2.
-/

namespace Decidability.M4N2.Narrow.N43

open Op

def Change (x y : Word) : Prop :=
  ∃ (p q u : Word), x = p ++ I :: u ∧ y = q ++ P u ∧ I ∈ q

def Insert (x y : Word) : Prop :=
  ∃ (p u : Word), x = p ++ I :: u ∧ y = p ++ I :: O :: u ∧ I ∉ p

def EndAt (x y : Word) : Prop :=
  ∃ (p q u : Word), x = p ++ I :: u ∧ y = q ++ O :: u ∧ I ∉ p

theorem Change.pre {x y} (h : Change x y) (i) : Change (i :: x) y := by
  obtain ⟨p,q,u,rfl,rfl,g⟩ := h
  exact ⟨i :: p,q,u,rfl,rfl,g⟩

theorem Change.post {x y} (h : Change x y) (i) : Change x (i :: y) := by
  obtain ⟨p,q,u,rfl,rfl,g⟩ := h
  exact ⟨p,i :: q,u,rfl,rfl,.tail _ g⟩

theorem earlier (x z p u : Word) (g : I ∈ z) :
    Change (x ++ I :: u) (z ++ O :: (p ++ P u)) := by
  refine ⟨x,z ++ O :: p,u,rfl,?_,List.mem_append_left _ g⟩
  rw [List.append_assoc]
  rfl

theorem later (x z p v : Word) (g : I ∈ z) :
    Change (x ++ I :: (p ++ I :: v)) (z ++ P v) := by
  refine ⟨x ++ I :: p,z,v,?_,rfl,g⟩
  rw [List.append_assoc]
  rfl

theorem combine (p q u v x z : Word) (g : I ∈ z) (e : p ++ P u = q ++ I :: v) :
    Change (x ++ I :: u) (z ++ P v) := by
  induction p generalizing q with
  | nil =>
    match q with
    | [] | [_] => simp [P,O,I] at e
    | _ :: _ :: q =>
      have h : u = q ++ I :: v := (List.cons.inj (List.cons.inj e).2).2
      rw [h]
      exact later _ _ _ _ g
  | cons i p ih =>
    match q with
    | [] =>
      have h : p ++ P u = v := (List.cons.inj e).2
      subst v
      exact earlier x z (O :: p) u g
    | _ :: q => exact ih q (List.cons.inj e).2

theorem combineEnd (p q u v x z : Word) (g : I ∈ z) (a : I ∈ p) (b : I ∉ q)
    (e : p ++ P u = q ++ I :: v) : Change (x ++ I :: u) (z ++ O :: v) := by
  induction p generalizing q with
  | nil => contradiction
  | cons i p ih =>
    match q with
    | [] =>
      have h : p ++ P u = v := (List.cons.inj e).2
      subst v
      exact earlier _ _ _ _ g
    | j :: q =>
      obtain ⟨he,h⟩ := List.cons.inj e
      subst j
      refine ih q ?_ (fun mem => b (.tail _ mem)) h
      cases a with
      | head => exact False.elim (b (.head _))
      | tail _ mem => exact mem

theorem firstCut (p q u v : Word) (a : I ∉ p) (e : p ++ I :: O :: u = q ++ I :: v) :
    v = O :: u ∨ (∃ t, u = t ++ I :: v ∧ I ∈ q) := by
  induction p generalizing q with
  | nil =>
    match q with
    | [] => exact .inl (List.cons.inj e).2.symm
    | [_] => simp [O,I] at e
    | j :: _ :: q =>
      obtain ⟨h,t⟩ := List.cons.inj e
      subst j
      exact .inr ⟨q,(List.cons.inj t).2,.head _⟩
  | cons i p ih =>
    match q with
    | [] =>
      have h : i = I := (List.cons.inj e).1
      subst i
      exact False.elim (a (.head _))
    | j :: q =>
      rcases ih q (fun mem => a (.tail _ mem)) (List.cons.inj e).2 with h | ⟨t,h,m⟩
      · exact .inl h
      exact .inr ⟨t,h,.tail _ m⟩

def Effect (o : Op) (x y : Word) : Prop := match o with
  | a => Change x y
  | s => Change x y ∨ (∃ t, y = J t ∧ EndAt x t)
  | f => Insert x y
  | d => EndAt x y

theorem effect {o x y} (h : Digit o x y) : Effect o x y := by
  induction h with
  | fEnd => exact ⟨[],_,rfl,rfl,by simp⟩
  | fOne _ ih =>
    obtain ⟨p,u,rfl,rfl,g⟩ := ih
    exact ⟨O :: p,u,rfl,rfl,by simp [O,I] at g ⊢; exact g⟩
  | dEnd => exact ⟨[],[],_,rfl,rfl,by simp⟩
  | dPair _ ih =>
    obtain ⟨p,q,u,rfl,rfl,g⟩ := ih
    exact ⟨P p,I :: q,u,rfl,rfl,by simp [P,O,I] at g ⊢; exact g⟩
  | sMore _ ih => exact Or.inl (Change.post ih _)
  | sEnd _ ih =>
    obtain ⟨p,q,u,rfl,rfl,g⟩ := ih
    exact Or.inr ⟨_,rfl,O :: p,q,u,rfl,rfl,by simp [O,I] at g ⊢; exact g⟩
  | aOne _ _ ih jh =>
    obtain ⟨p,u,rfl,rfl,a⟩ := ih
    apply Change.pre
    rcases jh with ⟨q,z,v,e,rfl,g⟩ | ⟨_,rfl,q,z,v,e,rfl,b⟩
    · rcases firstCut _ _ _ _ a e with rfl | ⟨t,rfl,_⟩
      · exact ⟨p,z ++ [O],u,rfl,by rw [List.append_assoc]; rfl,List.mem_append_left _ g⟩
      exact later _ _ _ _ g
    · rcases firstCut _ _ _ _ a e with rfl | ⟨_,_,m⟩
      · exact ⟨p,J z,u,rfl,rfl,.head _⟩
      exact False.elim (b m)
  | aPair _ _ ih jh =>
    obtain ⟨x,p,u,rfl,rfl,a⟩ := ih
    apply Change.pre
    apply Change.pre
    rcases jh with ⟨q,z,v,e,rfl,g⟩ | ⟨_,rfl,q,z,v,e,rfl,b⟩
    · exact combine _ _ _ _ _ _ g e
    exact combineEnd _ _ _ _ _ (J z) (.head _) a b e

theorem change {x y} (h : Jump y x) : Change x y := effect h

def weight : Word → Nat
  | [] => 0
  | i :: x => weight x + (i.val + 1)

def credit : Op → Nat
  | a | f => 2
  | s => 3
  | d => 0

theorem balance {o x y} (h : Digit o x y) : weight y + 1 = weight x + credit o := by
  induction h <;> simp only [credit, weight, I, O, Fin.val_zero, Fin.val_one] at * <;> omega

theorem grow {x y} (h : Jump y x) : weight y = weight x + 1 :=
  Nat.succ.inj (balance h)

/-- Removing the last two zeros of the new prefix gives a strict decrease. -/
theorem shorter {x y} (h : Jump y x) :
    ∃ (p q u : Word), x = p ++ I :: u ∧ y = q ++ P u ∧
      weight q + 1 = weight (p ++ [I]) := by
  have add (l r : Word) : weight (l ++ r) = weight l + weight r := by
    induction l with
    | nil => exact (Nat.zero_add _).symm
    | cons i l ih => rw [List.cons_append, weight, ih, weight]; omega
  obtain ⟨p,q,u,rfl,rfl,_⟩ := change h
  refine ⟨p,q,u,rfl,rfl,?_⟩
  have t := grow h
  rw [add,add] at t
  rw [add]
  simp only [P, weight, I, O, Fin.val_zero, Fin.val_one] at *
  omega

end Decidability.M4N2.Narrow.N43
