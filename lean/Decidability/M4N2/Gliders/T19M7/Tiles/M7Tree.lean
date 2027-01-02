import Decidability.M4N2.Gliders.T19M7.Tiles.M7Recursive

/-!
# Detecting cycles in the M7 evaluator

For each finite argument it suffices to show that all its reachable
subcalls fit in some finite set. The set need not be known effectively.
The algorithm only checks for repetition on the active call stack.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Tiles.Tree

open Utmost Val

variable {a b v : Val} {w x y z u : Word} {s F : List Word}

inductive Below : Word → Word → Prop where
  | one {x y : Word} : Child x y → Below x y
  | more {x y z : Word} : Child x y → Below y z → Below x z

theorem Below.trans (p : Below x y) (q : Below y z) : Below x z := by
  induction p with
  | one p => exact .more p q
  | more h _ ih => exact .more h (ih q)

theorem Below.last (p : Below x y) : ∃ t, Child t y ∧ (x = t ∨ Below x t) := by
  induction p with
  | one g => exact ⟨_,g,.inl rfl⟩
  | more a _ ih =>
    obtain ⟨t,h,rfl | p⟩ := ih
    · exact ⟨_,h,.inr (.one a)⟩
    · exact ⟨_,h,.inr (.more a p)⟩

theorem descent (p : Below x x) : ¬ Acc Child x := by
  intro h
  induction h with
  | intro z u ih =>
    obtain ⟨t,a,rfl | b⟩ := p.last
    · exact repeats a (u _ a)
    · exact ih _ a (.more a b)

abbrev Node := List Word × Word

def Fresh (u v : Node) : Prop :=
  v.2 ∉ v.1 ∧ u.1 = v.2 :: v.1 ∧ Child u.2 v.2

def Valid (s : List Word) (x : Word) : Prop := ∀ y, y ∈ s → Below x y

theorem push (h : Valid s x) (t : Child y x) : Valid (x :: s) y := by
  intro u e
  rcases List.mem_cons.mp e with rfl | q
  · exact .one t
  · exact .more t (h _ q)

def Cover (F : List Word) : Prop := ∀ x ∈ F, ∀ y, Child y x → y ∈ F

def Bounded := ∀ x, ∃ F, x ∈ F ∧ Cover F

theorem covered (p : Cover F) (e : x ∈ F) (s : List Word) : Acc Fresh (s,x) := by
  induction n : (F.filter (fun u => decide (u ∉ s))).length using Nat.strongRecOn
      generalizing s x with
  | _ k ih =>
    constructor
    rintro ⟨t,y⟩ ⟨h,rfl,f⟩
    change x ∉ s at h
    apply ih _ _ (p x e y f) (x :: s) rfl
    rw [← n]
    have m : x ∈ F.filter (fun u => decide (u ∉ s)) := List.mem_filter.mpr ⟨e,by simp [h]⟩
    have d : F.filter (fun u => decide (u ∉ x :: s)) =
        (F.filter (fun u => decide (u ∉ s))).filter (fun u => decide (u ≠ x)) := by
      rw [List.filter_filter]
      simp [not_or]
    rw [d]
    generalize F.filter (fun u => decide (u ∉ s)) = l at m ⊢
    induction l with
    | nil => contradiction
    | cons i l hil =>
      by_cases g : i = x
      · subst i
        simp only [List.filter_cons,ne_eq,not_true_eq_false,decide_false,
          Bool.false_eq_true,if_false,List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · have d := hil ((List.mem_cons.mp m).resolve_left (Ne.symm g))
        rw [List.filter_cons_of_pos (by simp [g]),List.length_cons,List.length_cons]
        omega

abbrev Exact (x : Word) := { o : Option Val // ∀ v, o = some v ↔ H x v }
abbrev Next (a : Val) := { o : Option Val // ∀ b, o = some b ↔ One a b }

def answer (p : H x a) : Exact x :=
  ⟨some a, fun _ => ⟨fun h => (Option.some.inj h) ▸ p,fun h => congrArg some (p.unique h)⟩⟩

def dead (p : ¬∃ v, H x v) : Exact x :=
  ⟨.none,fun v => ⟨fun e => by contradiction,fun h => (p ⟨v,h⟩).elim⟩⟩

def next (p : One a v) : Next a :=
  ⟨some v,fun _ => ⟨fun h => (Option.some.inj h) ▸ p,fun h => congrArg some (p.unique h)⟩⟩

def Call (x : Word) := ∀ y, Child y x → Exact y

def one (a : Val) (get : ∀ y, a = d y → Exact y) : Next a :=
  match a with
  | halt => next .stop
  | c x => next (.keep x)
  | d x =>
    let z := get x rfl
    ⟨z.val.map turn, fun b => by
      constructor
      · intro t
        obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp t
        exact .call ((z.property _).mp e)
      · intro t
        cases t with
        | call p =>
          rw [(z.property _).mpr p]
          rfl⟩

def pair (x : Word) (get : Call (P :: x)) : Exact (P :: x) :=
  let m := get x (.sub _)
  match e : m.val with
  | .none => dead (by
      rintro ⟨v,h⟩
      cases h with
      | pair p _ _ => have := (m.property _).mpr p; rw [e] at this; contradiction)
  | some a =>
    let p := (m.property a).mp e
    let j := one a (fun y d => get y (.left (d ▸ p)))
    match t : j.val with
    | .none => dead (by
        rintro ⟨v,h⟩
        cases h with
        | pair q g _ =>
          cases p.unique q
          have := (j.property _).mpr g
          rw [t] at this; contradiction)
    | some b =>
      let q := (j.property b).mp t
      let g := one b (fun y d => get y (.right p (d ▸ q)))
      ⟨g.val,fun v => by
        refine ⟨fun k => .pair p q ((g.property _).mp k),?_⟩
        intro h
        cases h with
        | pair p' q' k =>
          cases p.unique p'
          cases q.unique q'
          exact (g.property _).mpr k⟩

def evaluate : ∀ x, Call x → Exact x
  | [], _ => answer .empty
  | i :: x, get =>
    if h : i = R then h.symm ▸ answer (H.last x)
    else
      have g : i = P := (bitRP i).resolve_left h
      g.symm ▸ pair x (g ▸ get)

def solve (x : Word) (s : List Word) (p : Acc Fresh (s,x)) (h : Valid s x) : Exact x :=
  @Acc.rec _ Fresh (fun t _ => Valid t.1 t.2 → Exact t.2)
    (fun t _ rec h =>
      if m : t.2 ∈ t.1 then
        dead (fun e => descent (h _ m) ((access_iff t.2).mpr e))
      else evaluate t.2 (fun y a => rec (t.2 :: t.1,y) ⟨m,rfl,a⟩ (push h a)))
    (s,x) p h

theorem finite (p : Bounded) (x : Word) : Acc Fresh ([],x) := by
  obtain ⟨_,h,g⟩ := p x
  exact covered g h []

def read (p : Bounded) (x : Word) : Exact x :=
  solve x [] (finite p x) (fun _ e => by contradiction)

theorem knows (p : Bounded) : Knows (fun x => (read p x).val) :=
  fun x => (read p x).property

theorem decided_of_bounded (p : Bounded) :
    MachineDecidedBy Sister.M
      (Sister.decideWith (reduce (guard_of_knows (knows p)))) :=
  decided_of_knows (knows p)

end Decidability.M4N2.Gliders.Scan.T19.Power.Tiles.Tree
