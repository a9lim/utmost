import Decidability.M4N2.Few.F12.Floor

/-!
# What growth can do at the bottom of the stack

A final T can never enable a new scan. A final R that enables
a scan is replaced by a T. At a shortest growth prefix we can
thus strip one T from the result, cancelling the gain in mass.
-/

namespace Decidability.M4N2.Few.F12

open Utmost Cmd Out

theorem Scan.snocT {k v} (h : Scan k v) : Scan (k ++ [T]) (v.more [T]) := by
  cases v with
  | three | four => exact h.append _ (by intro e; cases e)
  | done =>
    generalize e : done = v at h
    induction h with
    | nil => exact .single
    | @single d =>
      cases d
      · exact .tt .nil
      · exact .last .nil
    | tt g ih =>
      cases ‹Out› <;> cases e
      exact .tt (ih rfl)
    | last g ih => exact .last (ih rfl)
    | rr4 g j ih jh =>
      cases ‹Out› <;> cases e
      exact .rr4 (g.append _ (by intro e; cases e)) (jh rfl)
    | rt4end g j ih jh =>
      exact .rt4end (g.append _ (by intro e; cases e)) (jh rfl)
    | rt44 g j p ih jh ph =>
      cases ‹Out› <;> cases e
      exact .rt44 (g.append _ (by intro e; cases e))
        (j.append _ (by intro e; cases e)) (ph rfl)
    | _ => cases e

def EndT (k) := ∃ v : Out, Scan k (v.more [T])

theorem endT (k) : EndT (k ++ [T]) := by
  obtain ⟨v,h⟩ := total k
  exact ⟨v,h.snocT⟩

theorem EndT.one_rr {k t} (g : Scan k (four t)) (h : EndT (triple t)) :
    EndT (pair k) := by
  obtain ⟨v,j⟩ := h
  refine ⟨one v, ?_⟩
  cases v <;> exact .rr4 g j

theorem EndT.rt {k t} (g : Scan k (four t)) (h : EndT (pair t)) :
    EndT (R :: T :: k) := by
  obtain ⟨v,j⟩ := h
  cases v with
  | done => exact ⟨done,.rt4end g j⟩
  | three y => exact ⟨four (T :: y),.rt43 g j⟩
  | four y =>
    obtain ⟨v,p⟩ := endT (pair y)
    refine ⟨one v, ?_⟩
    cases v <;> exact .rt44 g j p

theorem EndT.r {k} (d : Cmd) (h : EndT k) : EndT (R :: d :: k) := by
  obtain ⟨v,g⟩ := h
  cases v with
  | done => exact ⟨done,.last g⟩
  | three y =>
    cases d
    · exact ⟨four (T :: T :: y),.rt3 g⟩
    · exact ⟨four (T :: R :: y),.rr3 g⟩
  | four y =>
    cases d
    · exact .rt g (endT (pair y))
    · exact .one_rr g (endT (triple y))

theorem Scan.snocR {k} (h : Scan k done) : EndT (k ++ [R]) := by
  generalize e : done = v at h
  induction h with
  | nil => exact ⟨done,.single⟩
  | @single d =>
    cases d
    · exact ⟨three [],.tr⟩
    · exact ⟨done,.last .nil⟩
  | tt g ih =>
    cases ‹Out› <;> cases e
    obtain ⟨v,g⟩ := ih rfl
    refine ⟨push v, ?_⟩
    cases v <;> exact .tt g
  | last g ih => exact .r _ (ih rfl)
  | rr4 g j ih jh =>
    cases ‹Out› <;> cases e
    exact .one_rr (g.append _ (by intro e; cases e)) (jh rfl)
  | rt4end g j ih jh =>
    exact .rt (g.append _ (by intro e; cases e)) (jh rfl)
  | rt44 g j p ih jh ph =>
    cases ‹Out› <;> cases e
    obtain ⟨v,p⟩ := ph rfl
    refine ⟨one v, ?_⟩
    cases v <;> exact .rt44 (g.append _ (by intro e; cases e))
      (j.append _ (by intro e; cases e)) p
  | _ => cases e


theorem scan_snocT (k) : scan (k ++ [T]) = (scan k).more [T] :=
  scan_iff.mpr (scan_iff.mp rfl).snocT

theorem grow_snocT (k) :
    grow (k ++ [T]) = (grow k).map (· ++ [T]) := by
  unfold grow
  rw [scan_snocT]
  cases scan k with
  | four t =>
    simp only [Out.more]
    rw [show triple (t ++ [T]) = triple t ++ [T] from rfl, scan_snocT]
    cases scan (triple t) <;> rfl
  | _ => rfl

theorem grow_snocR {k u} (h : grow k = none) (g : Next u (k ++ [R])) :
    ∃ y, u = y ++ [T] := by
  have b := grow_iff.mpr g
  unfold grow at h b
  cases e : scan k with
  | done =>
    obtain ⟨v,j⟩ := (scan_iff.mp e).snocR
    rw [scan_iff.mpr j] at b
    cases v with
    | four t =>
      simp only [Out.more] at b
      rw [show triple (t ++ [T]) = triple t ++ [T] from rfl, scan_snocT] at b
      cases e' : scan (triple t) <;> simp only [e', Out.more] at b <;> cases b
      exact ⟨_,rfl⟩
    | _ => cases b
  | three y =>
    rw [scan_iff.mpr ((scan_iff.mp e).append [R] (by intro h; cases h))] at b
    cases b
  | four t =>
    rw [scan_iff.mpr ((scan_iff.mp e).append [R] (by intro h; cases h))] at b
    rw [e] at h
    simp only [Out.more] at b
    rw [show triple (t ++ [R]) = triple t ++ [R] from rfl] at b
    dsimp only at h
    cases j : scan (triple t) with
    | done =>
      obtain ⟨v,p⟩ := (scan_iff.mp j).snocR
      rw [scan_iff.mpr p] at b
      cases v <;> simp only [Out.more] at b <;> cases b
      exact ⟨_,rfl⟩
    | three => rw [j] at h; cases h
    | four =>
      rw [scan_iff.mpr ((scan_iff.mp j).append [R] (by intro h; cases h))] at b
      cases b

theorem Next.minimal {k u} (g : Next u k) (h : grow k.dropLast = none) :
    ∃ x y, k = x ++ [R] ∧ u = y ++ [T] := by
  have ne : k ≠ [] := by
    intro e
    subst k
    cases grow_iff.mpr g
  have eq := List.dropLast_concat_getLast ne
  rw [← eq] at g
  cases a : k.getLast ne with
  | T =>
    rw [a] at g
    have e := grow_iff.mpr g
    rw [grow_snocT, h] at e
    cases e
  | R =>
    rw [a] at g eq
    obtain ⟨y,e⟩ := grow_snocR h g
    exact ⟨_,y,eq.symm,e⟩

end Decidability.M4N2.Few.F12
