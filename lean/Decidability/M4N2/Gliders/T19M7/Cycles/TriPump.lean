import Decidability.M4N2.Gliders.T19M7.Cycles.TriWidth

/-!
# From a dependency cycle to a repeat of the actual interpreter

The grouped call H(1x) can be entered directly at H(x),10. A
positive-cost edge at the end of the path removes this ambiguity.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

open Dependency

def Pump (x : W) (w : Word) := Goes (callT x,[]) (callT x,w)

inductive Visit (x : W) : W → Word → Prop where
 | here {y : W} {w : Word} : Goes (callT x,[]) (callT y,w) → Visit x y w
 | grouped {y : W} {w : Word} :
    Goes (callT x,[]) (callT y,I::O::w) → Visit x (i y) w

theorem Visit.withZero (a : Visit x (o y) w) : Goes (callT x,[]) (callT y,O :: O :: w) := by
  cases a with
  | here d => exact d.last (.zero _ _)

theorem Visit.withOne (a : Visit x (i y) w) : Goes (callT x,[]) (callT y,I :: O :: w) := by
  cases a with
  | here d => exact d.last (.one _ _)
  | grouped d => exact d

theorem positive (p : Edge y m z) (d : 0<m) (a : Visit x y w) :
    ∃ s, s.length=m+w.length ∧ Goes (callT x,[]) (callT z,s) := by
  cases p with
  | zero => exact ⟨_,by simp; omega,a.withZero⟩
  | one => exact ⟨_,by simp; omega,a.withOne⟩
  | laterO => contradiction
  | laterI g =>
    exact ⟨I::w,by simp; omega,
      a.withOne.join (((Trace.returned g (by simp) _).last (.turnD _ _)).last (.tickN _ _))⟩

theorem visit (p : Edge y m z) (a : Visit x y w) :
    ∃ s, s.length=m+w.length ∧ Visit x z s := by
  by_cases d : 0<m
  · obtain ⟨s,t,u⟩ := positive p d a
    exact ⟨s,t,.here u⟩
  · cases p with
    | laterO g =>
      exact ⟨w,by omega,.grouped (a.withZero.join ((Trace.returned g (by simp) _).last (.tickN _ _)))⟩
    | _ => exfalso; omega

theorem path_visit (p : Path y m z) (a : Visit x y w) :
    ∃ s, s.length=m+w.length ∧ Visit x z s := by
  induction p generalizing w with
  | same => exact ⟨_,by omega,a⟩
  | step t _ ih =>
    obtain ⟨_,g,f⟩ := visit t a
    obtain ⟨_,h,q⟩ := ih f
    exact ⟨_,by omega,q⟩

theorem close (p : Path x m y) (a : Edge y n x) (g : 0<n) :
    ∃ w, w.length=n+m ∧ Pump x w := by
  obtain ⟨_,h,t⟩ := path_visit p (Visit.here (Trace.same _))
  obtain ⟨w,d,f⟩ := positive a g t
  exact ⟨_,by simp at h; omega,f⟩

theorem cycle_pump (p : Path x m x) (g : 0<m) :
    ∃ y w, w.length=m ∧ Pump y w := by
  rcases path_split p with ⟨_,e⟩|⟨y,a,b,f,h,rfl⟩
  · exfalso; omega
  by_cases u : 0<a
  · exact ⟨_,close h f u⟩
  cases f with
  | laterO q =>
    rcases path_split h with ⟨_,t⟩|⟨z,c,d,v,r,rfl⟩
    · exfalso; omega
    have d : 0<c := by cases v <;> omega
    obtain ⟨_,t,j⟩ := close (r.trans (.step (.laterO q) (.same _))) v d
    exact ⟨_,_,by omega,j⟩
  | _ => exfalso; omega

theorem stripzero {a : Fin 2} (d : Goes (t₁,p++[a]) (callT x,q++[O])) :
    a=O ∧ Goes (t₁,p) (callT x,q) := by
  generalize h₁ : (t₁,p++[a]) = f, h₂ : (callT x,q++[O])=g at d
  induction d generalizing t₁ p a with
  | same =>
    obtain ⟨rfl,z⟩ := Prod.mk.inj (h₁.trans h₂.symm)
    obtain ⟨rfl,rfl⟩ := Space.matching z
    exact ⟨rfl,.same _⟩
  | @more c z f d u ih =>
    cases h₁; cases h₂
    cases t₁ with
    | callT y =>
      cases d with
      | zero =>
        obtain ⟨s,t⟩ := ih (p:=O::O::p) rfl rfl
        exact ⟨s,.more (.zero _ _) t⟩
      | one =>
        obtain ⟨s,t⟩ := ih (p:=I::O::p) rfl rfl
        exact ⟨s,.more (.one _ _) t⟩
      | marker =>
        obtain ⟨s,t⟩ := ih (p:=p) rfl rfl
        exact ⟨s,.more (.marker _ _) t⟩
    | go v =>
      cases p with
      | nil =>
        cases d with
        | tickN => have := (ih (p:=[]) (a:=I) rfl rfl).1; contradiction
        | tickD | turnN | turnD => cases u.finished
      | cons j p =>
        rw [List.cons_append] at d
        cases d with
        | tickN =>
          obtain ⟨s,t⟩ := ih (p:=I::p) rfl rfl
          exact ⟨s,.more (.tickN _ _) t⟩
        | tickD =>
          obtain ⟨s,t⟩ := ih (p:=p) rfl rfl
          exact ⟨s,.more (.tickD _ _) t⟩
        | turnD =>
          obtain ⟨s,t⟩ := ih (p:=p) rfl rfl
          exact ⟨s,.more (.turnD _ _) t⟩
        | turnN =>
          obtain ⟨s,t⟩ := ih (p:=p) rfl rfl
          exact ⟨s,.more (.turnN _ _) t⟩

inductive Twist : Word → Word → Prop where
 | stay (w : Word) : Twist w w
 | turn {w p : Word} {a : Fin 2} : Twist (a::w) p → Twist (w++[a]) p

theorem Twist.len (p : Twist w s) : w.length=s.length := by
  induction p with
  | stay => rfl
  | turn _ ih => simpa using ih

theorem Twist.mem (p : Twist w s) (a : Fin 2) : a ∈ w ↔ a ∈ s := by
  induction p with
  | stay => rfl
  | turn _ ih => rw [← ih]; simp [or_comm]

theorem cut_site (d : Goes (Site n (s++[O])) (Site n ((s++[O])++(w++[I])))) :
    ∃ x, Pump x (I::w) := by
  rw [← List.append_assoc] at d
  obtain ⟨x,g,t⟩ := cut d
  have a := (g.append [O]).last (.tickN _ _)
  exact ⟨x,(Trace.dropTurn (p:=[]) t).join (a.append w)⟩

theorem site_pump {s w : Word} (p : Goes (Site n s) (Site n (s++w))) (h : w≠[]) :
    ∃ x t, Pump x t ∧ Twist w t := by
  rcases Space.last_cell s with rfl|⟨v,a,rfl⟩
  · have l : (wrap n []).length < (wrap n ([]++w)).length := by
      cases w <;> first | contradiction | simp [wrap,length_put]
    cases (after_site p l).finished
  rcases Space.last_cell w with rfl|⟨u,b,rfl⟩
  · contradiction
  rcases bit b with rfl|rfl
  · rw [← List.append_assoc] at p
    obtain ⟨rfl,d⟩ := stripzero p
    rw [List.append_assoc] at d
    obtain ⟨_,_,f,t⟩ := site_pump (s:=v) (w:=O::u) d (by simp)
    exact ⟨_,_,f,.turn t⟩
  · rcases bit a with rfl|rfl
    · obtain ⟨_,d⟩ := cut_site p
      exact ⟨_,_,d,.turn (.stay _)⟩
    · rw [← List.append_assoc] at p
      have d := Trace.dropTurn p
      rw [List.append_assoc] at d
      obtain ⟨_,_,f,t⟩ := site_pump (s:=v) (w:=I::u) d (by simp)
      exact ⟨_,_,f,.turn t⟩
termination_by s.length
decreasing_by all_goals simp_all

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
