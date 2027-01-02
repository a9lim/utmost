import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedHalt

/-!
# Both tests are necessary for fixed prefixes

There is no single binary prefix p with M7(p w) halting iff P(w)
returns. Four suffixes witness the obstruction for every p.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}
open Joint Tri.Result Tiles.Golden.TriPos

def firstA : Word := [I,O,I,O]
def firstB : Word := [I,O,O,I,O,I,O,I,O]

theorem onA {v} (h : PCall (i (push x)) v) :
    Suffix.Run push (exit x) firstA (turn v) :=
  .one (.zero (.skip _) (.one (.zero (.work h) (.nil _))))

theorem onB {v} (h : PCall (i (i (o (push (push x))))) v) :
    Suffix.Run push (exit x) firstB (turn v) :=
  .one (.zero (.skip _) (.zero (.skip _) (.one (.zero (.work (.marker _))
    (.one (.zero (.skip _) (.one (.zero (.work h) (.nil _)))))))))

theorem clash (x) (a : Joint.Program push (exit x) firstA)
    (b : Joint.Program push (exit x) firstB) : False := by
  rcases (show (∃ z, push x=t z) ∨ ∃ z, push (push x)=t z by
    cases x with
    | i => exact .inl ⟨_,rfl⟩
    | e | o | t => exact .inr ⟨_,rfl⟩) with ⟨z,f⟩|⟨z,f⟩
  · have g : PCall (i (push x)) (exit (t (push (push z)))) := by
      rw [f]; exact .oneMore (.marker _) (.marker _)
    cases (onA g).hit_iff.mp a
  · have g : PCall (i (i (o (push (push x))))) (nextW (i (push (t (push (o (push z))))))) := by
      have g0 : PCall (o (t z)) (nextW (t (o (push z)))) := .zeroMore (.marker _)
      rw [f]; exact .oneExit (.oneMore g0 (.marker _))
    cases (onB g).hit_iff.mp b

theorem cut {v} (h : Joint.Program push v (w++u)) :
    ∃ r, Suffix.Run push v w r ∧ Joint.Program push r u := by
  induction w generalizing v with
  | nil => exact ⟨_,.nil _,h⟩
  | cons j w ih =>
    rw [List.cons_append] at h
    cases h with
    | tick t a =>
      obtain ⟨_,g,f⟩ := ih a
      exact ⟨_,.zero t g,f⟩
    | swap a =>
      obtain ⟨_,g,f⟩ := ih a
      exact ⟨_,.one g,f⟩

theorem no_one (w) (d : ¬Halts w) (h : Halts (w++[O]))
    (a : Halts (w++firstA)) (b : Halts (w++firstB)) : False := by
  obtain ⟨v,p,f⟩ := cut ((Joint.physical _).mpr h)
  obtain ⟨_,y,m⟩ := cut ((Joint.physical _).mpr a)
  obtain ⟨_,z,n⟩ := cut ((Joint.physical _).mpr b)
  cases p.det y
  cases p.det z
  cases v with
  | hit => exact d ((Joint.physical _).mp (p.hit_iff.mpr rfl))
  | nextW x =>
    cases f with
    | tick g q => cases g; cases q
  | exit x => exact clash x m n

def Returns (w : Word) := ∃ u, Space.probe w 0=some u
def Sound (w : Word) := ∀ u, Halts (w++u) → Returns u

theorem retA : Returns firstA := ⟨[I,O,O,I,O,I],by decide +kernel⟩
theorem retB : Returns firstB := ⟨[I,I,O,O,O,O,I,O,I,O,I],by decide +kernel⟩
theorem retO : Returns [O] := ⟨[O,O,I],by decide +kernel⟩

theorem noRet {z} (h : Space.probe z 0=none) : ¬Returns z := by
  rintro ⟨_,u⟩
  rw [h] at u; contradiction

theorem impossible (p : Word) : ¬ ∀ w, Returns w ↔ Halts (p++w) := by
  intro h
  apply no_one p _ ((h _).mp retO) ((h _).mp retA) ((h _).mp retB)
  rw [← List.append_nil p,← h]
  exact noRet (by decide +kernel)

theorem halt1 {w} (h : F (Double.Seven.start w)%2=1) : Halts w :=
  (Double.Seven.physical _).mpr ⟨1,h⟩

theorem halt2 {w} (h : F (F (Double.Seven.start w))%2=1) : Halts w :=
  (Double.Seven.physical _).mpr ⟨2,h⟩

theorem sweep {w} (h : F (F (Double.Seven.start w))=0)
    (a : F (Double.Seven.start w)%2=0) : ¬Halts w := by
  intro z
  obtain ⟨i,u⟩ := (Double.Seven.physical _).mp z
  match i with
  | 0 => rw [nth,Double.Seven.start] at u; omega
  | 1 => rw [nth,nth] at u; omega
  | j+2 => rw [nth,nth,h,zero_nth] at u; contradiction

theorem short_list (w : Word) (l : w.length≤3) :
    w=[] ∨ w=[O] ∨ w=[I] ∨ w=[O,O] ∨ w=[O,I] ∨ w=[I,O] ∨ w=[I,I] ∨
    w=[O,O,O] ∨ w=[O,O,I] ∨ w=[O,I,O] ∨ w=[O,I,I] ∨ w=[I,O,O] ∨
    w=[I,O,I] ∨ w=[I,I,O] ∨ w=[I,I,I] := by
  cases w with
  | nil => simp
  | cons a w =>
    cases w with
    | nil => rcases bit a with rfl|rfl <;> simp
    | cons b w =>
      cases w with
      | nil => rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> simp
      | cons c w =>
        have t : w=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at l; omega)
        subst w
        rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;>
          rcases bit c with rfl|rfl <;> simp

theorem filter_short (l : w.length≤3)
    (n0 : ¬Halts (w++[])) (n1 : ¬Halts (w++[I,O]))
    (n2 : ¬Halts (w++[I,O,O,I,O,I,O])) :
    w=[] ∨ w=[I,I] ∨ w=[I,O,I] := by
  rcases short_list w l with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact (n0 (halt1 (by decide +kernel))).elim
  · exact (n1 (halt1 (by decide +kernel))).elim
  · exact (n0 (halt1 (by decide +kernel))).elim
  · exact (n0 (halt1 (by decide +kernel))).elim
  · exact (n1 (halt2 (by decide +kernel))).elim
  · exact .inr (.inl rfl)
  · exact (n0 (halt1 (by decide +kernel))).elim
  · exact (n0 (halt1 (by decide +kernel))).elim
  · exact (n0 (halt1 (by decide +kernel))).elim
  · exact (n0 (halt1 (by decide +kernel))).elim
  · exact (n2 (halt2 (by decide +kernel))).elim
  · exact .inr (.inr rfl)
  · exact (n0 (halt1 (by decide +kernel))).elim
  · exact (n1 (halt1 (by decide +kernel))).elim

theorem short_sound (l : w.length≤3) (a : Sound w) :
    w=[] ∨ w=[I,I] ∨ w=[I,O,I] := by
  have n0 : ¬Halts (w++[]) := fun h => noRet (by decide +kernel) (a _ h)
  have n1 : ¬Halts (w++[I,O]) := fun h => noRet (by decide +kernel) (a _ h)
  have n2 : ¬Halts (w++[I,O,O,I,O,I,O]) := fun h => noRet (by decide +kernel) (a _ h)
  exact filter_short l n0 n1 n2

def Complete (S : Word → Prop) := ∀ u, Returns u ↔ ∃ w, S w ∧ Halts (w++u)

theorem required {S : Word → Prop} (d : Complete S) (l : ∀ w, S w → w.length≤3) :
    S [I,O,I] ∧ (S [] ∨ S [I,I]) := by
  have f : ∀ w, S w → w=[] ∨ w=[I,I] ∨ w=[I,O,I] := fun w h =>
    short_sound (l w h) (fun u z => (d u).mpr ⟨_,h,z⟩)
  constructor
  · obtain ⟨w,h,t⟩ := (d firstB).mp retB
    rcases f w h with rfl|rfl|rfl
    · exact (sweep (by decide +kernel) (by decide +kernel) t).elim
    · exact (sweep (by decide +kernel) (by decide +kernel) t).elim
    · exact h
  · obtain ⟨w,h,t⟩ := (d firstA).mp retA
    rcases f w h with rfl|rfl|rfl
    · exact .inl h
    · exact .inr h
    · exact (sweep (by decide +kernel) (by decide +kernel) t).elim

theorem doubleSound (w) : Halts ([I,I]++w) → Returns w := by
  intro h
  have t := (Joint.physical _).mpr h
  change Joint.Program push (exit e) (I::I::w) at t
  cases t with
  | swap d =>
    cases d with
    | swap q => exact Cross.need ((Cross.hit_iff (b:=i e) (x:=o e)).mpr q)

theorem twiceStep (p : F (F n)%2=1) : Double.Seven.Hits (4*n) := by
  have a : 0<n := positive_input (positive_input (n:=F n) (by omega))
  rcases E.full a with d|⟨j,rfl,d⟩
  · have g : E (F (F n)) := (show 2*(F (F n)/2)+1=F (F n) by omega) ▸ E.odd _
    refine ⟨2,?_⟩
    rw [nth,nth,nth,Double.Seven.nested d,Double.Seven.base g]
    have := g.pos; omega
  · refine ⟨1,?_⟩
    rw [nth,nth,show 4*(2*j)=2*(4*j) by omega,Double.Seven.base d.four]
    have := d.pos; omega

theorem doubleOr (w) : Returns w ↔ Halts ([I,I]++w) ∨ Halts ([I,O,I]++w) := by
  constructor
  · rintro ⟨_,h⟩
    rw [Halts,Halts,Double.Seven.physical,Double.Seven.physical,
      show [I,I]++w=I::I::w by rfl,show [I,O,I]++w=I::O::I::w by rfl,prefixed]
    have f : Double.Seven.start (I::I::w)=4*Double.Seven.start w := by
      rw [Double.Seven.start,mi,Double.Seven.start,mi]; omega
    rw [f]
    exact (soon (returned h).2).imp twiceStep (fun u => ⟨2,u⟩)
  · exact fun h => h.elim (doubleSound w) (fun u => (any_word w).mpr (.inr u))

theorem all_short {S : Word → Prop} (l : ∀ w, S w → w.length≤3) :
    Complete S ↔ S [I,O,I] ∧ (S [] ∨ S [I,I]) ∧ (∀ w, S w → w=[] ∨ w=[I,I] ∨ w=[I,O,I]) := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := required h l
    exact ⟨a,b,fun w t => short_sound (l w t) (fun u g => (h u).mpr ⟨_,t,g⟩)⟩
  · rintro ⟨a,b,d⟩ u
    constructor
    · intro t
      rcases b with b|b
      · exact ((any_word _).mp t).elim (fun h => ⟨_,b,h⟩) (fun h => ⟨_,a,h⟩)
      · exact ((doubleOr _).mp t).elim (fun h => ⟨_,b,h⟩) (fun h => ⟨_,a,h⟩)
    · rintro ⟨w,h,t⟩
      rcases d _ h with rfl|rfl|rfl
      · exact (any_word u).mpr (.inl t)
      · exact doubleSound u t
      · exact (any_word u).mpr (.inr t)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
