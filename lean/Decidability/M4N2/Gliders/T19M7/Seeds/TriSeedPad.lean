import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedSharp

/-!
# No single fixed prefix works even with an unlimited choice of trailing zeros
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}
open Joint Tri.Result Tiles.Golden.TriPos

def firstC := firstB ++ [I]
def Pad (w : Word) := ∃ k, Halts (w++put O k [])

theorem decompose {v z' : Tri.Result} (r : Suffix.Run push v w z') (h : Joint.Program push v (w++u)) :
    Joint.Program push z' u := by
  obtain ⟨_,p,t⟩ := cut h
  cases r.det p
  exact t

theorem stuckD (x k) : ¬ Joint.Program push (nextW x) (put O k []) := by
  induction k generalizing x with
  | zero => intro h; cases h
  | succ k ih =>
    intro h
    rw [put] at h
    cases h with
    | tick t a => cases t; exact ih _ a

theorem blocksA (f : push x=t y) :
    ∃ z, Suffix.Run push (exit x) firstA (nextW z) := by
  have g : PCall (i (push x)) (exit (t (push (push y)))) := by
    rw [f]; exact .oneMore (.marker _) (.marker _)
  exact ⟨_,onA g⟩

theorem blocksC (f : push (push x)=t y) :
    ∃ z, Suffix.Run push (exit x) firstC (nextW z) := by
  have g : PCall (i (i (o (push (push x))))) (nextW (i (push (t (push (o (push y))))))) := by
    have g0 : PCall (o (t y)) (nextW (t (o (push y)))) := .zeroMore (.marker _)
    rw [f]; exact .oneExit (.oneMore g0 (.marker _))
  exact ⟨_,Travel.runsTogether (onB g) (.one (.nil _))⟩

theorem lock (r : Suffix.Run push (exit e) w (nextW x)) : ¬ Pad w := by
  rintro ⟨k,a⟩
  exact stuckD _ _ (decompose r ((Joint.physical _).mpr a))

theorem bothPads (d : ¬ Halts w) (g : Pad w) (a : Pad (w++firstA)) (b : Pad (w++firstC)) :
    False := by
  obtain ⟨k,h⟩ := g
  obtain ⟨v,p,f⟩ := cut ((Joint.physical _).mpr h)
  cases v with
  | hit => exact d ((Joint.physical _).mp (p.hit_iff.mpr rfl))
  | nextW x => exact stuckD _ _ f
  | exit x =>
    rcases (show (∃ z, push x=t z) ∨ ∃ z, push (push x)=t z by
      cases x with
      | i => exact .inl ⟨_,rfl⟩
      | e | o | t => exact .inr ⟨_,rfl⟩) with ⟨z,f⟩|⟨z,f⟩
    · obtain ⟨_,u⟩ := blocksA f
      exact lock (Travel.runsTogether p u) a
    · obtain ⟨_,u⟩ := blocksC f
      exact lock (Travel.runsTogether p u) b

theorem noSuccess (h : J w none) : ¬ Live.Success w := by
  rintro ⟨_,u⟩
  exact Stack.reject_num (Double.forward h) (Double.forward u)

theorem succeeds (h : Returns w) : Live.Success w :=
  (Space.finite_prefix _).mpr ⟨0,h⟩

theorem retC : Returns firstC := ⟨[I,I,O,O,O,O,I,O,I,O,I,I],by decide +kernel⟩

theorem haltsMore (g : Halts w) (u) : Halts (w++u) := by
  have p := (Cross.hit_iff (b:=i e) (x:=e)).mpr ((Joint.physical _).mpr g)
  exact (Joint.physical _).mp (Cross.hit_iff.mp
    (Travel.runsTogether p (Online.finish_hit _ u)))

theorem now (h : Halts w) : Pad w := ⟨0,haltsMore h _⟩

theorem impossible_pad (p : Word) : ¬ ∀ w, Live.Success w ↔ Pad (p++w) := by
  intro h
  apply bothPads (w:=p) _ _ ((h _).mp (succeeds retA)) ((h _).mp (succeeds retC))
  · intro a
    exact noSuccess (J.last 0 0) ((h _).mpr (now (haltsMore a _)))
  · rw [← List.append_nil p,← h]
    exact ⟨_,.eof 0⟩

theorem pad_iff (w : Word) :
    Live.Success w ↔ Pad w ∨ Pad (I::O::I::w) := by
  rw [unbounded,Pad,Pad]
  exact exists_or

def PadComplete (S : Word → Prop) :=
  ∀ u, Live.Success u ↔ ∃ w, S w ∧ Pad (w++u)

theorem pad_complete {S : Word → Prop} (d : Complete S) : PadComplete S := by
  intro u
  rw [Live.Success,Space.finite_prefix]
  constructor
  · rintro ⟨k,g⟩
    have t : Returns (u++put O k []) := (any_word _).mpr ((bare _ _).mpr g)
    obtain ⟨w,h,f⟩ := (d _).mp t
    exact ⟨_,h,k,by rwa [List.append_assoc]⟩
  · rintro ⟨w,h,k,f⟩
    rw [List.append_assoc] at f
    exact ⟨_,(bare _ _).mp ((any_word _).mp ((d _).mpr ⟨_,h,f⟩))⟩

theorem bad : J [I,O,O,I,O,I,O] none :=
  .call 0 1 (.zero 0 [I,O]) (.halt 0 (.inner 0 1 (.last 0 1)))

theorem short_pad {S : Word → Prop} (l : ∀ w, S w → w.length≤3) :
    PadComplete S ↔ Complete S := by
  refine ⟨?_,pad_complete⟩
  intro h
  have f : ∀ w, S w → w=[] ∨ w=[I,I] ∨ w=[I,O,I] := by
    intro w a
    apply filter_short (l _ a)
    · rw [List.append_nil]
      intro t
      exact noSuccess (J.last 0 0) ((h _).mpr ⟨_,a,now (haltsMore t _)⟩)
    · exact fun t => noSuccess (J.last 0 1) ((h _).mpr ⟨_,a,now t⟩)
    · exact fun t => noSuccess bad ((h _).mpr ⟨_,a,now t⟩)
  apply (all_short l).mpr
  refine ⟨?_,?_,f⟩
  · obtain ⟨w,a,g⟩ := (h firstC).mp (succeeds retC)
    rcases f _ a with rfl|rfl|rfl
    · obtain ⟨_,t⟩ := blocksC (x:=e) (y:=e) rfl
      exact (lock t g).elim
    · obtain ⟨_,t⟩ := blocksC (x:=o e) (y:=i e) rfl
      exact (lock (Travel.runsTogether (.one (.one (.nil _))) t) g).elim
    · exact a
  · obtain ⟨w,a,g⟩ := (h firstA).mp (succeeds retA)
    rcases f _ a with rfl|rfl|rfl
    · exact .inl a
    · exact .inr a
    · obtain ⟨_,t⟩ := blocksA (x:=i (i e)) (y:=i e) rfl
      exact (lock (Travel.runsTogether (.one (.zero (.skip _) (.one (.nil _)))) t) g).elim

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
