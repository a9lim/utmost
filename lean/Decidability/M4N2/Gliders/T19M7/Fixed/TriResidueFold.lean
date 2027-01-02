import Decidability.M4N2.Gliders.T19M7.Fixed.TriResidue

/-!
# All fixed points through one immediate T19 hit
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Residue

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}

def RunFrom (n : Nat) (s : Word) (v : Tri.Result) :=
  Suffix.Run shift (nextW (t (Block.ones n e))) s v

theorem read_wrap (n s v) :
    Suffix.Run shift (exit e) (wrap n s) v ↔ RunFrom n s v := by
  change Cross.Start e e (wrap n s) v ↔ _
  rw [wrap,Cross.turn_odd,Cross.onD,Cross.onD]
  change Suffix.Run shift (nextW (t (jump e (Block.zeros n e)))) s v ↔ _
  rw [Block.early]
  rfl

theorem Leaves.extend (p : Leaves x s) (h : j + (width x-s.length) = 2*n+1) :
    H (Band.putTail x j) v ↔ RunFrom n s v := by
  obtain ⟨k,d,g⟩ := Trace.lift p
  change width x+1+0=0+1+s.length+k at d
  have t := g e (Band.tail j)
  change Trace e (callT (Band.putTail x j),[]) (callT (asc e k (Band.tail j)),s) at t
  rw [Band.next e _ _ _ rfl,show j+k=2*n+1 by omega,Band.tail1] at t
  have z := (t.last (.marker _ _)).sameResult [] v
  simp only [List.append_nil,Meaning,Cross.Finish,Block.early] at z
  constructor
  · intro a
    exact z.mp ⟨_,a,.nil _⟩
  · intro a
    obtain ⟨_,u,f⟩ := z.mpr a
    cases f
    exact u

inductive Close : W → Tri.Result → Fin 2 → Prop where
 | direct (x : W) : Close x (nextW (i x)) I
 | late {x y : W} : H y (exit x) → Close x (nextW (o y)) I
 | early {x y : W} : H y (nextW (o x)) → Close x (exit y) O

variable {c₀ : Fin 2}

theorem RunFrom.ends (g : RunFrom n s v) (f : Suffix.Run shift v w u) :
    Suffix.Run shift (exit e) (wrap n (s++w)) u :=
  (read_wrap _ _ _).mpr (runsTogether g f)

theorem Close.score (f : Close x v c₀) : width x+2 ≤ Suffix.score v := by
  cases f with
  | direct => exact Nat.le_refl _
  | late p | early p =>
    have := p.fits
    simp only [Fits,width,Suffix.score] at *
    omega

theorem Close.wave (f : Close x v c₀) (h : Leaves x s) (g : RunFrom n s v) :
    Travel.wave (wrap n (s++[c₀])++[O]) := by
  cases f with
  | direct => exact Reads.close (g.ends (.one (.nil _))) (by simpa using h.one)
  | late p => exact Reads.close (g.ends (.one (.nil _))) (by simpa using h.one.swap p)
  | early p => exact Reads.close (g.ends (.zero (.work p) (.nil _))) (by simpa using h.zero)

theorem split (g : Reads (wrap n (s++[c₀])) x) :
    ∃ v, RunFrom n s v ∧ Suffix.Run shift v [c₀] (exit x) := by
  obtain ⟨v,p⟩ := run_total (nextW (t (Block.ones n e))) s
  obtain ⟨z,d⟩ := run_total v [c₀]
  have u := (read_wrap _ _ _).mp g
  cases (Suffix.Run.det u (runsTogether p d))
  exact ⟨_,p,d⟩

theorem atI (g : Reads (wrap n (s++[I])) x) :
    RunFrom n s (nextW x) := by
  obtain ⟨v,p,d⟩ := split g
  have t := (Cross.bitI.mp d).det (.nil _)
  cases v <;> cases t
  exact p

theorem atO (g : Reads (wrap n (s++[O])) x) :
    ∃ y, RunFrom n s (exit y) ∧ H y (nextW x) := by
  obtain ⟨v,p,d⟩ := split g
  obtain ⟨u,h,t⟩ := Cross.bitO.mp d
  have r := t.det (.nil _)
  cases h with
  | stay | skip => cases r
  | @work y v f =>
    cases v <;> cases r
    exact ⟨_,p,f⟩

theorem cut (p : Word) : Travel.wave (p++[O]) ↔
    ∃ n s x v c, p=wrap n (s++[c]) ∧ Leaves x s ∧ RunFrom n s v ∧ Close x v c := by
  constructor
  · intro g
    obtain ⟨n,w,x,rfl,f,h⟩ := (negative _).mp g
    rcases h.last with ⟨s,y,rfl,rfl,t⟩|⟨s,y,rfl,rfl,t⟩|⟨s,y,z,rfl,rfl,r,t⟩
    · exact ⟨_,_,_,_,_,rfl,t,atI f,.direct _⟩
    · obtain ⟨_,u,a⟩ := atO f
      exact ⟨_,_,_,_,_,rfl,t,u,.early a⟩
    · exact ⟨_,_,_,_,_,rfl,t,atI f,.late r⟩
  · rintro ⟨_,_,_,_,_,rfl,h,r,t⟩
    exact t.wave h r

theorem Close.cap (f : Close x v c₀) (h : Leaves x s) (g : RunFrom n s v) :
    width x-s.length ≤ 2*n+1 := by
  have a := Stack.short g
  rw [Suffix.score,width,width_one,width] at a
  have := h.length
  have := f.score
  omega

def Cut (n : Nat) (s : Word) (c : Fin 2) (x : W) (j : Nat) :=
  Leaves x s ∧ j+(width x-s.length)=2*n+1 ∧
  ∃ v, H (Band.putTail x j) v ∧ Close x v c

theorem Cut.wave (f : Cut n s c₀ x j) : Travel.wave (wrap n (s++[c₀])++[O]) := by
  obtain ⟨h,a,v,r,g⟩ := f
  exact g.wave h ((h.extend a).mp r)

theorem split_wave (p : Word) : Travel.wave (p++[O]) ↔
    ∃ n s c x j, p=wrap n (s++[c]) ∧ Cut n s c x j := by
  constructor
  · intro g
    obtain ⟨n,s,x,v,c,rfl,h,t,f⟩ := (cut _).mp g
    have d := f.cap h t
    have a : (2*n+1-(width x-s.length))+(width x-s.length)=2*n+1 := by omega
    exact ⟨_,_,_,_,_,rfl,h,a,_,(h.extend a).mpr t,f⟩
  · rintro ⟨_,_,_,_,_,rfl,h⟩
    exact h.wave

theorem fixed_iff (m : Nat) :
    0<m ∧ Double.Seven.B m=m ↔
      ∃ n s c x j, m=Double.Seven.start (wrap n (s++[c])++[O]) ∧ Cut n s c x j := by
  rw [←join_nat]
  constructor
  · rintro ⟨_,p,g,_,rfl⟩
    obtain ⟨_,_,_,_,_,rfl,u⟩ := (split_wave _).mp g
    exact ⟨_,_,_,_,_,rfl,u⟩
  · rintro ⟨_,_,_,_,_,rfl,u⟩
    obtain ⟨_,p,_⟩ := before u.wave
    exact ⟨_,_,u.wave,p,rfl⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Residue
