import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedSize

/-!
# A three-bit prefix turns any first-return question into two halting tests

If the first return exists, one of the two runs halts within two
returns. If it is absent then both runs sweep.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}

def alt (n : Nat) := 8*n+4

theorem alt_step (n) : F (alt n)=2*F (2*F n) := by
  rw [alt,show 8*n+4=4*(2*n+1) by omega,Double.Seven.nested (.odd n),Double.Seven.odd]

theorem soon (g : 0<F n) : F (F n)%2=1 ∨ F (F (alt n))%2=1 := by
  rcases E.full g with e|⟨j,f,d⟩
  · right
    rw [alt_step,Double.Seven.base e,
      Double.Seven.base (E.odd' (n:=2*F n) (by omega) |> fun u =>
        (show 2*(2*F n)-1=4*F n-1 by omega) ▸ u)]
    omega
  · left
    rw [show F (F n)=F (2*j) by rw [f],Double.Seven.base d]
    have := d.pos; omega

theorem hits_needs (a : n%2=0) (h : Double.Seven.Hits n) : 0<F n := by
  obtain ⟨i,f⟩ := h
  cases i with
  | zero => rw [nth] at f; omega
  | succ i =>
    by_cases g : F n=0
    · rw [nth,g,zero_nth] at f; contradiction
    · omega

theorem two_runs (a : n%2=0) :
    0<F n ↔ Double.Seven.Hits n ∨ Double.Seven.Hits (alt n) := by
  constructor
  · intro h
    exact (soon h).imp (fun p => ⟨2,p⟩) (fun p => ⟨2,p⟩)
  · rintro (t|t)
    · exact hits_needs a t
    · have h := hits_needs (by unfold alt; omega : alt n%2=0) t
      rw [alt_step] at h
      by_cases g : F n=0
      · rw [g,Double.Seven.zero] at h; contradiction
      · omega

theorem prefixed (w) :
    Double.Seven.start (I::O::I::w)=alt (Double.Seven.start w) := by
  rw [Double.Seven.start,mi,Double.Seven.start,mo,Double.Seven.start,mi,alt]
  omega

def Halts (w : Word) := Utmost.HaltsFrom Sister.M 0 (Sister.input w)

theorem any_word (w) :
    (∃ u, Space.probe w 0=some u) ↔ Halts w ∨ Halts (I::O::I::w) := by
  rw [Halts,Halts,Double.Seven.physical,Double.Seven.physical,prefixed,
    ← two_runs (by rw [Double.Seven.start]; omega : Double.Seven.start w%2=0)]
  cases t : Space.probe w 0 with
  | none => rw [(no_return _).mpr t]; simp
  | some _ => exact iff_of_true ⟨_,rfl⟩ (returned t).2

theorem two (x j) :
    Halts (input x j) ∨ Halts (I::O::I::input x j) ↔ j%2=1 ∧ Online.Done x (j+1) :=
  (any_word _).symm.trans (probe_iff _ _)

theorem bare (w : Word) (k) :
    Halts (w++put O k []) ∨ Halts (I::O::I::(w++put O k [])) ↔
      ∃ u, Space.probe w k=some u := by
  rw [← any_word]
  simp only [Space.probe,put,Nat.add_zero,List.append_nil,List.length_append,
    length_put,List.length_nil]

theorem budget (w : Word) (k) :
    Halts (w++put O k []) ∨ Halts (I::O::I::(w++put O k [])) ↔
      ∃ u, J w (some u) ∧ u.length≤w.length+2+k := by
  rw [bare]
  constructor
  · rintro ⟨_,p⟩
    obtain ⟨_,_,a,l,b,_⟩ := (Space.calibrated _ _ _).mp p
    exact ⟨_,a,by omega⟩
  · rintro ⟨_,h,l⟩
    obtain ⟨_,g,_⟩ := Space.one h _ rfl
    exact ⟨_,Space.padded h g (by omega)⟩

theorem unbounded (w : Word) :
    Live.Success w ↔ ∃ k, Halts (w++put O k []) ∨ Halts (I::O::I::(w++put O k [])) :=
  (Space.finite_prefix _).trans (exists_congr fun _ => (bare _ _).symm)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
