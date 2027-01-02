import Decidability.M4N2.Gliders.T19M7.Cycles.TriSpine

/-!
# Lifting the trace from a binary return to the positive boundary

The missing score is exactly the number of carries reaching the boundary.
On M7 the first carry adds an extra trit. The trace stops just before the
next carry would spill.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}

def mass : Engine.State → Nat
 | callT x => width x + 1
 | go r => score r

def total (d : Engine.Pair) := mass d.1 + d.2.length

def addData : Engine.State → W → Engine.State
 | callT x, z => callT (cat x z)
 | go r, z => go (add r z)

def grow (f : Engine.Pair) (z : W) : Engine.Pair := (addData f.1 z,f.2)

theorem Hop.lift (d : Hop e f g) :
    ∃ k, total f = total g + k ∧ ∀ b r, Hop b (grow f r) (grow g (asc b k r)) := by
  cases d with
  | zero =>
    exact ⟨0,by simp only [total,mass,width,List.length_cons]; omega,fun _ _ => .zero _ _⟩
  | one =>
    exact ⟨0,by simp only [total,mass,width,List.length_cons]; omega,fun _ _ => .one _ _⟩
  | turnN =>
    exact ⟨0,by simp only [total,mass,width,score,List.length_cons]; omega,fun _ _ => .turnN _ _⟩
  | turnD =>
    exact ⟨0,by simp only [total,mass,score,List.length_cons]; omega,fun _ _ => .turnD _ _⟩
  | tickN =>
    exact ⟨0,by simp only [total,mass,score,List.length_cons];rfl,fun _ _ => .tickN _ _⟩
  | tickD x w =>
    obtain ⟨k,d,p⟩ := carry x
    unfold shift at d
    refine ⟨k,by simp only [total,mass,score,List.length_cons]; omega,?_⟩
    intro b r
    simp only [grow,addData,add,← p]
    exact .tickD _ _
  | marker x w =>
    obtain ⟨k,d,p⟩ := carry x
    unfold shift at d
    refine ⟨k,by simp only [total,mass,score,width]; omega,?_⟩
    intro b r
    simp only [grow,addData,add,cat,← p]
    exact .marker _ _

theorem Trace.lift (d : Trace e f g) :
    ∃ k, total f = total g + k ∧ ∀ b r, Trace b (grow f r) (grow g (asc b k r)) := by
  induction d with
  | same => exact ⟨0,rfl,fun _ _ => .same _⟩
  | more m _ ih =>
    obtain ⟨j,t,u⟩ := m.lift
    obtain ⟨k,s,v⟩ := ih
    exact ⟨j+k,by omega,fun b r => by rw [asc_add]; exact .more (u b r) (v b _)⟩

theorem Trace.toPad (d : Trace e (go (exit e),w) (callT e,s)) :
    s.length ≤ w.length ∧ Trace (i e) (go (exit e),w)
        (callT (Short.pad (w.length-s.length)),s) := by
  obtain ⟨k,t,h⟩ := d.lift
  change 1 + w.length = 1 + s.length + k at t
  exact ⟨by omega,by rw [show w.length-s.length=k by omega]; exact h (i e) e⟩

theorem read (p : Space.probe w 0 = some (put I k (O :: O :: s))) :
    Trace (i e) (go (exit e),w) (callT (Short.pad k),s) := by
  have t := (Trace.fromObservation (Boundary.see p)).toPad.2
  rw [Space.probe,put,List.append_nil] at p
  have h := Space.prefix_cost _ p
  simp only [length_put,List.length_cons] at h
  rwa [show w.length-s.length=k by omega] at t

theorem Hop.mono (d : Hop (i e) f g) : total f ≤ total g := by
  cases d with
  | tickD x | marker x =>
    have u := growth x; unfold push at u
    simp only [total,mass,width,score,List.length_cons] at *
    omega
  | _ => simp only [total,mass,width,score,List.length_cons] <;> omega

theorem Trace.mono (d : Trace (i e) f g) : total f ≤ total g := by
  induction d with
  | same => exact Nat.le_refl _
  | more p _ ih => exact Nat.le_trans p.mono ih

def Spill : Engine.Pair → Prop
 | (callT (t x),_) => ∃ j, x = Block.zeros j e
 | _ => False

theorem spill_incr (p : Spill f) (g₁ : Hop (i e) f g) : total f < total g := by
  cases g₁ <;> try contradiction
  obtain ⟨j,rfl⟩ := p
  simp only [total,mass,score,width,← show push = jump (i e) from rfl,
    width_first,width_zero]
  omega

theorem sep (q : Spill f) (d : Trace (i e) f g) (p : total g ≤ total f) : f=g := by
  cases d with
  | same => rfl
  | more d t => have := spill_incr q d; have := t.mono; exfalso; omega

theorem uniqueSpill (p : Trace (i e) f g) (r : Trace (i e) f h) (s : Spill g) (t : Spill h)
    (m : total g=total h) : g=h := by
  rcases p.aligned r with d|d
  · exact sep s d (Nat.le_of_eq m.symm)
  · exact (sep t d (Nat.le_of_eq m)).symm

def Blank (f : Engine.Pair) := ∀ v, ¬Meaning (i e) f.1 f.2 v

theorem Trace.blank (p : Trace (i e) f g) : Blank f ↔ Blank g := by
  obtain ⟨a,u⟩ := f
  obtain ⟨b,v⟩ := g
  exact ⟨fun d r h => d _ (p.sameResult.run_iff.mpr h),
    fun d r h => d _ (p.sameResult.run_iff.mp h)⟩

theorem Spins.blank (p : Spins x) (w) : Blank (callT x,w) := by
  rintro _ ⟨r,g,_⟩
  exact Dependency.cycle (Trace.path p) (by decide) g

theorem padEven (d : Blank (callT (Short.pad k),s)) :
    ∃ n, k=2*n+2 := by
  cases k with
  | zero => exact (d hit ⟨_,.endWord,Engine.stopped _ _⟩).elim
  | succ k =>
    rcases natCases k with ⟨n,rfl⟩|⟨n,rfl⟩
    · rw [Short.padOdd] at d
      exact (d hit ⟨_,.oneEnd (zero_hit n),Engine.stopped _ _⟩).elim
    · exact ⟨n,rfl⟩

theorem forcesP (d : Blank (go (exit e),w)) :
    ∃ n s, Space.probe w 0 = some (put I (2*n+2) (O :: O :: s)) ∧
      Trace (i e) (go (exit e),w) (callT (t (Block.zeros n e)),s) := by
  obtain ⟨v,p⟩ := run_total (exit e) w
  have g : v=hit := by
    cases v with
    | hit => rfl
    | nextW _ | exit _ => exact (d _ (run_pair p (by simp) (i e))).elim
  subst v
  obtain ⟨y,h⟩ := Cross.need (b := e) (x := e) p
  obtain ⟨k,s,rfl⟩ := (Cross.action h).1
  have a := read h
  obtain ⟨n,rfl⟩ := padEven (a.blank.mp d)
  rw [Short.padEven] at a
  exact ⟨_,_,h,a⟩

theorem spillAt (p : Space.probe w 0 = some (put I (2*n+2) (O :: O :: s))) :
    total (callT (t (Block.zeros n e)),s) = w.length+2 := by
  rw [Space.probe,put,List.append_nil] at p
  have t := Space.prefix_cost _ p
  simp only [length_put,List.length_cons] at t
  simp only [total,mass,width,width_zero]
  omega

theorem recover (g : Trace (i e) (go (exit e),w) (callT (t (Block.zeros n e)),s))
    (h : Blank (go (exit e),w))
    (a : total (callT (t (Block.zeros n e)),s) = w.length+2) :
    Space.probe w 0 = some (put I (2*n+2) (O :: O :: s)) := by
  obtain ⟨k,z,p,u⟩ := forcesP h
  have eq := uniqueSpill g u ⟨n,rfl⟩ ⟨k,rfl⟩ (a.trans (spillAt p).symm)
  obtain ⟨ab,rfl⟩ := Prod.mk.inj eq
  have e : n=k := by
    have := congrArg width (W.t.inj (Engine.State.callT.inj ab))
    rw [width_zero,width_zero] at this; omega
  rwa [e]

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel
