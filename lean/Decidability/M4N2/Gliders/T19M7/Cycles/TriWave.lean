import Decidability.M4N2.Gliders.T19M7.Cycles.TriLift
import Decidability.M4N2.Gliders.T19M7.Arithmetic.M7Mirror

/-!
# Rotating a repeating trit call into a binary wave

Start the binary program immediately after the unique carry across
the positive endpoint. One repeat gives the same program with a
turn appended at the far end.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}

def Nonzero (x : W) := ∀ n, x ≠ Block.zeros n e
def Clean : Engine.State → Prop
 | callT _ => True
 | go (nextW x) | go (exit x) => Nonzero x
 | _ => False

theorem Nonzero.o (p : Nonzero x) : Nonzero (W.o x) := by
  intro n
  cases n with
  | zero => intro f; contradiction
  | succ n => exact fun g => p n (W.o.inj g)

theorem Nonzero.mark (x : W) : Nonzero (t x) := by intro n; cases n <;> simp [Block.zeros]
theorem Nonzero.carry (x : W) : Nonzero (push x) := by
  intro n
  cases n with
  | zero => cases x <;> intro f <;> contradiction
  | succ n => exact Short.push_not_zero _ _

theorem Hop.clean (g : Hop (i e) f h) (p : Clean f.1) : Clean h.1 := by
  cases g with
  | zero | one | tickN => trivial
  | turnN => exact Nonzero.o p
  | turnD => exact p
  | tickD => exact Nonzero.carry _
  | marker => exact Nonzero.mark _

theorem Hop.locate (d : Hop (i e) f g) (p : Clean f.1)
    (h : total f < total g) : ∃ n w, f=(callT (t (Block.zeros n e)),w) := by
  cases d with
  | marker x w =>
    have t : width x+1 < width (push x) := by
      simp only [total,mass,score,width] at h; unfold push; omega
    obtain ⟨j,rfl⟩ := Short.extra t
    exact ⟨_,_,rfl⟩
  | tickD x w =>
    have t : width x+1 < width (push x) := by
      simp only [total,mass,score,List.length_cons] at h; unfold push; omega
    obtain ⟨j,h⟩ := Short.extra t
    exact (p _ h).elim
  | _ => simp only [total,mass,width,score,List.length_cons] at h <;> exfalso <;> omega

theorem Trace.locate (d : Trace (i e) f g) (p : Clean f.1)
    (h : total f < total g) :
    ∃ n w, Trace (i e) f (callT (t (Block.zeros n e)),w) ∧
      Trace (i e) (callT (t (Block.zeros n e)),w) g := by
  induction d with
  | same => exfalso; omega
  | @more c z f a d ih =>
    by_cases q : total c < total z
    · obtain ⟨n,w,rfl⟩ := a.locate p q
      exact ⟨_,_,.same _,.more a d⟩
    · obtain ⟨n,w,r,u⟩ := ih (a.clean p) (by omega)
      exact ⟨_,_,.more a r,u⟩

def wrap (n : Nat) (w : Word) : Word := put I (2*n+1) (O :: O :: w)
def wave (w : Word) := Space.probe w 0 = some (I :: (w ++ [I]))

theorem init (n : Nat) (w : Word) :
    Trace (i e) (go (exit e),wrap n w) (go (nextW (t (push (Block.zeros n e)))),w) := by
  have a : Full (wrap n []) (nextW (t (push (Block.zeros n e)))) := by
    unfold Full wrap
    rw [Cross.turn_odd,Cross.onD,Cross.onD]
    have eq : push (push (Block.zeros (n+1) e)) = t (push (Block.zeros n e)) := rfl
    rw [← eq]; exact .nil _
  have g := Trace.eval a (by simp) w
  rw [wrap,Control.put_append] at g
  exact g

theorem readAt (d : Trace (i e) (go (exit e),wrap n w)
    (callT (t (Block.zeros n e)),w ++ [I])) (h : Blank (go (exit e),wrap n w)) :
    wave (wrap n w) := by
  have p := recover d h (by
    simp only [wrap,total,mass,width,width_zero,length_put,List.length_append,
      List.length_cons,List.length_nil]; omega)
  rw [wave,p,wrap,Control.put_append]
  rfl

theorem rotateTrace (d : Spins x) :
    ∃ n w, wave (wrap n w) ∧
      Trace (i e) (go (exit e),wrap n w) (callT x,[I]) ∧ (wrap n w).length = width x := by
  have gt : total (callT x,[]) < total (callT x,[I]) :=
    Nat.lt_succ_self _
  obtain ⟨n,w,h,p⟩ := Trace.locate d trivial gt
  have sp : Spill (callT (t (Block.zeros n e)),w) := ⟨n,rfl⟩
  have u := h.mono
  have b : total (callT (t (Block.zeros n e)),w) = total (callT x,[]) := by
    by_cases r : total (callT x,[I]) ≤ total (callT (t (Block.zeros n e)),w)
    · have eq := sep sp p r
      cases eq
      exact (Dependency.cycle (Trace.path d) (by decide) (.marker _)).elim
    · simp only [total,List.length_cons,List.length_nil] at *
      omega
  cases p with
  | same =>
    simp only [total,List.length_cons,List.length_nil] at b
    exfalso; omega
  | more f t =>
    cases f
    have r := (init n w).join t
    refine ⟨n,w,readAt (r.join (h.append [I])) (r.blank.mpr (d.blank _)),r,?_⟩
    simp only [wrap,total,mass,width,width_zero,length_put,List.length_cons,List.length_nil] at b ⊢
    omega

theorem rotate (d : Spins x) :
    ∃ n w, wave (wrap n w) ∧ (wrap n w).length = width x := by
  obtain ⟨n,w,g,_,h⟩ := rotateTrace d
  exact ⟨n,w,g,h⟩

open Double.Seven

theorem mask_equal (t : w.length=p.length) (h : mask w=mask p) : w=p := by
  induction w generalizing p with
  | nil => cases p <;> first | rfl | contradiction
  | cons j w ih =>
    cases p with
    | nil => contradiction
    | cons k p =>
      have d := Nat.succ.inj t
      rcases bit j with rfl|rfl <;> rcases bit k with rfl|rfl <;>
        simp only [mo,mi,Double.Seven.start] at h <;> first | exfalso; omega | rw [ih d (by omega)]

theorem mask_app (w p : Word) :
    mask (w++p) = mask w + 2^w.length*mask p := by
  induction w with
  | nil => simp [mask,Sister.flip]
  | cons j w ih =>
    rcases bit j with rfl|rfl <;>
      simp only [List.cons_append,mo,mi,Double.Seven.start,ih,List.length_cons,Nat.pow_succ,
        Nat.mul_right_comm (2^w.length) 2 (mask p)] <;> omega

theorem wave_value (w : Word) : mask (I :: (w ++ [I])) = Double.Seven.start w := by
  rw [mi,Double.Seven.start,Double.Seven.start,mask_app,show mask [I]=0 by rfl,Nat.mul_zero,Nat.add_zero]

theorem wave_iff (w : Word) : wave w ↔ 0 < Double.Seven.start w ∧ Double.Seven.B (Double.Seven.start w) = Double.Seven.start w := by
  constructor
  · intro p
    have d := returned p
    rw [wave_value] at d
    exact ⟨by omega,d.1⟩
  · rintro ⟨p,h⟩
    cases t : Space.probe w 0 with
    | none => have := (no_return w).mpr t; exfalso; omega
    | some y =>
      have a : mask y = mask (I :: (w ++ [I])) := (returned t).1.symm.trans
        (h.trans (wave_value _).symm)
      have b : y.length = (I :: (w ++ [I])).length := by
        rw [Space.probe,put,List.append_nil] at t
        have := Space.prefix_cost _ t
        simp only [List.length_cons,List.length_append,List.length_nil]; omega
      rw [wave,t,mask_equal b a]

theorem fromSpin (d : Spins x) :
    ∃ w, 0 < Double.Seven.start w ∧ Double.Seven.B (Double.Seven.start w)=Double.Seven.start w ∧ w.length=width x := by
  obtain ⟨n,w,p,f⟩ := rotate d
  exact ⟨_,((wave_iff _).mp p).1,((wave_iff _).mp p).2,f⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel
