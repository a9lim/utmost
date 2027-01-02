import Decidability.M4N2.Gliders.T19M7.Tiles.T19GoldRays

/-!
# T19 as an orbit of a total rewrite on a ternary alphabet

The three letters are written O, I and T in explanations. The H
interpreter returns a halt, a continuing word, or an exit word.
A single rewrite costs at most one extra unit of weighted length.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri

open Utmost

inductive W where
  | e
  | o (x : W)
  | i (x : W)
  | t (x : W)
  deriving DecidableEq, Repr
open W

inductive Result where
  | hit
  | nextW (x : W)
  | exit (x : W)
  deriving DecidableEq, Repr
open Result

def width : W → Nat
 | e => 0
 | o x | i x => width x + 2
 | t x => width x + 3

def rank (w : W) := 2*width w + match w with
 | o _ => 1
 | _ => 0

def jump (base : W) : W → W
 | e => base
 | o x => i (jump base x)
 | i x => t x
 | t x => i (o x)

abbrev shift := jump e

def turn : Result → Result
 | hit => hit
 | nextW x => exit x
 | exit x => nextW (o x)

inductive EvalT (act : W → W) : W → Result → Prop where
 | endWord : EvalT act e hit
 | marker (x : W) : EvalT act (t x) (nextW (t (act x)))
 | zeroEnd {x : W} : EvalT act x hit → EvalT act (o x) hit
 | zeroMore {x u : W} : EvalT act x (nextW u) → EvalT act (o x) (nextW (act (act u)))
 | zeroExit {x u : W} {v : Result} : EvalT act x (exit u) → EvalT act (i u) v → EvalT act (o x) v
 | oneEnd {x : W} : EvalT act x hit → EvalT act (i x) hit
 | oneMore {x u : W} {v : Result} : EvalT act x (nextW u) → EvalT act u v → EvalT act (i x) (turn v)
 | oneExit {x u : W} : EvalT act x (exit u) → EvalT act (i x) (nextW (i (act u)))

abbrev H := EvalT shift

variable {x y u w : W} {v z : Result} {n k : Nat}

theorem shift_bound (w : W) : width (shift w) ≤ width w+1 := by
  induction w <;> simp only [shift,jump,width] at * <;> omega

def Fits (x : W) : Result → Prop
 | hit => True
 | nextW w => width w ≤ width x+1
 | exit w => width w ≤ width x

theorem H.fits (h : H x v) : Fits x v := by
  induction h with
  | endWord | zeroEnd | oneEnd => trivial
  | marker x =>
    simp only [Fits,width]
    have := shift_bound x
    omega
  | @zeroMore x u _ g =>
    have := shift_bound u
    have := shift_bound (shift u)
    simp only [Fits,width] at g ⊢
    omega
  | @zeroExit x u v _ _ a b =>
    cases v <;> simp only [Fits,width] at a b ⊢ <;> first | trivial | omega
  | @oneMore x u v _ _ a b =>
    cases v <;> simp only [Fits,width,turn] at a b ⊢ <;> first | trivial | omega
  | @oneExit x u _ g =>
    have := shift_bound u
    simp only [Fits,width] at g ⊢
    omega

theorem ranks (x : W) : 2*width x ≤ rank x ∧ rank x ≤ 2*width x+1 := by
  cases x <;> simp only [rank] <;> constructor <;> omega

theorem ltO (x : W) : rank x < rank (o x) := by
  have := ranks x
  change rank x < 2*(width x+2)+1
  omega

theorem ltI (x : W) : rank x < rank (i x) := by
  have := ranks x
  change rank x < 2*(width x+2)+0
  omega

theorem lowerO (h : H x (exit u)) : rank (i u) < rank (o x) := by
  have t := h.fits
  simp only [Fits,rank,width] at t ⊢
  omega

theorem lowerI (h : H x (nextW u)) : rank u < rank (i x) := by
  have t := h.fits
  have := ranks u
  change width u ≤ width x+1 at t
  change rank u < 2*(width x+2)+0
  omega

def solve (w : W) : {v : Result // H w v} :=
  match w with
  | e => ⟨hit,.endWord⟩
  | t x => ⟨_,.marker x⟩
  | o x =>
    match solve x with
    | ⟨hit,h⟩ => ⟨hit,.zeroEnd h⟩
    | ⟨nextW u,h⟩ => ⟨_,.zeroMore h⟩
    | ⟨exit u,h⟩ =>
      let y := solve (i u)
      ⟨_,.zeroExit h y.property⟩
  | i x =>
    match solve x with
    | ⟨hit,h⟩ => ⟨hit,.oneEnd h⟩
    | ⟨nextW u,h⟩ =>
      let y := solve u
      ⟨_,.oneMore h y.property⟩
    | ⟨exit u,h⟩ => ⟨_,.oneExit h⟩
termination_by rank w
decreasing_by
  all_goals first | exact ltO _ | exact ltI _ | apply lowerO; assumption | apply lowerI; assumption

def play (w : W) := (solve w).val

theorem correct (w : W) : H w (play w) := (solve w).property

theorem answer_bound (w : W) : Fits w (play w) := (correct w).fits

theorem EvalT.unique {act : W → W} (g : EvalT act x v) : ∀ {z}, EvalT act x z → v = z := by
  induction g with
  | endWord | marker => intro _ h; cases h; rfl
  | zeroEnd _ ih =>
    intro _ h
    cases h with
    | zeroEnd => rfl
    | zeroMore t | zeroExit t => cases ih t
  | oneEnd _ ih =>
    intro _ h
    cases h with
    | oneEnd => rfl
    | oneMore t | oneExit t => cases ih t
  | zeroMore _ ih =>
    intro _ h
    cases h with
    | zeroMore t => cases ih t; rfl
    | zeroEnd t | zeroExit t => cases ih t
  | oneExit _ ih =>
    intro _ h
    cases h with
    | oneExit t => cases ih t; rfl
    | oneEnd t | oneMore t => cases ih t
  | zeroExit _ _ ih ih' =>
    intro _ h
    cases h with
    | zeroEnd t | zeroMore t => cases ih t
    | zeroExit t s => cases ih t; exact ih' s
  | oneMore _ _ ih ih' =>
    intro _ h
    cases h with
    | oneEnd t | oneExit t => cases ih t
    | oneMore t s => cases ih t; exact congrArg turn (ih' s)

open Rays Tiles.Golden
def value : W → Nat
 | e => 0
 | o x => lo (value x)
 | i x => hi (value x)
 | t x => lock (value x)

def number : Result → Nat
 | hit => 0
 | nextW x => flat (value x)
 | exit x => Rays.core (value x)

theorem shift_value (w : W) : value (shift w) = q (value w) := by
  induction w with
  | e => exact q_zero.symm
  | o x ih => simp only [shift,jump,value,ih,qlo]
  | i x => exact (qhi _).symm
  | t x => exact (qlock _).symm

theorem turn_num (v : Result) : number (turn v) = phi (number v) := by
  cases v with
  | hit => exact phi_zero.symm
  | nextW x => exact (sides _).1.symm
  | exit x => exact (sides _).2.symm

theorem H.num (g : H x v) : f (Rays.core (value x)) = number v := by
  induction g with
  | endWord => exact f_zero
  | marker x => rw [value,f_lock,number,value,shift_value]
  | zeroEnd _ ih => rw [value,f_lo,ih,number,zero_G,zero_G]
  | zeroMore _ ih =>
    rw [value,f_lo,ih,number,onward,onward,number,shift_value,shift_value]
  | zeroExit _ _ ih ih' =>
    rw [value,f_lo,ih,number]
    rw [value,f_hi] at ih'; exact ih'
  | oneEnd _ ih => rw [value,f_hi,G,G,ih,number,phi_zero,stop (by decide),phi_zero]
  | oneMore _ _ ih ih' =>
    rw [value,f_hi,turn_num,G,G,ih,number,(sides _).1,ih']
  | oneExit _ ih =>
    rw [value,f_hi,G,G,ih,number,number,(sides _).2]
    change G (flat _) = flat (value _)
    rw [onward,qlo,value,shift_value]

inductive Accept : W → Prop where
 | done {x : W} : H x hit → Accept x
 | step {x y : W} : H x (nextW y) → Accept y → Accept x

theorem to_hits (h : Accept x) : Hits (Rays.core (value x)) := by
  induction h with
  | done h => rw [hit_iff,G,h.num,number,phi_zero]; exact reached
  | step h _ ih => rw [hit_iff,G,h.num,number,(sides _).1]; exact ih

theorem iff_hits (x : W) : Accept x ↔ Hits (Rays.core (value x)) := by
  refine ⟨to_hits,?_⟩
  rintro ⟨k,h⟩
  induction k generalizing x with
  | zero =>
    change Rays.core (value x) = 0 at h
    have := coreHi (value x)
    exact (Nat.not_lt_of_ge (show Rays.core (value x) ≤ 2 by omega) this).elim
  | succ k ih =>
    obtain ⟨v,p⟩ := solve x
    rw [path,G,p.num] at h
    cases v with
    | hit => exact .done p
    | nextW w => rw [number,(sides _).1] at h; exact .step p (ih w h)
    | exit w =>
      rw [number,(sides _).2] at h
      exact (no_flat _ ⟨k,h⟩).elim

theorem onto (n : Nat) : ∃ w, value w = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases cases3 n with rfl|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
    · exact ⟨e,rfl⟩
    · obtain ⟨w,rfl⟩ := ih k (lo_more _)
      exact ⟨o w,rfl⟩
    · obtain ⟨w,rfl⟩ := ih k (hi_more _)
      exact ⟨i w,rfl⟩
    · obtain ⟨w,rfl⟩ := ih k (lock_more _)
      exact ⟨t w,rfl⟩

def isB (n : Nat) : Bool := decide (Z (n+1) = Z n+1)
def unB (n : Nat) := 2*n-phi n-1
def unA (n : Nat) := phi n-n

theorem isB_A (n : Nat) : isB (Tiles.Golden.A n) = false := by simp [isB,step_A]
theorem isB_B (n : Nat) : isB (Tiles.Golden.B n) = true := by simp [isB,step_B]
theorem unB_B (n : Nat) : unB (Tiles.Golden.B n) = n := by
  have g := phi_B n; rw [AB] at g
  unfold Tiles.Golden.B at g
  unfold unB Tiles.Golden.B; omega
theorem unA_A (n : Nat) : unA (Tiles.Golden.A n) = n := by
  have g := phi_A n; unfold Tiles.Golden.B at g
  unfold unA; omega

def recover : Nat → Nat → W
 | 0, _ => e
 | k+1, n =>
    if n = 0 then e
    else if isB n then i (recover k (unB n))
    else if isB (n+1) then o (recover k (unB (n+1)))
    else t (recover k (unB (unA n + 1)))

theorem recover_ok (w : W) : ∀ k, value w ≤ k → recover k (value w) = w := by
  induction w with
  | e => intro k _; cases k <;> rfl
  | o w ih =>
    intro k h
    have d := lo_more (value w)
    rw [value] at h
    cases k with
    | zero => omega
    | succ k =>
      have a : isB (lo (value w)) = false := by rw [← AQ,isB_A]
      rw [value,recover,if_neg (by omega),a,if_neg (by decide : false ≠ true),onelo,
        isB_B,if_pos rfl,unB_B,ih k (by omega)]
  | i w ih =>
    intro k h
    have d := hi_more (value w)
    rw [value] at h
    cases k with
    | zero => omega
    | succ k =>
      rw [value,recover,if_neg (by omega),hi,isB_B,if_pos rfl,unB_B,ih k (by omega)]
  | t w ih =>
    intro k h
    have d := lock_more (value w)
    rw [value] at h
    cases k with
    | zero => omega
    | succ k =>
      have a : isB (lock (value w)+1) = false := by rw [lock,oneq,isB_A]
      rw [value,recover,if_neg (by omega),a,← AL,isB_A,if_neg (by decide : false ≠ true),
        if_neg (by decide : false ≠ true),unA_A,onelo,unB_B,ih k (by omega)]

def unpack (n : Nat) := recover n n

theorem read_back (w : W) : unpack (value w) = w := recover_ok w _ (Nat.le_refl _)
theorem unpack_ok (n : Nat) : value (unpack n) = n := by
  obtain ⟨w,rfl⟩ := onto n
  rw [read_back]

def Oracle (test : W → Bool) := ∀ w, test w = true ↔ Accept w
def ask (test : W → Bool) (n : Nat) : Bool :=
  if f n = 0 then true else
  if isB (f n-1) then test (unpack (unB (f n-1))) else false

theorem orbit_test {test} (p : Oracle test) : Neg.Oracle (ask test) := by
  intro n
  rw [hit_iff,G,ask]
  rcases f_bound n with h|⟨h,_⟩
  · rw [if_pos h,h,phi_zero]; exact iff_of_true rfl reached
  rw [if_neg (by omega : f n ≠ 0)]
  have l : f n = (f n-1)+1 := by omega
  rw [show phi (f n) = Tiles.Golden.A (f n-1) by rw [← phi_next,← l]]
  rcases partition (show 0 < f n-1 by omega) with ⟨j,e⟩ | ⟨j,e⟩
  · rw [e,isB_A,if_neg (by decide : false ≠ true)]
    exact iff_of_false (by decide) (no_flat j)
  · rw [e,isB_B,if_pos rfl,unB_B,p,iff_hits,unpack_ok]; rfl

theorem decided {test} (p : Oracle test) :
    MachineDecidedBy Live.T19Machine (Live.decider (checks (orbit_test p))) :=
  Neg.decided (orbit_test p)

theorem of_decided {d} (p : MachineDecidedBy Live.T19Machine d) :
    Oracle (fun w => reduceOrbit (Live.fromMachine d) (Rays.core (value w))) :=
  fun w => (oracle_of_decided p _).trans (iff_hits w).symm

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri
