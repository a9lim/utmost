import Decidability.M4N2.Gliders.T19M7.Trits.TriBoundary

/-!
# Exact restart count on every finite M7 data return

The extra weighted length of the returned trit string counts how many
times M7 restarts at a fresh left edge before its final right sweep.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Budget

open Utmost W Result Joint Suffix Cross Tiles.Golden.TriPos

variable {x a : W} {v u : Tri.Result} {w s y z l p : Word}
  {m n j k : Nat}

theorem growth (x : W) : width x+1 ≤ width (push x) := by
  induction x <;> simp only [push,jump,width] at * <;> omega

theorem turn_score (d : v ≠ hit) : score (turn v) = score v+1 := by
  cases v <;> simp only [turn,score,width] at * <;> first | contradiction | rfl

theorem call_score (g : PCall x v) (d : v ≠ hit) : width x+1 ≤ score v := by
  induction g with
  | endWord | zeroEnd | oneEnd => contradiction
  | marker x =>
    have := growth x
    simp only [score,width]
    omega
  | @zeroMore x a g ih =>
    have := ih (by simp)
    have := growth a
    have := growth (push a)
    simp only [score,width] at *
    omega
  | @zeroExit x a v g p ih ih' =>
    have := ih (by simp)
    have := ih' d
    simp only [score,width] at *
    omega
  | @oneMore x a v g p ih ih' =>
    have h : v ≠ hit := by rintro rfl; exact d rfl
    have := ih (by simp)
    have := ih' h
    rw [turn_score h]
    simp only [score,width] at *
    omega
  | @oneExit x a g ih =>
    have := ih (by simp)
    have := growth a
    simp only [score,width] at *
    omega

theorem tick_score (g : Tick push v u) (d : u ≠ hit) : score v+1 ≤ score u := by
  cases g with
  | stay => contradiction
  | skip x => exact growth x
  | @work x a g =>
    have h : a ≠ hit := by rintro rfl; exact d rfl
    rw [turn_score h]
    exact Nat.succ_le_succ (call_score g h)

theorem run_score (g : Suffix.Run push u w v) (d : v ≠ hit) :
    score u+w.length ≤ score v := by
  induction g with
  | nil => exact Nat.le_refl _
  | zero a g ih =>
    have := ih d
    have := tick_score a (g.start d)
    simp only [List.length_cons]; omega
  | @one u _ _ g ih =>
    have := ih d
    have := g.start d
    have h := turn_score (v := u) (by intro h; rw [h] at this; exact this rfl)
    simp only [List.length_cons]; omega

theorem zero_hit (n : Nat) : PCall (Block.zeros n e) hit := by
  induction n with
  | zero => exact .endWord
  | succ n ih => exact .zeroEnd ih

theorem width_zero (n : Nat) (x : W) :
    width (Block.zeros n x) = width x + 2*n := by
  induction n <;> simp only [Block.zeros,width,Nat.mul_succ, *] <;> omega

theorem width_one (n : Nat) (x : W) :
    width (Block.ones n x) = width x + 2*n := by
  induction n <;> simp only [Block.ones,width,Nat.mul_succ, *] <;> omega

theorem width_first (n : Nat) : width (push (Block.zeros n e)) = 2*n + 2 := by
  unfold push
  rw [Block.early,width_one]
  change 2 + 2*n = _
  omega

abbrev Full (w : Word) (v : Tri.Result) := Start (i e) e w v

def initialScore (w : Word) := w.length + if O ∈ w then 2 else 1

theorem contains (n : Nat) (w : Word) :
    O ∈ put I n w ↔ O ∈ w := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [put,List.mem_cons,show O ≠ I by decide,false_or,ih]

theorem lower (g : Full w v) (d : v ≠ hit) : initialScore w ≤ score v := by
  unfold initialScore
  rcases leading w with ⟨i,rfl⟩|⟨i,u,rfl⟩
  · have t := run_score g d
    rw [if_neg (by rw [contains]; simp)]
    change 1 + _ ≤ _ at t
    omega
  · rw [if_pos (by rw [contains]; simp),length_put,List.length_cons]
    rcases natCases i with ⟨n,rfl⟩|⟨n,rfl⟩
    · have h := (Cross.turns n).mp g
      have a : Start (i e) (Block.zeros n e) (O :: u) hit :=
        .zero (.work (zero_hit n)) (Engine.stopped _ _)
      exact (d (Suffix.Run.det h a)).elim
    · have h := Cross.onD.mp ((Cross.turn_odd n).mp g)
      have t := run_score h d
      change width (push (Block.zeros (n+1) e)) + u.length ≤ score v at t
      rw [width_first] at t
      omega

theorem asc_width (n : Nat) : width (asc (i e) n e) ≤ n+1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [show n+1 = 1+n by omega,asc_add]
    change width (asc (i e) n (i e)) ≤ _
    rcases natCases n with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [Block.even_on_i,width,width_zero,width]; omega
    · rw [asc,Block.even_on_i,jump,width,width_zero,width]; omega

theorem on_failure (p : Space.probe w 0 = none) :
    ∃ v, Full w v ∧ v ≠ hit ∧ score v ≤ w.length+2 := by
  obtain ⟨v,g⟩ := run_total (exit e) w
  have d : v ≠ hit := by
    rintro rfl
    obtain ⟨y,h⟩ := Cross.need (b := e) (x := e) g
    rw [p] at h; contradiction
  obtain ⟨k,s,a⟩ := run_extend g d
  change 1+w.length = score v + k at s
  refine ⟨_,a (i e) e,?_,?_⟩
  · cases v <;> simp only [add] at * <;> simp_all
  · have t := asc_width k
    cases v <;> simp only [score,add,width_cat] at * <;> omega

theorem unused (g : Suffix.Run push u w v) (d : v ≠ hit) (n : O ∉ w) :
    score v = score u+w.length := by
  induction g with
  | nil => rfl
  | zero => exact (n (by simp)).elim
  | @one u _ w g ih =>
    have e := g.start d
    have h := turn_score (v := u) (by intro h; rw [h] at e; exact e rfl)
    rw [ih d (fun m => n (List.mem_cons_of_mem _ m)),h,List.length_cons]
    omega

theorem final_score (h : Space.probe w 0 = none) (g : Full w v) (d : v ≠ hit) :
    score v = initialScore w := by
  obtain ⟨_,p,_,u⟩ := on_failure h
  cases Suffix.Run.det p g
  have := lower g d
  by_cases a : O ∈ w
  · rw [initialScore,if_pos a] at *
    omega
  · rw [initialScore,if_neg a,unused g d a]
    change 1 + w.length = _
    omega

theorem restart (h : Space.probe w 0 = some (I :: s)) : Full w v ↔ Full s v := by
  obtain ⟨k,y,t⟩ := (Cross.action h).1
  cases k with
  | zero => simp [put,O,I] at t
  | succ k =>
    rw [put] at t
    cases t
    unfold Full
    rw [Cross.remainder (k := k+1) h,Cross.lift_one]
    rw [show k+1 = 1+k by omega,asc_add]
    rfl

theorem has_zero (h : Space.probe w 0 = some y) : O ∈ w := by
  rcases leading w with ⟨i,rfl⟩ | ⟨i,u,rfl⟩
  · rw [Space.probe,put,List.append_nil] at h
    cases n : List.length (put I i []) with
    | zero => rw [n,Control.prefixJ] at h; contradiction
    | succ j => rw [n,Control.prefixJ,Sister.allzero] at h; contradiction
  · rw [contains]; simp

theorem restart_score (h : Space.probe w 0 = some (I :: s)) :
    initialScore s = initialScore w + 1 := by
  have a : O ∈ s := by
    obtain ⟨k,y,t⟩ := (Cross.action h).1
    cases k with
    | zero => simp [put,O,I] at t
    | succ k =>
      rw [put] at t
      cases t; rw [contains]; simp
  rw [initialScore,initialScore,if_pos a,if_pos (has_zero h),Sister.grows h]

theorem finish (h : Space.probe w 0 = some (O :: s)) : Full w hit := by
  obtain ⟨k,y,t⟩ := (Cross.action h).1
  cases k with
  | succ k => simp [put,O,I] at t
  | zero =>
    cases t
    exact (Cross.remainder (k := 0) h).mpr ⟨_,.endWord,Engine.stopped _ _⟩

inductive Sweeps : Word → Nat → Prop where
 | out {w : Word} : Space.probe w 0 = none → Sweeps w 0
 | next {w s : Word} {n : Nat} :
     Space.probe w 0 = some (I :: s) → Sweeps s n → Sweeps w (n+1)

theorem exact (g : Full w v) (d : v ≠ hit) (h : score v = initialScore w + n) :
    Sweeps w n := by
  induction n generalizing w with
  | zero =>
    cases a : Space.probe w 0 with
    | none => exact .out a
    | some z =>
      cases z with
      | nil =>
        obtain ⟨k,y,t⟩ := (Cross.action a).1
        cases k <;> cases t
      | cons j u =>
        rcases bit j with rfl|rfl
        · exact (d (Suffix.Run.det g (finish a))).elim
        · have := lower ((restart a).mp g) d
          rw [restart_score a] at this
          exfalso; omega
  | succ n ih =>
    cases a : Space.probe w 0 with
    | none =>
      have := final_score a g d
      exfalso; omega
    | some z =>
      cases z with
      | nil =>
        obtain ⟨k,y,t⟩ := (Cross.action a).1
        cases k <;> cases t
      | cons j u =>
        rcases bit j with rfl|rfl
        · exact (d (Suffix.Run.det g (finish a))).elim
        · apply Sweeps.next a
          apply ih ((restart a).mp g)
          rw [restart_score a]; omega

theorem count (w : Word) (n : Nat) :
    Sweeps w n ↔ ∃ v, Full w v ∧ v ≠ hit ∧ score v = initialScore w + n := by
  constructor
  · intro h
    induction h with
    | out p =>
      obtain ⟨v,g,d,_⟩ := on_failure p
      exact ⟨_,g,d,final_score p g d⟩
    | next h _ ih =>
      obtain ⟨v,g,d,f⟩ := ih
      exact ⟨_,(restart h).mpr g,d,by rw [restart_score h] at f; omega⟩
  · rintro ⟨v,g,d,f⟩; exact exact g d f

theorem sweep_of_result (g : Full w v) (d : v ≠ hit) :
    Sweeps w (score v - initialScore w) := by
  have := lower g d
  exact exact g d (by omega)

theorem front (h : Sweeps w n) :
    ∃ x, Reaches Sister.machine (Sister.site w) (CDScan.scan [] x) := by
  induction h with
  | out g =>
    obtain ⟨x,n,s⟩ := Sister.failure g [I]
    exact ⟨x,n+1,s⟩
  | next h _ ih =>
    obtain ⟨x,g⟩ := ih
    exact ⟨x,(Sister.motion h).trans g⟩

theorem physical (h : Sweeps w n) :
    ∃ x, Reaches Sister.M (.running 0 (Sister.input w)) (CDScan.scan [] x) := by
  rw [Sister.machine_eq]
  obtain ⟨x,g⟩ := front h
  exact ⟨x,(Sister.begin w).trans g⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Budget
