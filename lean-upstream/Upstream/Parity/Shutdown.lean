import Upstream.Parity.Execute

/-!
# Halting the row

The gate and tail open and close a single stop signal. It reaches all
unlabelled packets, including spares. Endpoints also enter the stop
stage, leaving only drains after the second pass.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity.Board

variable [fmt : Mode]

open List UTMs Utmost
open UTMs.Binary13 (Cell Face Rule plain Plan Job)
open UTMs.Binary13.Plan (Role Pulse Storage values)

variable {σ α : Type} {P : Plan σ α} (D : Kit P)

def Cleanup (xs : Line σ α) := ∃ ys : Line σ α, ∀ p,
  Pass D p none xs none ys ∧
  Pass D p (some .stop) ys (some .stop) (replicate xs.length .drain)

namespace Cleanup

variable {D} {x y : Line σ α}

theorem nil : Cleanup D [] := ⟨[],fun _ => ⟨.nil,.nil⟩⟩

theorem append (h : Cleanup D x) (g : Cleanup D y) : Cleanup D (x ++ y) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  refine ⟨u ++ v,fun p => ⟨(hu _).1.append (hv _).1,?_⟩⟩
  rw [length_append,replicate_add]
  exact (hu _).2.append (hv _).2

theorem many {x : Tile σ α} (h : Cleanup D [x]) (k : ℕ) : Cleanup D (replicate k x) := by
  induction k with
  | zero => exact nil
  | succ k ih =>
    rw [replicate_succ]
    exact h.append ih

theorem basic (x : Point σ α) (h : ∀ p, rule P x p none = plain x)
    (g : ∀ p, rule P x p (some .stop) = .drain) : Cleanup D [plain x] := by
  refine ⟨[plain x],fun p => ⟨?_,?_⟩⟩
  · simpa only [h] using Pass.plain (D := D) (p := p) (i := none) x
  · rw [length_cons,length_nil,replicate_one,← g p]
    exact .plain _

theorem blanks (n : ℕ) : Cleanup D (train n) :=
  (basic .blank (fun _ => rfl) (fun _ => rfl)).many n

theorem temps (bs : List Bool) : Cleanup D (buffer bs) := by
  induction bs with
  | nil => exact nil
  | cons b bs ih =>
    exact (basic (temp b) (fun _ => rfl) (fun _ => rfl)).append ih

theorem label {s : σ} (ho : P.order s = .halt) (l : Role α)
    (h : finish l = (plain (face .stop l) : Tile σ α)) : Cleanup D [put s l] := by
  refine ⟨[plain (face .stop l)],fun p => ⟨?_,.plain (face .stop l)⟩⟩
  have he : rule P (face (.ready s) l) p none = plain (face .stop l) := by
    rw [face,rule,control,ho]; exact h
  rw [← he]
  exact .plain _

theorem records {s : σ} (ho : P.order s = .halt) (xs : Storage α) :
    Cleanup D (rack D.r s xs) := by
  induction xs with
  | nil => exact nil
  | cons x xs ih =>
    have hp : Cleanup D (spares x.2) :=
      (basic .pad (fun _ => rfl) (fun _ => rfl)).many _
    exact ((((label ho (.left x.1) rfl).append (blanks D.r)).append hp).append
      (label ho (.right x.1) rfl)).append ih

end Cleanup

theorem stop {s : σ} (ho : P.order s = .halt) (bs : List Bool) (xs : List α) :
    Stops D s bs xs := by
  intro p vs _
  let mid : Line σ α := train D.r ++ buffer bs ++ [put s .endcap] ++ rack D.r s vs
  have hm : Cleanup D mid := (((Cleanup.blanks D.r).append (Cleanup.temps bs)).append
    (Cleanup.label ho .endcap rfl)).append (Cleanup.records ho vs)
  obtain ⟨ws,hw⟩ := hm
  let a : Tile σ α := finish .gate
  let b : Tile σ α := finish .tail
  have hs (q : Bool) (l : Role α) : Pass D q none [put s l] none [finish l] := by
    have h := Pass.plain (D := D) (p := q) (i := none) (face (.ready s) l)
    rw [face,rule,control,ho] at h
    exact h
  have hv : Pass D p none (row D.r s bs vs) none ([a] ++ ws ++ [b]) := by
    have h := ((hs p .gate).append (hw _).1).append (hs _ .tail)
    simpa only [row,mid,append_assoc] using h
  have h₁ := hv.run (row_ne _ _ _ _)
  have hg (q : Bool) : Pass D q none [a] (some .stop) [.drain] := .link (face .stop .gate)
  have ht (q : Bool) : Pass D q (some .stop) [b] none [.drain] := .link (face .stop .tail)
  have h₂ := (((hg (advanceBy p ([a] ++ ws ++ [b]).length)).append (hw _).2).append
    (ht _)).run (by simp)
  have hh : [.drain] ++ replicate mid.length .drain ++ [.drain] =
      (replicate (1+mid.length+1) .drain : Line σ α) := by rw [replicate_add,replicate_add]; rfl
  rw [hh,Ready,Ready,D.write_rep] at h₂
  exact Opt.halts_of_reaches (h₁.trans h₂).to_reaches (D.stop _ _)

end Upstream.Parity.Board
