import Upstream.Parity.Scan

/-!
# Executing a plan

The interface between instructions hides all spare counts. A complete
scan preserves the starting phase for the next instruction.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity.Board

variable [fmt : Mode]

open List UTMs Utmost
open UTMs.Binary13 (Cell Face Rule plain Plan Job)
open UTMs.Binary13.Plan (Role Pulse Storage values)
open UTMs.Binary14.Parity (scan)

variable {σ α : Type} {P : Plan σ α} (D : Kit P)

def state (p : Bool) (s : σ) (bs : List Bool) (xs : Storage α) :=
  Ready D p (row D.r s bs xs)

def Runs (s : σ) (bs : List Bool) (xs : List α) (t : σ) (cs : List Bool) (ys : List α) :=
  ∀ p us, values us = xs → ∃ vs, values vs = ys ∧
    Opt.Reaches₁ tick (state D p s bs us) (state D p t cs vs)

def Stops (s : σ) (bs : List Bool) (xs : List α) :=
  ∀ p us, values us = xs → Opt.Halts tick (state D p s bs us)

namespace Runs

variable {D} {s t v : σ} {bs cs ds : List Bool} {xs ys zs : List α}

theorem trans (h : Runs D s bs xs t cs ys) (g : Runs D t cs ys v ds zs) :
    Runs D s bs xs v ds zs := by
  intro p us hu
  obtain ⟨ws,hw,h₁⟩ := h p us hu
  obtain ⟨ls,hl,h₂⟩ := g p ws hw
  exact ⟨ls,hl,h₁.trans h₂⟩

theorem of_four (h : ∀ us, values us = xs → ∃ vs b, values vs = ys ∧
    Four D b false b idle idle (row D.r s bs us) (row D.r t cs vs)) : Runs D s bs xs t cs ys := by
  intro p us hu
  obtain ⟨vs,b,hv,hr⟩ := h us hu
  exact ⟨vs,hv,hr.complete (row_ne _ _ _ _) (row_ne _ _ _ _) p⟩

end Runs

theorem waiting (bs : List Bool) (t i : Bool) {a : Wires (Pulse σ α)}
    (h : ∀ b p, rule P (temp b) p a.1 = plain (temp b))
    (g : ∀ b p, rule P (temp b) p a.2 = plain (temp b)) :
    Four D t i i a a (buffer bs) (buffer bs) := by
  induction bs with
  | nil => exact Four.nil
  | cons b bs ih =>
    exact (Four.same (temp b) (fun _ => rfl) (h b) (g b)).append ih

theorem execute {s : σ} (ho : P.order s = .scan) (bs : List Bool) (xs : List α) :
    let v := scan (P.signal s) false xs
    Runs D s bs xs (P.next s v.1) bs (v.2.map (P.result s v.1)) := by
  apply Runs.of_four
  intro us hu
  subst xs
  let t := (scan (P.signal s) false (values us)).1
  obtain ⟨vs,hv,h⟩ := scan_rack D ho us false t
  have hg := point D ho .gate false t
  have hb : Four D t false false idle idle (train D.r) (train D.r) :=
    (Four.same .blank (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).many _
  have hw := waiting D bs t false (a := idle) (fun _ _ => rfl) (fun _ _ => rfl)
  have he := point D ho .endcap false t
  have ht := point D ho .tail t t
  exact ⟨vs,t,hv,(((((hg.append hb).append hw).append he).append h).append ht)⟩

end Upstream.Parity.Board
