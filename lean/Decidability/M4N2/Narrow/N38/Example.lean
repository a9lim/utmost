import Decidability.M4N2.Narrow.N38.Exact

/-!
# Twelve paired returns before halting

The example has 23 cells to the right of the initial blank. The
first pair reaches a normal word, with eleven further pairs left.
-/

namespace Decidability.M4N2.Narrow.N38

open Decidability.M4N2.BDScan Variant Tag Utmost

def check (n : Nat) (w : Word) : Option {e : Tag × Word // Eval swap w e.1 e.2} := by
  match n, w with
  | 0, _ | _, [] => exact none
  | k+1, i :: x =>
    if h : i = O then
      subst i
      match x with
      | [] => exact none
      | j :: x =>
        if p : j = O then
          subst j
          exact do
            let e ← check k x
            match e with
            | ⟨(d,y),g⟩ => return ⟨(b,J y),.pair g⟩
            | ⟨(b,y),g⟩ =>
              let ⟨(r,z),f⟩ ← check k y
              return ⟨(alter swap r,O :: z),.nested g f⟩
        else
          have := (bit j).resolve_left p
          subst j
          exact some ⟨(b,H x),.hit⟩
    else
      have := (bit i).resolve_left h
      subst i
      exact some ⟨(b,P x),.one⟩

inductive Chain : Nat → Word → Prop where
  | done {x y} : Eval swap x d y → Chain 0 x
  | more {x y n} : Next swap y x → Chain n y → Chain (n+1) x

def verify (n : Nat) (w : Word) : Option (PLift (Chain n w)) := by
  match n with
  | 0 => exact do
    let e ← check w.length w
    match e with
    | ⟨(b,_),_⟩ => none
    | ⟨(d,y),g⟩ => return ⟨.done g⟩
  | k+1 =>
    if p : glide swap w = false then
      exact do
        let e ← check w.length w
        match e with
        | ⟨(d,_),_⟩ => none
        | ⟨(b,y),g⟩ =>
          let ⟨r⟩ ← verify k y
          return ⟨.more ⟨p,g⟩ r⟩
    else exact none

inductive Pairs : Nat → Digits → Prop where
  | done {x y} : Eval swap (enc x) d y → Pairs 0 x
  | more {x y n} : Step y x → Pairs n y → Pairs (n+1) x

theorem pairs (n x) (h : Chain (2*n) (enc x)) : Pairs n x := by
  induction n generalizing x with
  | zero =>
    cases h with
    | done g => exact .done g
  | succ n ih =>
    rw [Nat.mul_succ] at h
    cases h with
    | more f h =>
      cases h with
      | more g h =>
        obtain ⟨y,e,p⟩ := read_of (paired.mpr ⟨_,f.2,g.2⟩) rfl
        exact .more ⟨f.1,p⟩ (ih y (e.symm ▸ h))

def witness : Digits :=
  [.a,.c,.b,.c,.c,.a,.b,.c,.a,.b,.b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem twentyFour : Chain 24 (enc witness) :=
  ((verify 24 (enc witness)).get (by decide +kernel)).down

theorem twelve : Pairs 12 witness := pairs 12 _ twentyFour

theorem eleven_normal : ∃ y, Normal y ∧ Pairs 11 y := by
  cases twelve with
  | more h t => exact ⟨_,normal h.2,t⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem time :
    (run (machine swap) 1504 (out b (enc witness) [])).isHalted = false ∧
    (run (machine swap) 1505 (out b (enc witness) [])).isHalted = true := by
  decide +kernel

end Decidability.M4N2.Narrow.N38
