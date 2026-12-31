import Decidability.M4N2.Gliders.T24.Digits

/-!
# Eight successive returns in the digit problem

A proof-producing evaluator certifies a lower bound for any proposed
uniform cap on runs of `Step`. Fuel exhaustion cannot produce a proof.
-/

namespace Decidability.M4N2.Gliders.T24

open Exit Op

def check (n : Nat) (o : Op) : Option {e // Digit o e} := by
  match n with
  | 0 => exact none
  | k+1 =>
    match o with
    | T (d _) => exact some ⟨_, .done⟩
    | T (b x) => exact do
      let ⟨e, h⟩ ← check k (L (O :: x))
      let ⟨_, g⟩ ← check k (T e)
      return ⟨_, .nested h g⟩
    | L [] => exact none
    | L (i :: x) =>
      if h : i = O then
        subst i
        match x with
        | [] => exact none
        | j :: x =>
          if p : j = O then
            subst j
            exact do
              let ⟨e, h⟩ ← check k (L x)
              let ⟨_, g⟩ ← check k (T e)
              return ⟨_, .pair h g⟩
          else
            have := (bit j).resolve_left p
            subst j
            exact do
              let ⟨_, h⟩ ← check k (L x)
              return ⟨_, .triple h⟩
      else
        have := (bit i).resolve_left h
        subst i
        exact some ⟨_, .one⟩

def advance (e : Exit) : Option {f // Step f e} := by
  if h : drift e = false then
    match e with
    | b x => exact do
      let ⟨y, p⟩ ← check (2*x.length+3) (L (O :: x))
      let ⟨_, q⟩ ← check (2*x.length+3) (T y)
      return ⟨_, .fromB h p q⟩
    | d x => exact do
      let ⟨_, p⟩ ← check (2*x.length+3) (L x)
      return ⟨_, .fromD h p⟩
  else exact none

inductive Chain : Nat → Exit → Prop where
  | endDrift {e} : drift e = true → Chain 0 e
  | cons {e f n} : Step f e → Chain n f → Chain (n+1) e

def checkChain (n : Nat) (e : Exit) : Option (PLift (Chain n e)) := by
  match n with
  | 0 =>
    if h : drift e = true then exact some ⟨.endDrift h⟩ else exact none
  | n+1 => exact do
    let ⟨f, h⟩ ← advance e
    let ⟨g⟩ ← checkChain n f
    return ⟨.cons h g⟩

def start := d [1,0,1,0,0,1,1,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,1,0,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem eight : Chain 8 start :=
  ((checkChain 8 start).get (by decide +kernel)).down

end Decidability.M4N2.Gliders.T24
