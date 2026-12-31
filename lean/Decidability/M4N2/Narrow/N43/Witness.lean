import Decidability.M4N2.Narrow.N43.Example

/-!
# A run of 25 jumps

Checkpoints split the 66,264 stack steps to bound peak kernel memory.
Each checkpoint lists the pending operations, next one first,
then the remaining word. In the first list Z and U₁ request prepends.
-/

namespace Decidability.M4N2.Narrow.N43

open Op Cmd

deriving instance DecidableEq for Op, Cmd

private abbrev A := call a
private abbrev S := call s
private abbrev F₁ := call f
private abbrev D₁ := call d
private abbrev Z := cons O
private abbrev U₁ := cons I

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

private abbrev c0 := init
private def c1 : State := (
   [U₁,U₁,S,S,Z,Z,Z,S,S,Z,S,Z,Z,Z,Z,Z,Z,Z,Z,Z,S,Z,Z,Z,S,Z,S,S,Z,Z,Z,S,S,S,S,
    Z,S,Z,Z,Z,S,S,S,Z,Z,Z,Z,Z,Z,S,Z,Z,S,Z,Z,Z,Z,Z,Z,S,S,Z,Z,Z,S,Z,Z,A,A,A,
    A,A,A,A,A,A,A,A,A,A,A,A,A,A,A,A,A,A],
   [1,0,0,0,0,0,0,1,0,0,1,1,0,0,1,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1])
private theorem block1 : run 5000 c0 = c1 := by decide +kernel

private def c2 : State := (
   [F₁,Z,S,S,Z,S,Z,Z,S,S,Z,Z,Z,S,S,Z,S,A,A,A,A,A,A,A,A,A,A,A,A,A,A,A],
   [1,0,1,1,0,0,0,1,0,1,0,1,0,0,1,1,0,0,0,1,1,0,1,0,0,0,0,0,0,1,0,0,1,1,0,
    1,0,0,0,0,0,0,0,0,0,1,1,0,1,1,0,1,1,0,0,1,0,0,1,1,0,0,1,0,0,1,1,0,0,0,
    1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1])
private theorem block2 : run 5000 c1 = c2 := by decide +kernel

private def c3 : State := (
   [S,S,S,Z,Z,Z,S,Z,S,Z,S,Z,Z,S,Z,S,Z,Z,Z,Z,S,S,Z,S,A,A,A,A,A,A,A,A,A,A,A,
    A,A,A,A],
   [1,0,0,0,0,0,0,0,1,0,1,0,0,0,1,0,0,0,1,1,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0,
    0,0,0,0,1,1,0,1,1,0,1,1,0,0,1,0,0,1,1,0,0,1,0,0,1,1,0,0,0,1,1,0,0,1,0,
    0,1,1,1,0,0,0,0,1,1])
private theorem block3 : run 5000 c2 = c3 := by decide +kernel

private def c4 : State := (
   [F₁,S,S,Z,Z,S,S,Z,Z,S,S,Z,Z,Z,S,S,S,S,Z,Z,Z,S,Z,Z,Z,Z,S,Z,S,Z,S,Z,Z,Z,S,
    Z,S,S,S,Z,Z,S,S,A,A,A,A,A,A,A,A,A,A],
   [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,1,0,1,1,0,1,1,0,0,
    1,0,0,1,1,0,0,1,0,0,1,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1])
private theorem block4 : run 5000 c3 = c4 := by decide +kernel

private def c5 : State := (
   [U₁,U₁,U₁,U₁,Z,Z,Z,Z,Z,S,S,Z,Z,Z,Z,Z,S,S,Z,Z,Z,Z,Z,S,Z,S,S,S,Z,Z,Z,Z,S,S,Z,
    S,S,Z,S,Z,S,Z,S,S,Z,Z,S,Z,S,Z,Z,Z,S,Z,Z,Z,Z,S,Z,S,Z,S,Z,Z,Z,S,Z,S,S,S,
    Z,Z,S,S,A,A,A,A,A,A,A,A,A,A],
   [0,0,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1])
private theorem block5 : run 5000 c4 = c5 := by decide +kernel

private def c6 : State := (
   [Z,S,S,Z,Z,Z,Z,S,Z,Z,Z,Z,Z,S,Z,Z,S,Z,Z,S,S,S,S,Z,S,S,Z,Z,Z,Z,Z,S,Z,S,Z,
    Z,S,S,S,Z,Z,Z,Z,Z,Z,S,Z,S,Z,Z,Z,S,Z,Z,Z,Z,S,Z,S,Z,S,Z,Z,Z,S,Z,S,S,S,Z,
    Z,S,S,A,A,A,A,A,A,A,A,A,A],
   [1,0,1,0,0,1,1,1,1,1,1,0,0,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1])
private theorem block6 : run 5000 c5 = c6 := by decide +kernel

private def c7 : State := (
   [F₁,S,Z,S,A,A,A,A,A,A,A,A],
   [0,1,0,1,0,0,0,0,0,1,1,0,0,0,1,0,1,0,1,0,0,0,1,0,1,1,0,1,1,0,0,0,0,0,0,
    0,1,0,1,0,0,1,1,0,1,1,0,0,1,0,1,0,0,1,1,0,0,0,0,0,0,0,1,1,1,0,1,0,0,0,
    1,1,1,1,0,0,0,0,1,1,1,1,0,0,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1])
private theorem block7 : run 5000 c6 = c7 := by decide +kernel

private def c8 : State := (
   [A,Z,S,Z,Z,Z,Z,Z,S,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S,Z,S,Z,Z,Z,Z,S,Z,Z,Z,S,S,S,
    Z,Z,Z,S,Z,Z,Z,S,Z,S,S,S,S,S,Z,Z,Z,Z,S,S,S,Z,S,Z,Z,Z,Z,Z,Z,Z,Z,Z,S,Z,Z,
    Z,Z,Z,Z,Z,S,Z,Z,A,A,A],
   [1,0,0,0,1,0,1,1,1,1,1,0,0,0,0,1,1,1,0,0,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,
    0,0,0,1,1])
private theorem block8 : run 5000 c7 = c8 := by decide +kernel

private def c9 : State := (
   [F₁,S,Z,S,S,S,S,Z,Z,S,Z,Z,S,Z,Z,Z,S,Z,S,Z,S,Z,Z,Z,Z,Z,S,Z,S,S,Z,S,Z,S,Z,
    Z,Z,S,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S,Z,Z,Z,Z,Z,Z,Z,S,Z,Z,A,A,A],
   [1,0,0,1,0,1,1,1,0,1,0,1,0,0,0,0,0,0,0,1,0,1,1,1,1,0,0,1,1,0,0,1,1,0,0,
    1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,1])
private theorem block9 : run 5000 c8 = c9 := by decide +kernel

private def c10 : State := (
   [Z,S,S,S,Z,Z,S,Z,S,Z,Z,Z,S,Z,Z,S,S,Z,S,Z,Z,Z,S,S,Z,S,Z,Z,S,Z,Z,Z,Z,S,Z,
    Z,Z,Z,S,Z,S,S,S,Z,S,Z,Z,Z,S,Z,Z,S,Z,Z,Z,S,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S,Z,Z,
    Z,Z,Z,Z,Z,S,Z,Z,A,A,A],
   [0,1,0,0,1,0,0,1,1,0,0,0,0,1,1,0,0,1,0,0,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,
    0,0,0,1,1])
private theorem block10 : run 5000 c9 = c10 := by decide +kernel

private def c11 : State := (
   [A,S,Z,Z,Z,Z,S,Z,S,Z,Z,S,Z,Z,S,S,S,Z,Z,Z,Z,S,Z,S,S,S,Z,Z,Z,S,Z,S,Z,Z,S,
    Z,Z,S,S,S,S,Z,Z,Z,S,Z,Z,Z,S,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S,Z,Z,Z,Z,Z,Z,Z,S,Z,
    Z,A,A,A],
   [1,0,0,1,0,1,1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0,1,1,0,
    0,1,0,0,1,1,1,0,0,0,0,1,1])
private theorem block11 : run 5000 c10 = c11 := by decide +kernel

private def c12 : State := (
   [D₁,U₁,U₁,U₁,U₁,U₁,S,Z,S,S,Z,S,Z,Z,Z,Z,Z,Z,Z,S,Z,Z,Z,S,S,Z,Z,S,S,S,S,S,Z,Z,S,
    Z,Z,S,S,S,Z,Z,Z,Z,S,S,S,S,Z,Z,Z,S,Z,Z,Z,S,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S,Z,Z,
    Z,Z,Z,Z,Z,S,Z,Z,A,A,A],
   [1,1,0,0,1,1,1,0,0,1,1,1,0,0,0,0,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,
    1])
private theorem block12 : run 5000 c11 = c12 := by decide +kernel

private def c13 : State := (
   [D₁,U₁,U₁,Z,Z,S,Z,Z,Z,Z,S,S,Z,S,Z,Z,Z,S,Z,Z,S,Z,Z,S,Z,S,Z,S,Z,S,Z,S,Z,Z,Z,
    Z,S,S,Z,Z,Z,Z,Z,Z,Z,Z,S,Z,Z,Z,Z,Z,S,S,S,S,Z,Z,Z,S,Z,Z,Z,S,Z,Z,Z,Z,Z,Z,
    Z,Z,Z,Z,Z,S,Z,Z,Z,Z,Z,Z,Z,S,Z,Z,A,A,A],
   [1,0,1,0,0,1,1,0,0,0,0,1,0,0,0,0,1,0,0,0,1,1,0,0,1,0,0,1,1,1,0,0,0,0,1,
    1])
private theorem block13 : run 5000 c12 = c13 := by decide +kernel

private def c14 : State := (
   [],
   [0,0,0,0,0,1,1,1,0,0,0,0,0,1,1,1,1,1,1,0,1,1,0,1,1,0,1,0,1,0,1,1,0,0,0,
    1,1,1,1,1,0,1,0,1,0,0,1,1,1,0,1,1,0,0,1,0,0,0,1,1,0,0,0,1,0,1,1,1,0,1,
    0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,1,1,0,0,1,0,0,1,1,1,
    0,0,0,0,1,1])
private theorem block14 : run 1264 c13 = c14 := by decide +kernel

theorem twentyFive : Chain 25 witness := by
  apply chain
  apply back _ _ _ block1
  apply back _ _ _ block2
  apply back _ _ _ block3
  apply back _ _ _ block4
  apply back _ _ _ block5
  apply back _ _ _ block6
  apply back _ _ _ block7
  apply back _ _ _ block8
  apply back _ _ _ block9
  apply back _ _ _ block10
  apply back _ _ _ block11
  apply back _ _ _ block12
  apply back _ _ _ block13
  apply back _ _ _ block14
  exact .nil

end Decidability.M4N2.Narrow.N43
