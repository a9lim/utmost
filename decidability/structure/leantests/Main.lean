import Utmost.Window
import Utmost.FirstVisit
import Utmost.Absorb

/-!
The tests of the Lean families, compiled, on a list of `(2, 3)` machines, for
comparison with `../cases.py` and `../crossing.c`. Reads one machine a line in
standard format from standard input and prints the machine followed by `0`s
and `1`s.

With no argument: `FirstVisit.freshB` of the machine and of its mirror image,
then `Absorb.soaksB` of the mirror image and of the machine. These are the
tests `first_visit_test` and `sea_absorbing` for left and right.

With arguments `a,b`: for each, `Window.winTest M a b` and the same of the
mirror image. `0,0` is the one-cell test (`cell_test` for left and right) and
`K,K-1` the window of radius `K` (the two columns `crossing K` prints).

Nothing here is part of a proof.
-/

open Utmost

def parseTable (s : String) : Array (Action 2 3) := Id.run do
  let cs := s.toList.toArray
  let mut out : Array (Action 2 3) := #[]
  for q in [0:2] do
    for x in [0:3] do
      let o := q * 10 + x * 3
      let w := cs[o]!
      if w == '-' then
        out := out.push .halt
      else
        let d := cs[o+1]!
        let p := cs[o+2]!
        out := out.push (.step (Fin.ofNat 3 (w.toNat - 48)) (if d == 'L' then .L else .R)
          (Fin.ofNat 2 (p.toNat - 65)))
  return out

def ofSpec (s : String) : TM 2 3 :=
  let tbl := parseTable s
  { trans := fun q x => tbl.getD (q.val * 3 + x.val) .halt }

def b2s (b : Bool) : String := if b then "1" else "0"

partial def loop (h : IO.FS.Stream) (shapes : List (Nat × Nat)) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let spec := line.trimAscii.toString
  if spec.length == 19 then
    let M := ofSpec spec
    let mut out := spec
    if shapes.isEmpty then
      out := out ++ " " ++ b2s (FirstVisit.freshB M) ++ " " ++ b2s (FirstVisit.freshB M.reflect)
      out := out ++ " " ++ b2s (Absorb.soaksB M.reflect) ++ " " ++ b2s (Absorb.soaksB M)
    for (a, b) in shapes do
      out := out ++ " " ++ b2s (Window.winTest M a b) ++ " " ++ b2s (Window.winTest M.reflect a b)
    IO.println out
  loop h shapes

def main (args : List String) : IO Unit := do
  let shapes := args.filterMap fun s =>
    match s.splitOn "," with
    | [a, b] => some (a.toNat!, b.toNat!)
    | _ => none
  loop (← IO.getStdin) shapes
