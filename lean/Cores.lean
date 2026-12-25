import Decidability.M4N2.Core
import Utmost.DeadHalt

/-!
# Which route accepts a machine, and what the core is

`lake exe cores 4 2 < machines` reads one machine a line in standard format
(the first field of a tab-separated line) and prints, for each, the machine
and one letter `0`/`1` for every route of `Decidability.M4N2.routes`, in the
order of the list. The first five letters are always computed: they are the
five families of section 3 of `decidability/targets/4x2-structure.md`, and
`examples/family_flags.rs` prints the same five from the tests of
`examples/structure.rs`. The others are computed only for a machine those
five reject and are `-` otherwise. `lake exe cores 4 2 K` stops after the first
`K` routes of the list. `lake exe cores 4 2 K F` prints only the letters of
the routes at places `F` to `K - 1` (counted from 0), each of them run
whatever the others say; it is for timing a route and for running the costly
ones on a list the cheap ones have already cut.

`lake exe cores dead 4 K < machines` (and `dead 3 K` for three states) prints
for each machine the least `k` from 1 to `K` at which the test of
`Utmost/DeadHalt.lean` passes, or `-`.

The tests are the Lean tests themselves, compiled, so the count of the core
uses the very booleans `Decidability.M4N2.Core` is stated with. Whether a
machine is irreducible is not tested here: the input is expected to be the
strongly connected machines with a halting transition, which
`family_flags --connected 4 2` lists. Nothing here is part of a proof.
-/

open Utmost

/-- The machine a string in standard format names. -/
def ofSpec (m n : Nat) [NeZero m] [NeZero n] (s : String) : TM m n :=
  let cs := s.toList.toArray
  let tbl : Array (Action m n) := Id.run do
    let mut out := #[]
    for q in [0:m] do
      for x in [0:n] do
        let o := q * (3 * n + 1) + 3 * x
        let w := cs.getD o '-'
        let d := cs.getD (o + 1) '-'
        let p := cs.getD (o + 2) '-'
        if w == '-' || p == 'Z' then
          out := out.push .halt
        else
          out := out.push (.step (Fin.ofNat n (w.toNat - 48)) (if d == 'L' then .L else .R)
            (Fin.ofNat m (p.toNat - 65)))
    return out
  { trans := fun q x => tbl.getD (q.val * n + x.val) .halt }

/-- The letters for one machine: the first `always` routes are all run, the
    rest only if none of those accepts, and none beyond the first `upto`. -/
def letters {m n : Nat} [NeZero n] (always upto : Nat) (L : List (Route m n)) (M : TM m n) :
    String :=
  let head := (L.take always).map fun R => R.test M
  let tail := (L.take upto).drop always
  let h := String.ofList (head.map fun b => if b then '1' else '0')
  if head.any id then h ++ String.ofList (tail.map fun _ => '-')
  else h ++ String.ofList (tail.map fun R => if R.test M then '1' else '0')

/-- The letters of the routes from place `from` up to `upto`, every one run. -/
def lettersFrom {m n : Nat} [NeZero n] (frm upto : Nat) (L : List (Route m n)) (M : TM m n) :
    String :=
  String.ofList (((L.take upto).drop frm).map fun R => if R.test M then '1' else '0')

/-- The least `k` from 1 to `upto` with `DeadHalt.deadB k M`, or `-`. -/
def leastDead {m n : Nat} (upto : Nat) (M : TM m n) : String :=
  match (List.range upto).find? fun k => DeadHalt.deadB (k + 1) M with
  | some k => toString (k + 1)
  | none => "-"

partial def loop (h : IO.FS.Stream) (out : IO.FS.Stream) (f : String → String) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let spec := ((line.splitOn "\t").headD "").trimAscii.toString
  if !spec.isEmpty && !spec.startsWith "#" then
    out.putStrLn s!"{spec}\t{f spec}"
  loop h out f

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let upto := match args with
    | _ :: _ :: k :: _ => k.toNat!
    | _ => 1000
  let frm := match args with
    | [_, _, _, f] => some f.toNat!
    | _ => none
  let line {m : Nat} (M : TM m 2) : String :=
    match frm with
    | some f => lettersFrom f upto Decidability.M4N2.routes M
    | none => letters 5 upto Decidability.M4N2.routes M
  match args.take 2 with
  | ["4", "2"] => loop stdin stdout fun s => line (ofSpec 4 2 s)
  | ["3", "2"] => loop stdin stdout fun s => line (ofSpec 3 2 s)
  | ["dead", "4"] =>
    loop stdin stdout fun s => leastDead upto (ofSpec 4 2 s)
  | ["dead", "3"] =>
    loop stdin stdout fun s => leastDead upto (ofSpec 3 2 s)
  | ["names"] =>
    for R in (Decidability.M4N2.routes : List (Route 4 2)) do
      IO.println R.name
  | _ =>
    IO.eprintln <| "usage: cores 4 2 [K [F]] < machines | cores 3 2 [K [F]] < machines | " ++
      "cores dead 4 K < machines | cores names"
