import Decidability.M4N2.CheckRoutes
import Utmost.Enumerate
import Std.Data.HashMap

/-!
# The tables a class theorem has to cover, listed and emitted

`Utmost/Enumerate.lean` proves a class from chunks: ranges of keys, each with
one hint for every table the walk `Utmost.Enum.sweep` reaches in the range.
This tool runs that very walk, compiled, so the tables it lists are the ones
the kernel will reach, in the kernel's order. Nothing here is part of a
proof: a wrong hint or a missing certificate makes a chunk fail its check.

    lake exe enum plan M [T [STEP]]

lists the tables of the class `(M, 2)` the walk reaches, one a line: key,
skeleton, code, the machine in standard format, and the place in
`Decidability.M4N2.checkRoutes` of the route that takes it (`-` if none
does). The route is the cheapest for the kernel among those that accept the
machine, by the costs of `routeCost`. `T` is the number of threads (default
8); with `STEP`, only every `STEP`-th table is listed, for a sample.

    lake exe enum emit M PLAN CERTS ROOT MODULE [WEIGHT]

reads such a list and files of certificates (`CERTS`, separated by commas, in
the format of `utmost rank --certs-out`, for the machines of the list with no
route) and
writes the Lean modules of `MODULE` under the Lake source root `ROOT`:
`MODULE.Syms`, one `MODULE.Part<k>` a chunk, and `MODULE` itself, which
assembles them. A chunk ends before its tables weigh more than `WEIGHT`
together (default 150000, at 50 microseconds of kernel time a unit). Machines
of the list with no route and no certificate are written to standard output
and make the tool fail.

    lake exe enum probe M PLAN KIND COUNT [CERTS]

prints a Lean module with one theorem: the test of `Utmost.Enum.leafB` on
`COUNT` tables of the list, spread evenly over those the list gives to the
route at place `KIND`, for timing the kernel on one kind of row. With
`CERTS`, the tables are those with no route, each with its certificate.
`probe-accepted` takes the tables from all those the route accepts.
`probe-typed M PLAN KIND COUNT` prints the check of `Utmost.Typed.testC` on
tables the list gives to the route at place `KIND`, with the two typings the
search of `typed` finds written out, for timing the check without the search.

    lake exe enum count M

prints the number of tables the walk reaches and the number of skeletons
they are over.
-/

open Utmost

namespace EnumTool

/-- The permutations of a list. -/
partial def perms : List Nat → List (List Nat)
  | [] => [[]]
  | l => l.flatMap fun x => (perms (l.erase x)).map (x :: ·)

/-- The inverse of a permutation given as a table. -/
def inv (p : List Nat) : List Nat :=
  (List.range p.length).map fun i => p.idxOf i

/-- A symmetry as the tables `Cell.symmetryOfTables` takes. -/
structure Sym where
  st : List Nat
  stInv : List Nat
  sy : List Nat
  syInv : List Nat
  flip : Bool

/-- The symmetries of a class other than the identity. -/
def syms (m n : Nat) : List Sym :=
  (perms (List.range m)).flatMap fun st =>
    (perms ((List.range n).drop 1)).flatMap fun sy' =>
      let sy := 0 :: sy'
      [false, true].filterMap fun flip =>
        if st == List.range m && sy == List.range n && !flip then none
        else some ⟨st, inv st, sy, inv sy, flip⟩

def Sym.toSymmetry (m n : Nat) [NeZero m] [NeZero n] (g : Sym) : Symmetry m n :=
  Cell.symmetryOfTables m n g.st g.stInv g.sy g.syInv g.flip

/-- The symmetry on digits, as `Cell.DSym.valid` asks. -/
def Sym.toDSym (m n : Nat) [NeZero m] [NeZero n] (g : Sym) : Cell.DSym :=
  ⟨(List.range (m * n)).map (Cell.srcOf (g.toSymmetry m n)),
    (List.range (Cell.radix m n)).map (Cell.cmapOf (g.toSymmetry m n))⟩

def natList (l : List Nat) : String :=
  "[" ++ ", ".intercalate (l.map toString) ++ "]"

def Sym.lean (m n : Nat) (g : Sym) : String :=
  s!"Utmost.Cell.symmetryOfTables {m} {n} {natList g.st} {natList g.stInv} {natList g.sy} " ++
    s!"{natList g.syInv} {g.flip}"

/-- A machine in standard format. -/
def spec {m n : Nat} (M : TM m n) : String :=
  "_".intercalate <| (List.finRange m).map fun q =>
    String.join <| (List.finRange n).map fun s =>
      match M.trans q s with
      | .halt => "---"
      | .step w d q' =>
        s!"{w.val}{match d with | .L => "L" | .R => "R"}{Char.ofNat (65 + q'.val)}"

/-- The machine of a code, with its table worked out once. -/
def ofCode (m n : Nat) [NeZero m] [NeZero n] (c : Nat) : TM m n :=
  let M := TM.ofCode m n c
  let tbl : Array (Action m n) :=
    ((List.finRange m).flatMap fun q => (List.finRange n).map fun s => M.trans q s).toArray
  { trans := fun q s => tbl.getD (q.val * n + s.val) .halt }

/-- The tables the walk reaches with keys in `lo .. hi - 1`, each the value
    of its skeleton and its code, in the order of the walk. The walk collects
    them in a list, last first: a closure of the walk holds the state while
    it runs, so an array would be copied at every skeleton. -/
def leavesIn (m n : Nat) [NeZero m] [NeZero n] (lo hi : Nat) : Array (Nat × Nat) :=
  let dsyms := (syms m n).map (Sym.toDSym m n)
  ((Enum.sweep dsyms (fun sc c (acc : List (Nat × Nat)) => some ((sc, c) :: acc)) m n lo hi
    []).getD []).toArray.reverse

/-- The last key of a class and one more. -/
def total (m n : Nat) : Nat :=
  (m + 1) ^ (m * n) * Cell.radix m n ^ (m * n)

/-- The tables the walk reaches, in its order, from `parts` pieces of the
    range of keys walked at the same time. -/
def leaves (m n : Nat) [NeZero m] [NeZero n] (parts : Nat := 64) : Array (Nat × Nat) :=
  let t := total m n
  let cut (i : Nat) := if i ≥ parts then t else t / parts * i
  let tasks := (List.range parts).map fun i =>
    Task.spawn fun _ => leavesIn m n (cut i) (cut (i + 1))
  tasks.foldl (fun acc t => acc ++ t.get) #[]

/-- The number of skeletons a list of tables in the order of the walk is
    over. -/
def skeletons (ls : Array (Nat × Nat)) : Nat := Id.run do
  let mut skels := 0
  let mut last := 0
  for i in [0:ls.size] do
    let sc := ls[i]!.1 + 1
    if sc != last then
      skels := skels + 1
      last := sc
  return skels

/-- What one evaluation of a route's test costs the kernel on a machine it
    accepts, in units of 50 microseconds, by its place in
    `Decidability.M4N2.checkRoutes`: measured on tables of `(3, 2)` for
    classes of at most three states and on a sample of `(4, 2)` for the
    others (`decidability/targets/4x2-enumeration.md`). A route with no
    table of the sample to its name has a guess. -/
def routeCost (m : Nat) : List Nat :=
  if m ≤ 3 then
    [250, 40, 20, 20, 1200, 35000, 25, 40, 50, 75, 7500, 8200, 11100, 400, 960, 3600, 25000,
      55, 75, 110, 120, 140, 200, 300, 1500, 6400, 370, 750]
  else
    [480, 50, 20, 20, 2400, 35000, 20, 40, 50, 60, 6700, 7900, 58000, 760, 1240, 10000, 50000,
      60, 90, 140, 160, 190, 230, 470, 2000, 6400, 460, 1180]

/-- The cost of a row that passes by a certificate, in the same units: the
    mean over the certificates of `(3, 2)`. -/
def certCost : Nat := 4600

/-- The place of the cheapest route that accepts the machine. Routes are
    tried in the order of the list, and a route is not tried once a cheaper
    one has accepted. -/
def bestRoute {m : Nat} (M : TM m 2) : Option Nat := Id.run do
  let mut best : Option (Nat × Nat) := none
  let mut i := 0
  for R in (Decidability.M4N2.checkRoutes : List (Route m 2)) do
    let cost := (routeCost m).getD i 1000000
    if best.all (fun b => cost < b.2) then
      if R.test M then best := some (i, cost)
    i := i + 1
  return best.map (·.1)

def planLine (m : Nat) [NeZero m] (W : Nat) (x : Nat × Nat) : String :=
  let M := ofCode m 2 x.2
  let r := match bestRoute M with
    | some i => toString i
    | none => "-"
  s!"{x.1 * W + x.2}\t{x.1}\t{x.2}\t{spec M}\t{r}"

/-- One line of a plan. -/
structure Row where
  key : Nat
  code : Nat
  spec : String
  route : Option Nat
  deriving Inhabited

def readPlan (path : String) : IO (Array Row) := do
  let text ← IO.FS.readFile path
  let mut out := #[]
  for line in text.splitOn "\n" do
    match line.splitOn "\t" with
    | [k, _, c, s, r] => out := out.push ⟨k.toNat!, c.toNat!, s, r.toNat?⟩
    | _ => pure ()
  return out

/-- A certificate line as the Lean term of a `Cell.Cert`. -/
def certTerm (m n : Nat) (fields : List String) : Option String :=
  match fields with
  | [_, kl, kr, dl, dr, marked, levels] =>
    let list (s : String) := "[" ++ ", ".intercalate (s.splitOn ",") ++ "]"
    let lv := (levels.splitOn ";").filter (· ≠ "") |>.map fun l =>
      match l.splitOn ":" with
      | [d, bits, l0, r0, al, ar, w] =>
        s!".ofPacked {m} {n} {kl} {kr} {d} {bits} {l0} {r0} {al} {ar} {w}"
      | _ => "BAD"
    some <| s!"⟨Utmost.Mitm.ofTables {m} {n} {kl} {kr} {list dl} {list dr} {marked}, [" ++
      ", ".intercalate lv ++ "]⟩"
  | _ => none

/-- The certificates of the files `paths`, separated by commas, by machine. -/
def readCerts (m n : Nat) (paths : String) : IO (Std.HashMap String String) := do
  let mut out : Std.HashMap String String := {}
  for path in paths.splitOn "," do
    let text ← IO.FS.readFile path
    for line in text.splitOn "\n" do
      if line.startsWith "#" then continue
      let fields := line.splitOn "\t"
      match fields.head?, certTerm m n fields with
      | some s, some t => out := out.insert s t
      | _, _ => pure ()
  return out

def header (imports : List String) (title body : String) (module : String) : String :=
  String.join (imports.map fun i => s!"import {i}\n") ++
    s!"\n/-!\n# {title}\n\n{body}\n-/\n\nnamespace {module}\n"

def modulePath (root module : String) : System.FilePath :=
  ((module.splitOn ".").foldl (fun (p : System.FilePath) (part : String) => p / part)
    (System.FilePath.mk root)).withExtension "lean"

def writeModule (root module text : String) : IO Unit := do
  let path := modulePath root module
  if let some dir := path.parent then IO.FS.createDirAll dir
  IO.FS.writeFile path text

def emit (m : Nat) [NeZero m] (plan : Array Row) (certs : Std.HashMap String String)
    (root module : String) (maxWeight : Nat) : IO UInt32 := do
  let n := 2
  let missing := plan.filter fun r => r.route.isNone && !certs.contains r.spec
  if !missing.isEmpty then
    for r in missing do IO.println r.spec
    IO.eprintln s!"{missing.size} machines have no route and no certificate"
    return 1
  let total := total m n
  let nroutes := (Decidability.M4N2.checkRoutes : List (Route m 2)).length
  let weight (r : Row) : Nat :=
    match r.route with
    | some i => (routeCost m).getD i 1000 + 20
    | none => certCost
  -- Cut the list into chunks: each a range of rows.
  let mut cuts : Array (Nat × Nat) := #[]
  let mut first := 0
  let mut w := 0
  for i in [0:plan.size] do
    let wi := weight plan[i]!
    if i > first && w + wi > maxWeight then
      cuts := cuts.push (first, i)
      first := i
      w := 0
    w := w + wi
  cuts := cuts.push (first, plan.size)
  let other := s!"Emitted with `{module}`, which gives the command. Do not edit by hand."
  let footer := s!"\nend {module}\n"
  -- Symmetries.
  let ss := syms m n
  let symsText :=
    s!"\n/-- The symmetries of the class other than the identity. -/\n" ++
    s!"def syms : List (Utmost.Symmetry {m} {n}) := [\n  " ++
    ",\n  ".intercalate (ss.map (Sym.lean m n)) ++ "]\n\n" ++
    "/-- The same symmetries on digits: where each cell of the image comes from, and\n" ++
    "    what each digit becomes. -/\n" ++
    "def dsyms : List Utmost.Cell.DSym := [\n  " ++
    ",\n  ".intercalate (ss.map fun g =>
      let t := g.toDSym m n
      s!"⟨{natList t.src}, {natList t.cmap}⟩") ++ "]\n\n" ++
    "theorem dsyms_ok : Utmost.Cell.dsymsOK syms dsyms = true := by decide +kernel\n\n" ++
    "/-- The routes the tables are checked against. -/\n" ++
    s!"abbrev routes : List (Utmost.Route {m} {n}) := Decidability.M4N2.checkRoutes\n"
  writeModule root s!"{module}.Syms" <|
    header ["Utmost.Enumerate", "Decidability.M4N2.CheckRoutes"] s!"Symmetries of the class ({m}, {n})"
      other module ++ symsText ++ footer
  -- Chunks.
  let mut lo := 0
  let mut k := 0
  for (a, b) in cuts do
    let hi := if b < plan.size then plan[b]!.key else total
    let rows := plan.extract a b
    let hints := rows.toList.map fun r => match r.route with
      | some i => toString i
      | none => toString nroutes
    let certRows := rows.toList.filter (·.route.isNone)
    let entries := certRows.map fun r =>
      s!"\n  /- {r.spec} -/ ({r.code}, {certs.getD r.spec "MISSING"})"
    let wsum := rows.foldl (fun acc r => acc + weight r) 0
    let text :=
      "\nset_option maxRecDepth 100000 in\n" ++
      s!"/-- Keys {lo} to {hi - 1}: {rows.size} tables of weight {wsum}, " ++
      s!"{certRows.length} of them by a certificate. -/\n" ++
      s!"def chunk{k} : Utmost.Enum.Chunk := ⟨{hi},\n  [" ++ ", ".intercalate hints ++ "],\n  [" ++
      ",".intercalate entries ++ (if entries.isEmpty then "" else "\n  ") ++ "], []⟩\n\n" ++
      "set_option maxHeartbeats 0 in\n" ++
      s!"theorem chunk{k}_check :\n    Utmost.Enum.Chunk.check dsyms routes {lo} chunk{k} = true := by\n" ++
      "  decide +kernel\n"
    writeModule root s!"{module}.Part{k}" <|
      header [s!"{module}.Syms"] s!"Tables of the core of the class ({m}, {n}), chunk {k}" other
        module ++ text ++ footer
    lo := hi
    k := k + 1
  -- Assembly.
  let names := (List.range cuts.size).map fun i => s!"chunk{i}"
  let assembly :=
    "\n/-- The whole walk, in key order. -/\n" ++
    "def chunks : List Utmost.Enum.Chunk := [\n  " ++ ",\n  ".intercalate names ++ "]\n\n" ++
    "/-- The machines decided by a theorem of their own in place of a certificate. -/\n" ++
    s!"def proved : List (Nat × (Fin {m} → Utmost.Tape {n} → Bool)) := []\n\n" ++
    "theorem proved_ok : Utmost.Cell.Proved proved :=\n  .nil\n\n" ++
    "theorem filed : Utmost.Enum.filedB proved chunks = true := by decide +kernel\n\n" ++
    (if cuts.size > 100 then s!"set_option maxRecDepth {4 * cuts.size + 1000} in\n" else "") ++
    "theorem covered : Utmost.Enum.Covered dsyms routes 0 chunks :=\n" ++
    String.join (names.map fun nm => s!"  .cons {nm}_check <|\n") ++ "  .nil\n\n" ++
    "theorem upTo_chunks :\n    Utmost.Enum.upTo 0 chunks =\n" ++
    s!"      ({m} + 1) ^ ({m} * {n}) * Utmost.Cell.radix {m} {n} ^ ({m} * {n}) := by decide +kernel\n"
  let about :=
    s!"Emitted by `lake exe enum emit {m} …`. Do not edit by hand.\n\n" ++
    s!"The walk of `Utmost.Enum.sweep` over the class ({m}, {n}), cut into {cuts.size} chunks:\n" ++
    s!"{plan.size} tables, the least normal form of every machine with a halting transition\n" ++
    s!"whose states all reach each other, {(plan.filter (·.route.isNone)).size} of them with a certificate and the others\n" ++
    "with the place of the route that accepts them."
  writeModule root module <|
    header ((List.range cuts.size).map fun i => s!"{module}.Part{i}")
      s!"Tables of the core of the class ({m}, {n})" about module ++ assembly ++ footer
  IO.eprintln s!"{plan.size} tables in {cuts.size} chunks"
  return 0

/-- A module with one theorem: `leafB` on `count` tables of the plan, spread
    evenly over those the plan gives to the route at place `kind`, or with
    `accepted` over all those that route accepts; with `kind = none`, on
    tables that have no route, with their certificates. -/
def probe (m : Nat) [NeZero m] (plan : Array Row) (kind : Option Nat) (count : Nat)
    (certs : Std.HashMap String String) (accepted : Bool := false) : String :=
  let L : List (Route m 2) := Decidability.M4N2.checkRoutes
  let rows := match kind with
    | some i =>
      if accepted then plan.filter fun (r : Row) => match L[i]? with
        | some R => R.test (ofCode m 2 r.code)
        | none => false
      else plan.filter (·.route == some i)
    | none => plan.filter (·.route.isNone)
  let step := max 1 (rows.size / max 1 count)
  let picked := (List.range count).filterMap fun i => rows[i * step]?
  let hint := kind.getD L.length
  let entries := match kind with
    | some _ => ""
    | none => ",".intercalate (picked.map fun (r : Row) =>
      s!"\n  ({r.code}, {certs.getD r.spec "MISSING"})")
  "import Decidability.M4N2.CheckRoutes\nimport Utmost.Enumerate\n\n" ++
  "set_option maxRecDepth 100000 in\n" ++
  s!"def entries : List (Nat × Utmost.Cell.Cert) := [{entries}]\n\n" ++
  s!"set_option maxHeartbeats 0 in\n/-- {picked.length} of {rows.size} tables of kind {hint}. -/\n" ++
  s!"theorem probe : ({natList (picked.map (·.code))}).all (fun c =>\n" ++
  s!"    Utmost.Enum.leafB (Decidability.M4N2.checkRoutes : List (Utmost.Route {m} 2)) entries [] {hint} c) = true := by\n" ++
  "  decide +kernel\n"

deriving instance Repr for Utmost.Typed.Ans
deriving instance Repr for Utmost.Typed.Table
deriving instance Repr for Utmost.Typed.Cert

/-- A module with one theorem: on `count` tables the plan gives to `typed`,
    the check of `Utmost.Typed.testC` with the two certificates the search of
    the route finds written out, so that the kernel checks them and does not
    search. For timing what a row that carried its typing would cost. -/
def probeTyped (m : Nat) [NeZero m] (plan : Array Row) (kind count : Nat) : String :=
  let rows := plan.filter (·.route == some kind)
  let step := max 1 (rows.size / max 1 count)
  let picked := (List.range count).filterMap fun i => rows[i * step]?
  let one (r : Row) : String :=
    let M := ofCode m 2 r.code
    let cR : Typed.Cert m 2 := Typed.find 64 32 4096 M
    let cL : Typed.Cert m 2 := Typed.find 64 32 4096 M.reflect
    s!"  Utmost.Typed.testC 32 4096\n    (({(repr cL).pretty 1000000}) : Utmost.Typed.Cert {m} 2)\n" ++
    s!"    (({(repr cR).pretty 1000000}) : Utmost.Typed.Cert {m} 2)\n" ++
    s!"    (Utmost.TM.ofCode {m} 2 {r.code})"
  "import Decidability.M4N2.CheckRoutes\nimport Utmost.Enumerate\n\n" ++
  "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n" ++
  s!"/-- {picked.length} of {rows.size} tables of kind {kind}, with their typings. -/\n" ++
  "theorem probe : (\n" ++ " &&\n".intercalate (picked.map one) ++ ") = true := by\n  decide +kernel\n"

def run (m : Nat) [NeZero m] (args : List String) : IO UInt32 := do
  let n := 2
  let W := Cell.radix m n ^ (m * n)
  match args with
  | "count" :: _ =>
    let ls := leaves m n
    IO.println s!"{ls.size} tables over {skeletons ls} skeletons"
    return 0
  | "plan" :: rest =>
    let threads := (rest.head?.bind (·.toNat?)).getD 8
    let step := ((rest.drop 1).head?.bind (·.toNat?)).getD 1
    let all := leaves m n
    let ls := if step ≤ 1 then all else
      ((List.range (all.size / step)).map fun i => all[i * step]!).toArray
    let per := ls.size / threads + 1
    let tasks := (List.range threads).map fun t =>
      Task.spawn fun _ => ((ls.extract (t * per) ((t + 1) * per)).map (planLine m W))
    let out ← IO.getStdout
    for t in tasks do
      for line in t.get do out.putStrLn line
    return 0
  | ["emit", plan, certs, root, module] =>
    emit m (← readPlan plan) (← readCerts m n certs) root module 150000
  | ["emit", plan, certs, root, module, w] =>
    emit m (← readPlan plan) (← readCerts m n certs) root module w.toNat!
  | ["probe", plan, kind, count] =>
    IO.print (probe m (← readPlan plan) kind.toNat? count.toNat! {})
    return 0
  | ["probe-accepted", plan, kind, count] =>
    IO.print (probe m (← readPlan plan) kind.toNat? count.toNat! {} true)
    return 0
  | ["probe-typed", plan, kind, count] =>
    IO.print (probeTyped m (← readPlan plan) kind.toNat! count.toNat!)
    return 0
  | ["probe", plan, _, count, certs] =>
    IO.print (probe m (← readPlan plan) none count.toNat! (← readCerts m n certs))
    return 0
  | _ =>
    IO.eprintln "usage: enum plan M [T [STEP]] | enum emit M PLAN CERTS ROOT MODULE [WEIGHT] | enum probe M PLAN KIND COUNT [CERTS] | enum count M"
    return 2

end EnumTool

def main (args : List String) : IO UInt32 := do
  match args with
  | cmd :: ms :: rest =>
    let m := ms.toNat!
    if h : m = 0 then
      IO.eprintln "no states"
      return 2
    else
      haveI : NeZero m := ⟨h⟩
      EnumTool.run m (cmd :: rest)
  | _ =>
    IO.eprintln "usage: enum plan M [T [STEP]] | enum emit M PLAN CERTS ROOT MODULE [WEIGHT] | enum probe M PLAN KIND COUNT [CERTS] | enum count M"
    return 2
