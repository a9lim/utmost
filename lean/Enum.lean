import Decidability.M4N2.Witness
import Std.Data.HashMap

/-!
# The tables a class theorem has to cover, listed and emitted

`Utmost/Enumerate.lean` proves a class from chunks: ranges of keys, each with
one hint for every table the walk `Utmost.Enum.sweep` reaches in the range.
This tool runs that very walk, compiled, so the tables it lists are the ones
the kernel will reach, in the kernel's order. Nothing here is part of a
proof: a wrong hint or a bad witness makes a chunk fail its check.

Arguments of the form `name=value` are options and may stand anywhere after
the command. Commands, for the class `(M, 2)`:

    enum count M

prints the number of tables the walk reaches and of skeletons they are over.

    enum plan M [threads=8] [step=1] [lo=KEY hi=KEY] [costs=FILE]

lists the tables the walk reaches (with `lo` and `hi`, those with keys from
`lo` to `hi - 1`; with `step`, every `step`-th), one a line: key, skeleton,
code, the machine in standard format, and what the table passes by. That is
the place in `Decidability.M4N2.checkRoutes` of a route; or the letter of a
witness, what a route that searches would find, written into the chunk so
that the kernel only checks it (`T` and `W` the typings of `typed` and
`typed-wide`, `C` the tables of `carry`, `S` those of `sweep`); or `-`, a
table of the core, which needs a certificate. Of what accepts the table the
cheapest for the kernel is taken, by the costs of `costs`. A plan is for the
list of routes it was made with: when the list changes, plan again.

    enum emit M PLAN ROOT MODULE [certs=F,F] [proved=F,F] [trail=F,F] [walk=F,F]
        [weight=150000] [group=200] [heavy=60000] [lo=KEY hi=KEY] [costs=FILE]
        [holes=FILE] [heavy-out=FILE] [drop=FILE] [cuts=FILE] [cuts-out=FILE] [threads=8]

reads such a list and writes the Lean modules of `MODULE` under the Lake
source root `ROOT`: `MODULE.Syms`, `MODULE.Proved`, one `MODULE.Part<k>` a
chunk, one `MODULE.Group<g>` for every `group` chunks, and `MODULE`, which
joins the groups. A table of the core is filed with what is on file for it
or for any machine of its orbit: a certificate of `Utmost/Cell.lean` in the
files `certs` (the format of `utmost rank --certs-out`), a certificate of
the trail or the walk family in the files `trail` and `walk` (a machine, a
tab and a Lean term, as `decidability/docket4x2/enumcerts.py` writes them),
or a theorem named in the files `proved` (the format of
`utmost rank --proved`), which the row carries (`Witness.ofThm`, its chunk
importing the theorem's module; `MODULE.Proved` is then an empty list). Of
what is on file the cheapest by the costs is
taken; when it is for another machine of the orbit, the symmetry is written
into the row (`via`) and the kernel checks the witness at the image. A table
with nothing, or with only a certificate of `Cell` of more than `heavy`
bytes, is a hole: its chunk lists it and still passes, and the holes are
written to `holes`, each with the reason. With `heavy-out=FILE` the heavy
certificates are written to `FILE` as they were read; `utmost rank M 2
--certs FILE --split-out PROVED --lean MODULE --lean-root ROOT` cuts each
into kernel checks of their own and lists their theorems in `PROVED`, and a
second `emit` with `proved=PROVED` files those tables by theorem. The
machines listed in the files `drop` (first field) are holes whatever is on
file for them, for a witness the kernel turned down. `MODULE.Closed`, which
says that nothing is left open, is written only if there is no hole and no
gap; `MODULE.Holes`, the codes of the holes with the kernel's word that
they are all that is open, whenever there is no gap. With `lo` and `hi` the
list is a slice, and the keys before and after it are gaps. A chunk ends
before its tables weigh more than `weight` together, at 50 microseconds of
kernel time a unit. `cuts-out=FILE` writes where each chunk ends, and
`cuts=FILE` cuts there in place of by weight and ranges: a second emission
with more witnesses then changes only the chunks whose rows change, and a
module whose text is the same is not written again, so Lake rebuilds only
those chunks, their groups and what imports them.

    enum calibrate M PLAN DIR [certs=F,F] [trail=F,F] [walk=F,F] [count=24] [heavy=60000]
        [jobs=1]

writes to `DIR` one module for each way the tables of the list pass, with
the kernel checks of `count` of those tables (four or twenty times as many
for a cheap route), runs `lake env lean` on each, `jobs` at a time, and
prints the costs it measures in the format `costs` reads; the tables of the
core are probed apart by the kind of certificate each is filed with, and a
certificate `emit` would leave as heavy is left out. Run it from the Lake
directory.

    enum costs M

prints the costs used when none are given.

    enum key M SPEC...

prints, for each machine in standard format, the key, the code and the
table of the least normal form of its orbit, the row the walk reaches for
it (`-` if no form of it is normal: its states do not all reach each other).

    enum orbit M SPEC...

prints the machines of the orbit of each, the machine itself first.

`plan` and `emit` also take `ranges=LO:HI,LO:HI` in place of `lo` and `hi`:
several slices, with gaps between them.
-/

open Utmost

namespace EnumTool

/-! ## Options -/

/-- A string without its blanks and line ends. -/
def strip (s : String) : String :=
  String.ofList (s.toList.filter fun c => !c.isWhitespace)

structure Opts where
  pos : List String
  kv : Std.HashMap String String

def parseOpts (args : List String) : Opts :=
  args.foldl (fun o a =>
    match a.splitOn "=" with
    | [k, v] => { o with kv := o.kv.insert k v }
    | _ => { o with pos := o.pos ++ [a] }) ⟨[], {}⟩

def Opts.nat (o : Opts) (k : String) (d : Nat) : Nat :=
  ((o.kv.get? k).bind (·.toNat?)).getD d

def Opts.files (o : Opts) (k : String) : List String :=
  match o.kv.get? k with
  | some v => (v.splitOn ",").filter (· ≠ "")
  | none => []

/-- The ranges of keys asked for: `ranges=LO:HI,LO:HI`, or `lo=` and `hi=`,
    or the whole class, which ends at `all`. In key order. -/
def Opts.ranges (o : Opts) (all : Nat) : List (Nat × Nat) :=
  match o.kv.get? "ranges" with
  | some v =>
    ((v.splitOn ",").filterMap fun r =>
      match r.splitOn ":" with
      | [a, b] => some (a.toNat!, b.toNat!)
      | _ => none).mergeSort fun a b => a.1 ≤ b.1
  | none => [(o.nat "lo" 0, o.nat "hi" all)]

/-! ## Symmetries and machines -/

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

/-- A machine with its table worked out once. -/
def tabulate {m n : Nat} [NeZero m] [NeZero n] (M : TM m n) : TM m n :=
  let tbl : Array (Action m n) :=
    ((List.finRange m).flatMap fun q => (List.finRange n).map fun s => M.trans q s).toArray
  { trans := fun q s => tbl.getD (q.val * n + s.val) .halt }

/-- The machine of a code. -/
def ofCode (m n : Nat) [NeZero m] [NeZero n] (c : Nat) : TM m n :=
  tabulate (TM.ofCode m n c)

/-- A machine in standard format, read back: halt where the text is not an
    instruction of the class. -/
def ofSpec (m : Nat) [NeZero m] (s : String) : TM m 2 :=
  let rows := (s.splitOn "_").toArray
  tabulate { trans := fun q x =>
    let cell := (((rows.getD q.val "").toList).drop (3 * x.val)).take 3
    match cell with
    | [w, d, t] =>
      let wn := w.toNat - '0'.toNat
      let tn := t.toNat - 'A'.toNat
      if w ≠ '-' ∧ wn < 2 ∧ tn < m then
        .step (Cell.fin 2 wn) (if d = 'L' then .L else .R) (Cell.fin m tn)
      else .halt
    | _ => .halt }

/-! ## The walk -/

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

/-- The tables the walk reaches with keys in `lo .. hi - 1`, in its order,
    from `parts` pieces of the range walked at the same time. -/
def leaves (m n : Nat) [NeZero m] [NeZero n] (lo hi : Nat) (parts : Nat := 64) :
    Array (Nat × Nat) :=
  let cut (i : Nat) := if i ≥ parts then hi else lo + (hi - lo) / parts * i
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

/-! ## Witnesses -/

deriving instance Repr for Utmost.Typed.Ans
deriving instance Repr for Utmost.Typed.Table
deriving instance Repr for Utmost.Typed.Cert
deriving instance Repr for Utmost.Carry.Cert
deriving instance Repr for Utmost.Sweeper.Entry
deriving instance Repr for Utmost.Sweeper.End
deriving instance Repr for Utmost.Sweeper.Row
deriving instance Repr for Utmost.Sweeper.Cert

/-- A term as `Repr` prints it, on one line, with every constructor named
    in full cut down to a dot and its last name: the type is known wherever
    one stands. -/
def term {α : Type} [Repr α] (x : α) : String := Id.run do
  let s := (repr x).pretty 100000000
  let parts := s.splitOn "Utmost."
  let mut out := parts.headD ""
  for p in parts.drop 1 do
    let chars := p.toList
    let name := chars.takeWhile fun c => c.isAlphanum || c == '.' || c == '_'
    let rest := String.ofList (chars.drop name.length)
    let last := ((String.ofList name).splitOn ".").getLastD ""
    out := out ++ "." ++ last ++ rest
  return out

/-- The two typings the search of `typed` finds with margins of `W` words,
    `D` cells and `K` steps, if they pass its check. -/
def typedW {m : Nat} (W D K : Nat) (M : TM m 2) : Option String :=
  let cR := Typed.find W D K M
  let cL := Typed.find W D K M.reflect
  if Typed.testC D K cL cR M then some s!".typed {D} {K} ({term cL}) ({term cR})" else none

/-- What the search of `carry` finds, in the order `Carry.testB` tries. -/
def carryW {m : Nat} (M : TM m 2) : Option String :=
  let one (fd : TM m 2 → Typed.Cert m 2) (mirror : Bool) : Option String :=
    let M' := if mirror then M.reflect else M
    let cL := fd M'.reflect
    if Typed.certB M'.reflect 32 4096 cL then
      [0, 1, 2].findSome? fun j =>
        if Carry.openB j M' then
          let C := Carry.findC j M'
          if Carry.testC j 32 4096 (2 * m + 2) (Carry.lcmUpTo m) cL C M' then
            some s!".carry {mirror} {j} ({term cL}) ({term C})"
          else none
        else none
    else none
  (one Carry.findM false).orElse fun _ => (one Carry.findM true).orElse fun _ =>
    (one (Typed.find 64 32 4096) false).orElse fun _ => one (Typed.find 64 32 4096) true

/-- What the search of `sweep` finds. -/
def sweepW {m : Nat} (M : TM m 2) : Option String :=
  match Sweeper.pick 72 60000 M Sweeper.periods with
  | some c => if Sweeper.certB 72 60000 M c then some s!".sweep ({term c})" else none
  | none => none

/-- A kind of witness the tool can find for a table: the letter a plan
    calls it by, and the search, which gives the witness as a Lean term. A
    route that searches for a certificate is listed here once, in place of
    being asked about in the kernel. -/
structure WKind (m : Nat) where
  tag : String
  find : TM m 2 → Option String

/-- The kinds of witness found by a search, in no order: the plan takes the
    cheapest that finds one. `T` and `W` are the typings of `typed` and of
    `typed-wide`. -/
def wkinds (m : Nat) : List (WKind m) :=
  [⟨"T", typedW 64 32 4096⟩, ⟨"W", typedW 256 64 16384⟩, ⟨"C", carryW⟩, ⟨"S", sweepW⟩]

/-! ## Costs -/

/-- The routes the tables are checked against, each under a label: its name,
    and for a name several routes have, `#` and which of them it is. Costs
    are kept by label, so that they stay with their routes when the list of
    routes grows. -/
def labels (m : Nat) : Array String := Id.run do
  let names := (Decidability.M4N2.checkRoutes : List (Route m 2)).map (·.name)
  let mut out := #[]
  for nm in names do
    if (names.filter (· == nm)).length > 1 then
      out := out.push s!"{nm}#{(out.filter fun (l : String) => l.startsWith (nm ++ "#")).size}"
    else out := out.push nm
  return out

/-- A cost no plan takes. -/
def never : Nat := 1000000000

/-- What a row costs the kernel, in units of 50 microseconds: a route by its
    place in `checkRoutes`, a witness by its letter, a certificate for every
    thousand bytes of its line, and the walk for every table it reaches. -/
structure Costs where
  route : Array Nat
  wit : List (String × Nat)
  rankKB : Nat
  row : Nat

def Costs.witness (c : Costs) (tag : String) : Nat :=
  (c.wit.lookup tag).getD 1000

/-- The costs `calibrate` measured on `(3, 2)` for classes of at most three
    states and on a sample of `(4, 2)`, every thousandth table, for the
    others (`decidability/targets/4x2-enumeration.md`); those of the routes
    the samples had no table for are older measurements on tables another
    route takes first. The routes that search for a certificate are never
    taken: their witnesses accept the same tables. A route not listed costs
    a thousand units. For four states the routes, witnesses and certificates
    the sample of 2026-12-27 has rows of are from its calibration (section 8
    of the note), one probe at a time: up to 1,920 rows of a cheap route, 96
    of `T`, 66 of `C`, the 10 of `S` (11 to 16 s in three runs), 66
    certificates of `rank`, 67 of `trail` and 72 of `walk` (from the walk's
    pass list). `trail` was measured again on 2026-12-28, after `allT` came
    to read its list once: 164 ms a row in place of 875.
    `walk/kb` and `trail/kb` include the elaboration of the terms, about half
    of the time of a `walk` row. -/
def defaultCosts (m : Nat) : Costs :=
  let carried := [("typed", never), ("carry", never), ("sweep", never), ("typed-wide", never)]
  let tbl : List (String × Nat) := carried ++
    if m ≤ 3 then
      [("one-sided", 250), ("fenced", 41), ("one-ink", 22), ("pushdown", 24),
        ("sustained-3", 1200), ("dead-halt-20", 35000), ("frontier", 27), ("absorb", 40),
        ("first-visit", 50), ("one-turn", 59), ("window-cell", 400), ("window-1", 960),
        ("window-2", 5300), ("window-3", 25000), ("dead-halt#0", 52), ("dead-halt#1", 75),
        ("dead-halt#2", 111), ("dead-halt#3", 110), ("dead-halt#4", 142), ("dead-halt#5", 160),
        ("dead-halt#6", 300), ("dead-halt#7", 1500), ("dead-halt#8", 6400),
        ("sustained-1", 370), ("sustained-2", 750)]
    else
      [("one-sided", 480), ("fenced", 50), ("one-ink", 17), ("pushdown", 22),
        ("sustained-3", 2400), ("dead-halt-20", 35000), ("frontier", 26), ("absorb", 26),
        ("first-visit", 50), ("one-turn", 61), ("window-cell", 760), ("window-1", 1240),
        ("window-2", 10000), ("window-3", 50000), ("dead-halt#0", 58), ("dead-halt#1", 80),
        ("dead-halt#2", 116), ("dead-halt#3", 180), ("dead-halt#4", 202), ("dead-halt#5", 274),
        ("dead-halt#6", 541), ("dead-halt#7", 2000), ("dead-halt#8", 6400),
        ("sustained-1", 567), ("sustained-2", 1180)]
  ⟨(labels m).map fun l => (tbl.lookup l).getD 1000,
    (if m ≤ 3 then [("T", 211), ("W", 400), ("C", 355), ("S", 3010)]
    else [("T", 286), ("W", 600), ("C", 663), ("S", 26000)]) ++
      [("walk/kb", 799), ("trail/kb", 1120)],
    if m ≤ 3 then 5590 else 6588, if m ≤ 3 then 14 else 12⟩

def Costs.lines (m : Nat) (c : Costs) : String :=
  let ls := labels m
  String.join ((List.range c.route.size).map fun i => s!"{ls[i]!}\t{c.route[i]!}\n") ++
    String.join (c.wit.map fun (t, u) => s!"{t}\t{u}\n") ++
    s!"rank/kb\t{c.rankKB}\nrow\t{c.row}\n"

/-- The default costs, with those of the files `costs` in their place: lines
    of a label of a route, a letter of a witness, `rank/kb` or `row`, a tab
    and a cost. -/
def readCosts (m : Nat) (o : Opts) : IO Costs := do
  let mut c := defaultCosts m
  let ls := labels m
  for path in o.files "costs" do
    for line in (← IO.FS.readFile path).splitOn "\n" do
      match line.splitOn "\t" with
      | [k, v] =>
        let u := (strip v).toNat!
        if k == "rank/kb" then c := { c with rankKB := u }
        else if k == "row" then c := { c with row := u }
        else match ls.idxOf? k with
          | some i => c := { c with route := c.route.setIfInBounds i u }
          | none => c := { c with wit := (k, u) :: c.wit.filter (·.1 != k) }
      | _ => pure ()
  return c

/-! ## The plan -/

/-- What a table passes by: the place of a route, the letter of a witness,
    or `-`. The cheapest that accepts it. -/
def bestKind {m : Nat} (costs : Costs) (M : TM m 2) : String :=
  let L : List (Route m 2) := Decidability.M4N2.checkRoutes
  let cands : List (Nat × (Unit → Bool) × String) :=
    (L.zipIdx.map fun (R, i) =>
        (costs.route.getD i 1000, (fun (_ : Unit) => R.test M), toString i)) ++
      (wkinds m).map fun k =>
        (costs.witness k.tag, (fun (_ : Unit) => (k.find M).isSome), k.tag)
  let sorted := (cands.filter (·.1 < never)).mergeSort fun a b => a.1 ≤ b.1
  match sorted.find? fun c => c.2.1 () with
  | some c => c.2.2
  | none => "-"

def planLine (m : Nat) [NeZero m] (costs : Costs) (W : Nat) (x : Nat × Nat) : String :=
  let M := ofCode m 2 x.2
  s!"{x.1 * W + x.2}\t{x.1}\t{x.2}\t{spec M}\t{bestKind costs M}"

/-- One line of a plan. -/
structure Row where
  key : Nat
  code : Nat
  spec : String
  kind : String
  deriving Inhabited

/-- The rows of a plan, read a line at a time: the plan of `(4, 2)` has ten
    million lines, and reading the file whole and splitting it overflowed
    the stack. -/
def readPlan (path : String) : IO (Array Row) := do
  let h ← IO.FS.Handle.mk path .read
  let mut out := #[]
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    match line.splitOn "\t" with
    | [k, _, c, s, r] => out := out.push ⟨k.toNat!, c.toNat!, s, strip r⟩
    | _ => pure ()
  return out

/-! ## Certificates and theorems, for any machine of an orbit -/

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

/-- What is on file: certificates by machine, each with the length of its
    line, and theorems by machine, each a decider, a proof and a module. The
    certificates of the trail and walk families are kept apart, each a Lean
    term with its length. -/
structure Store where
  certs : Std.HashMap String (String × Nat) := {}
  proved : Array (String × String × String × String) := #[]
  trail : Std.HashMap String (String × Nat) := {}
  walk : Std.HashMap String (String × Nat) := {}
  /-- The lines of the certificate files, by machine, as they were read. -/
  certLines : Std.HashMap String String := {}
  /-- Machines whose witnesses are not to be used (`drop=`): their tables
      become holes. -/
  drop : Std.HashSet String := {}

/-- Lines of a machine in standard format, a tab and a term, as
    `decidability/docket4x2/enumcerts.py` writes them. -/
def readTerms (paths : List String) : IO (Std.HashMap String (String × Nat)) := do
  let mut out : Std.HashMap String (String × Nat) := {}
  for path in paths do
    for line in (← IO.FS.readFile path).splitOn "\n" do
      if line.startsWith "#" then continue
      match line.splitOn "\t" with
      | [s, t] => out := out.insert (strip s) (t, t.length)
      | _ => pure ()
  return out

def readStore (m : Nat) (o : Opts) : IO Store := do
  let mut st : Store := {}
  for path in o.files "certs" do
    for line in (← IO.FS.readFile path).splitOn "\n" do
      if line.startsWith "#" then continue
      let fields := line.splitOn "\t"
      match fields.head?, certTerm m 2 fields with
      | some s, some t =>
        st := { st with certs := st.certs.insert s (t, line.length),
                        certLines := st.certLines.insert s line }
      | _, _ => pure ()
  for path in o.files "proved" do
    for line in (← IO.FS.readFile path).splitOn "\n" do
      if line.startsWith "#" then continue
      match line.splitOn "\t" with
      | [s, d, t, md] => st := { st with proved := st.proved.push (s, d, t, strip md) }
      | _ => pure ()
  for path in o.files "drop" do
    for line in (← IO.FS.readFile path).splitOn "\n" do
      if line.startsWith "#" then continue
      match line.splitOn "\t" with
      | s :: _ => if strip s ≠ "" then st := { st with drop := st.drop.insert (strip s) }
      | [] => pure ()
  return { st with trail := ← readTerms (o.files "trail"), walk := ← readTerms (o.files "walk") }

/-- A witness for another machine of the orbit, as a `via`. -/
def viaTerm (g : Option Sym) (w : String) : String :=
  match g with
  | none => w
  | some g => s!".via {natList g.st} {natList g.stInv} {g.flip} ({w})"

/-- What one row comes to in a chunk: its hint, what is filed for it, its
    weight, and if it is a hole the reason. -/
structure Out where
  hint : Nat
  entry : Option String := none
  weight : Nat
  hole : Option String := none
  /-- What the row passes by: the label of a route, the letter of a searched
      witness, or `rank`, `trail`, `walk` or `filed`. -/
  how : String := ""
  /-- For a hole whose only certificate is too heavy, the machine of the
      orbit that certificate is for. -/
  heavy : Option String := none
  /-- Modules the chunk has to import for this row: a theorem's. -/
  imports : List String := []

def rowOut (m : Nat) [NeZero m] (costs : Costs) (st : Store) (heavy : Nat) (r : Row) : Out :=
  let nroutes := (Decidability.M4N2.checkRoutes : List (Route m 2)).length
  let M := ofCode m 2 r.code
  let wit (how : String) (w : Option String) (cost : Nat) : Out :=
    match w with
    | some w =>
      { hint := nroutes, entry := some s!"({r.code}, {w})", weight := cost + costs.row, how }
    | none =>
      { hint := nroutes + 1, weight := costs.row, hole := some "witness-not-found", how := "hole" }
  if st.drop.contains r.spec then
    { hint := nroutes + 1, weight := costs.row, hole := some "dropped", how := "hole" }
  else
  match (wkinds m).find? (·.tag == r.kind) with
  | some k => wit k.tag (k.find M) (costs.witness k.tag)
  | none =>
  match r.kind with
  | "-" =>
    -- The machines of the orbit, the table itself first.
    let orbit : List (Option Sym × TM m 2) :=
      (none, M) :: (syms m 2).map fun g => (some g, tabulate ((g.toSymmetry m 2).onTM M))
    let specs := orbit.map fun (g, M') => (g, M', spec M')
    -- A theorem, carried in the witness (`Witness.thm`), with its module.
    let filed := specs.findSome? fun (g, M', s) =>
      (st.proved.find? fun p => p.1 == s).map fun (_, _, t, md) =>
        ("filed", viaTerm g s!"Decidability.M4N2.Witness.ofThm {t} {M'.code} (by decide +kernel)",
          2000, [md])
    -- A certificate of each kind on file for a machine of the orbit, with its
    -- cost; a certificate of `Cell` heavier than `heavy` bytes is not taken.
    let found (how : String) (tbl : Std.HashMap String (String × Nat)) (ctor : String)
        (perKB : Nat) (cap : Nat) : Option (String × String × Nat × List String) :=
      specs.findSome? fun (g, _, s) =>
        (tbl.get? s).bind fun (t, len) =>
          if len > cap then none else some (how, viaTerm g s!"{ctor} {t}", len * perKB / 1000, [])
    let cands := [filed,
      found "rank" st.certs ".rank" costs.rankKB heavy,
      found "walk" st.walk ".walk" (costs.witness "walk/kb") never,
      found "trail" st.trail ".trail" (costs.witness "trail/kb") never].filterMap id
    match cands.foldl (fun (best : Option (String × String × Nat × List String)) c =>
        match best with
        | some b => if c.2.2.1 < b.2.2.1 then some c else some b
        | none => some c) none with
    | some (how, w, cost, imps) => { wit how (some w) cost with imports := imps }
    | none =>
      let heavyLen := specs.findSome? fun (_, _, s) => (st.certs.get? s).map fun c => (s, c.2)
      match heavyLen with
      | some (s, len) =>
        { hint := nroutes + 1, weight := costs.row, hole := some s!"heavy-certificate\t{len}",
          how := "hole", heavy := some s }
      | none => { hint := nroutes + 1, weight := costs.row, hole := some "no-certificate", how := "hole" }
  | k => { hint := k.toNat!, weight := costs.route.getD k.toNat! 1000 + costs.row,
           how := (labels m).getD k.toNat! k }

/-! ## Emission -/

def header (imports : List String) (title body : String) (module : String) : String :=
  String.join (imports.map fun i => s!"import {i}\n") ++
    s!"\n/-!\n# {title}\n\n{body}\n-/\n\nnamespace {module}\n"

def modulePath (root module : String) : System.FilePath :=
  ((module.splitOn ".").foldl (fun (p : System.FilePath) (part : String) => p / part)
    (System.FilePath.mk root)).withExtension "lean"

/-- Write a module, unless the file already holds the same text: Lake then
    has nothing to rebuild for it. -/
def writeModule (root module text : String) : IO Unit := do
  let path := modulePath root module
  if let some dir := path.parent then IO.FS.createDirAll dir
  if ← path.pathExists then
    if (← IO.FS.readFile path) == text then return
  IO.FS.writeFile path text

/-- The rows of the plan in the ranges, by a tail call the compiler makes a
    loop. -/
def keepRows (ranges : List (Nat × Nat)) (plan : Array Row) (i : Nat) (acc : Array Row) :
    Array Row :=
  if h : i < plan.size then
    let r := plan[i]
    keepRows ranges plan (i + 1)
      (if ranges.any fun (rlo, rhi) => rlo ≤ r.key && r.key < rhi then acc.push r else acc)
  else acc
termination_by plan.size - i

/-- One chunk to write: where it ends, whether it is a gap, and its rows. -/
structure Piece where
  hi : Nat
  gap : Bool
  rows : Array (Row × Out)

/-- The chunks of the rows of keys in `[rlo, rhi)`, each ending before its
    rows weigh more than `maxWeight`, after `pieces`. -/
def cutRange (outs : Array (Row × Out)) (rlo rhi maxWeight : Nat) (i : Nat)
    (cur : Array (Row × Out)) (w : Nat) (pieces : Array Piece) : Array Piece :=
  if h : i < outs.size then
    let x := outs[i]
    if x.1.key < rlo || rhi ≤ x.1.key then cutRange outs rlo rhi maxWeight (i + 1) cur w pieces
    else if !cur.isEmpty && w + x.2.weight > maxWeight then
      cutRange outs rlo rhi maxWeight (i + 1) #[x] x.2.weight (pieces.push ⟨x.1.key, false, cur⟩)
    else cutRange outs rlo rhi maxWeight (i + 1) (cur.push x) (w + x.2.weight) pieces
  else pieces.push ⟨rhi, false, cur⟩
termination_by outs.size - i

/-- The chunks that end where `cs` says (the rows of a gap are left out),
    from cut `c` and row `i` on. -/
def cutAt (outs : Array (Row × Out)) (cs : Array (Nat × Bool)) (c i : Nat)
    (cur : Array (Row × Out)) (pieces : Array Piece) : Array Piece :=
  if hc : c < cs.size then
    let (chi, cgap) := cs[c]
    if h : i < outs.size then
      if outs[i].1.key < chi then
        cutAt outs cs c (i + 1) (if cgap then cur else cur.push outs[i]) pieces
      else cutAt outs cs (c + 1) i #[] (pieces.push ⟨chi, cgap, cur⟩)
    else cutAt outs cs (c + 1) i #[] (pieces.push ⟨chi, cgap, cur⟩)
  else pieces
termination_by (cs.size - c, outs.size - i)

/-- The heavy certificates the rows ask for, each once, in row order. -/
def heavyLines (outs : Array (Row × Out)) (lines : Std.HashMap String String) (i : Nat)
    (seen : Std.HashSet String) (acc : Array String) : Array String :=
  if h : i < outs.size then
    match outs[i].2.heavy.bind lines.get? with
    | some l =>
      if seen.contains l then heavyLines outs lines (i + 1) seen acc
      else heavyLines outs lines (i + 1) (seen.insert l) (acc.push l)
    | none => heavyLines outs lines (i + 1) seen acc
  else acc
termination_by outs.size - i

def emit (m : Nat) [NeZero m] (o : Opts) (plan : Array Row) (root module : String) :
    IO UInt32 := do
  let n := 2
  let costs ← readCosts m o
  let st ← readStore m o
  let maxWeight := o.nat "weight" 150000
  let groupSize := max 1 (o.nat "group" 200)
  let heavy := o.nat "heavy" 60000
  let all := total m n
  let ranges := o.ranges all
  let W := s!"Decidability.M4N2.Witness {m}"
  -- The rows of the ranges, worked out on several threads.
  -- `Array.filter` over the ten million rows of `(4, 2)` overflowed the
  -- stack in compiled code; `keepRows` is a loop.
  let plan := keepRows ranges plan 0 #[]
  let threads := max 1 (o.nat "threads" 8)
  let per := plan.size / threads + 1
  let tasks := (List.range threads).map fun t =>
    Task.spawn fun _ => (plan.extract (t * per) ((t + 1) * per)).map fun r =>
      (r, rowOut m costs st heavy r)
  let outs : Array (Row × Out) := tasks.foldl (fun acc t => acc ++ t.get) #[]
  -- Cut into chunks, range by range, with gaps between the ranges; or where
  -- the file of `cuts=` says, so that a second emission with more witnesses
  -- changes only the chunks whose rows change.
  let cuts : Option (Array (Nat × Bool)) ← match o.kv.get? "cuts" with
    | some path => do
      let mut cs := #[]
      for line in (← IO.FS.readFile path).splitOn "\n" do
        match line.splitOn "\t" with
        | [h, g] => cs := cs.push (h.toNat!, strip g == "gap")
        | _ => pure ()
      pure (some cs)
    | none => pure none
  let mut pieces : Array Piece := #[]
  let mut done := 0
  -- The loops over the rows are tail calls (`cutAt`, `cutRange`): `for` over
  -- the ten million rows of `(4, 2)` overflowed the stack in compiled code.
  if let some cs := cuts then
    pieces := cutAt outs cs 0 0 #[] #[]
    done := all
  for (rlo, rhi) in (if cuts.isSome then [] else ranges) do
    if done < rlo then pieces := pieces.push ⟨rlo, true, #[]⟩
    pieces := cutRange outs rlo rhi maxWeight 0 #[] 0 pieces
    done := rhi
  if done < all then pieces := pieces.push ⟨all, true, #[]⟩
  let other := s!"Emitted with `{module}`, which gives the command. Do not edit by hand."
  let footer := s!"\nend {module}\n"
  -- Theorems filed. Rows with a theorem carry it (`Witness.thm`), so the list
  -- `proved` of the kind `filed` is empty and the chunks do not depend on it.
  let st := { st with proved := #[] }
  let provedText :=
    "\n/-- The machines decided by a theorem of their own, each code with its decider. -/\n" ++
    s!"def proved : List (Nat × (Fin {m} → Utmost.Tape {n} → Bool)) := [" ++
    ",".intercalate (st.proved.toList.map fun (s, d, _, _) =>
      s!"\n  /- {s} -/ ({(ofSpec m s).code}, {d})") ++ "]\n\n" ++
    s!"set_option maxRecDepth {8 * st.proved.size + 1000} in\n" ++
    "/-- Each of those deciders is right for its machine. -/\n" ++
    "theorem proved_ok : Utmost.Cell.Proved proved :=\n" ++
    String.join (st.proved.toList.map fun (_, _, t, _) => s!"  .cons {t} (by decide +kernel) <|\n") ++
    "  .nil\n"
  writeModule root s!"{module}.Proved" <|
    header ("Utmost.Cell" :: (st.proved.toList.map fun p => p.2.2.2).eraseDups)
      s!"Machines of the class ({m}, {n}) decided by theorems of their own" other module ++
    provedText ++ footer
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
    s!"abbrev routes : List (Utmost.Route {m} {n}) := Decidability.M4N2.checkRoutes\n\n" ++
    "/-- The witnesses, with the theorems filed. -/\n" ++
    s!"abbrev kind : Utmost.Enum.Kind {m} {n} ({W}) := Decidability.M4N2.kind proved\n"
  writeModule root s!"{module}.Syms" <|
    header ["Decidability.M4N2.Witness", s!"{module}.Proved"]
      s!"Symmetries of the class ({m}, {n})" other module ++ symsText ++ footer
  -- Chunks.
  let mut lo := 0
  let mut k := 0
  let mut holes : Array String := #[]
  let mut bounds : Array (Nat × Nat) := #[]
  let mut bytes := 0
  for pc in pieces do
    let hints := pc.rows.toList.map fun x => toString x.2.hint
    let entries := pc.rows.toList.filterMap fun x => x.2.entry.map fun e => s!"\n  /- {x.1.spec} -/ {e}"
    let hs := pc.rows.toList.filter (·.2.hole.isSome)
    for x in hs do holes := holes.push s!"{x.1.spec}\t{x.1.code}\t{x.2.hole.getD ""}"
    let wsum := pc.rows.foldl (fun acc x => acc + x.2.weight) 0
    let text :=
      "\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n" ++
      (if pc.gap then s!"/-- Keys {lo} to {pc.hi - 1}, a gap: nothing is checked. -/\n"
      else s!"/-- Keys {lo} to {pc.hi - 1}: {pc.rows.size} tables of weight {wsum}, " ++
        s!"{entries.length} of them with a witness, {hs.length} holes. -/\n") ++
      s!"def chunk{k} : Utmost.Enum.Chunk ({W}) := ⟨{pc.hi}, {pc.gap},\n  [" ++
      ", ".intercalate hints ++ "],\n  [" ++
      ",".intercalate entries ++ (if entries.isEmpty then "" else "\n  ") ++ "],\n  " ++
      natList (hs.map (·.1.code)) ++ "⟩\n\n" ++
      "set_option maxHeartbeats 0 in\n" ++
      s!"theorem chunk{k}_check :\n    Utmost.Enum.Chunk.check dsyms routes kind {lo} chunk{k} = true := by\n" ++
      "  decide +kernel\n"
    let imps := (pc.rows.toList.flatMap (·.2.imports)).eraseDups
    let full := header (s!"{module}.Syms" :: imps)
      s!"Tables of the core of the class ({m}, {n}), chunk {k}" other module ++ text ++ footer
    bytes := bytes + full.length
    writeModule root s!"{module}.Part{k}" full
    bounds := bounds.push (lo, pc.hi)
    lo := pc.hi
    k := k + 1
  -- Groups.
  let ngroups := (pieces.size + groupSize - 1) / groupSize
  for g in [0:ngroups] do
    let a := g * groupSize
    let b := min pieces.size (a + groupSize)
    let names := (List.range (b - a)).map fun i => s!"chunk{a + i}"
    let glo := bounds[a]!.1
    let ghi := bounds[b - 1]!.2
    let text :=
      s!"\n/-- The chunks {a} to {b - 1}, keys {glo} to {ghi - 1}. -/\n" ++
      s!"def group{g} : List (Utmost.Enum.Chunk ({W})) := [\n  " ++
      ",\n  ".intercalate names ++ "]\n\n" ++
      s!"set_option maxRecDepth {8 * groupSize + 1000} in\n" ++
      s!"theorem group{g}_covered : Utmost.Enum.Covered dsyms routes kind {glo} group{g} :=\n" ++
      String.join (names.map fun nm => s!"  .cons {nm}_check <|\n") ++ "  .nil\n\n" ++
      s!"theorem group{g}_upTo : Utmost.Enum.upTo {glo} group{g} = {ghi} := by decide +kernel\n"
    writeModule root s!"{module}.Group{g}" <|
      header ((List.range (b - a)).map fun i => s!"{module}.Part{a + i}")
        s!"Tables of the core of the class ({m}, {n}), group {g}" other module ++ text ++ footer
  -- Assembly.
  let nwit := pieces.foldl (fun acc pc => pc.rows.foldl (fun a x =>
    if x.2.entry.isSome then a + 1 else a) acc) 0
  let gnames := (List.range ngroups).map fun g => s!"group{g}"
  let closed := holes.isEmpty && pieces.all (!·.gap)
  let assembly :=
    "\n/-- The whole walk, in key order. -/\n" ++
    s!"def chunks : List (Utmost.Enum.Chunk ({W})) :=\n  " ++
    " ++ (".intercalate gnames ++ String.ofList (List.replicate (ngroups - 1) ')') ++ "\n\n" ++
    s!"set_option maxRecDepth {8 * ngroups + 1000} in\n" ++
    "theorem covered : Utmost.Enum.Covered dsyms routes kind 0 chunks :=\n" ++
    String.join ((gnames.take (ngroups - 1)).map fun nm =>
      s!"  Utmost.Enum.Covered.join {nm}_covered {nm}_upTo <|\n") ++
    s!"  group{ngroups - 1}_covered\n\n" ++
    s!"set_option maxRecDepth {8 * ngroups + 1000} in\n" ++
    "theorem upTo_chunks :\n    Utmost.Enum.upTo 0 chunks =\n" ++
    s!"      ({m} + 1) ^ ({m} * {n}) * Utmost.Cell.radix {m} {n} ^ ({m} * {n}) :=\n" ++
    "  Eq.trans (\n" ++
    String.join ((gnames.take (ngroups - 1)).map fun nm =>
      s!"    Utmost.Enum.upTo_join {nm}_upTo <|\n") ++
    s!"    group{ngroups - 1}_upTo) (by decide +kernel)\n"
  let about :=
    s!"Emitted by `lake exe enum emit {m} …`. Do not edit by hand.\n\n" ++
    s!"The walk of `Utmost.Enum.sweep` over the class ({m}, {n}), {ranges.length} range(s) of keys, in\n" ++
    s!"{pieces.size} chunks and {ngroups} groups: {plan.size} tables, " ++
    s!"{nwit} of them with a witness,\n{holes.size} holes." ++
    (if closed then " Nothing is left open." else " Not closed: there is a gap or a hole.")
  writeModule root module <|
    header ((List.range ngroups).map fun g => s!"{module}.Group{g}")
      s!"Tables of the core of the class ({m}, {n})" about module ++ assembly ++ footer
  let closedPath := modulePath root s!"{module}.Closed"
  if closed then
    writeModule root s!"{module}.Closed" <|
      header [module] s!"The table of the class ({m}, {n}) leaves nothing open" other module ++
      "\n/-- No chunk is a gap or lists a hole. -/\n" ++
      "theorem closed : Utmost.Enum.closedB chunks = true := by decide +kernel\n" ++ footer
  else if ← closedPath.pathExists then IO.FS.removeFile closedPath
  -- With no gap, the codes of the holes and the kernel's word that they are
  -- all that is open: the hypothesis of `Decidability.M4N2.Holes`.
  let holesPath := modulePath root s!"{module}.Holes"
  let holeCodes := pieces.toList.flatMap fun pc =>
    (pc.rows.toList.filter (·.2.hole.isSome)).map (·.1.code)
  if pieces.all (!·.gap) then
    writeModule root s!"{module}.Holes" <|
      header [module] s!"The tables the walk of the class ({m}, {n}) leaves open" other module ++
      s!"\n/-- The codes of the {holeCodes.length} tables the chunks list as holes, in key order. -/\n" ++
      "def holes : List Nat := " ++ natList holeCodes ++ "\n\n" ++
      "/-- No chunk is a gap. -/\n" ++
      "theorem gapFree : Utmost.Enum.gapFreeB chunks = true := by decide +kernel\n\n" ++
      "/-- Those are the holes of the chunks. -/\n" ++
      "theorem holes_eq : Utmost.Enum.holesOf chunks = holes := by decide +kernel\n" ++ footer
  else if ← holesPath.pathExists then IO.FS.removeFile holesPath
  if let some path := o.kv.get? "cuts-out" then
    IO.FS.writeFile path (String.join (pieces.toList.map fun pc =>
      s!"{pc.hi}\t{if pc.gap then "gap" else "rows"}\n"))
  match o.kv.get? "holes" with
  | some path => IO.FS.writeFile path (String.join (holes.toList.map (· ++ "\n")))
  | none => for h in holes do IO.println h
  -- The heavy certificates, as they were read, for `utmost rank … --split-out`.
  if let some path := o.kv.get? "heavy-out" then
    let lines := heavyLines outs st.certLines 0 {} #[]
    IO.FS.writeFile path (String.join (lines.toList.map (· ++ "\n")))
  let wtotal := pieces.foldl (fun acc pc => pc.rows.foldl (fun a x => a + x.2.weight) acc) 0
  let ntables := pieces.foldl (fun acc pc => acc + pc.rows.size) 0
  IO.eprintln s!"{ntables} tables in {pieces.size} chunks and {ngroups} groups; {holes.size} holes; weight {wtotal}, about {wtotal / 20000} CPU-seconds; {bytes} bytes of chunks"
  return 0

/-! ## Calibration -/

/-- A module with the kernel checks of some rows of one kind. -/
def probeText (m : Nat) (rows : List (Row × Out)) : String :=
  let W := s!"Decidability.M4N2.Witness {m}"
  let entries := rows.filterMap fun x => x.2.entry.map fun e => s!"\n  {e}"
  "import Decidability.M4N2.Witness\n\n" ++
  "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n" ++
  s!"def entries : List (Nat × {W}) := [" ++ ",".intercalate entries ++ "]\n\n" ++
  "set_option maxHeartbeats 0 in\n" ++
  s!"theorem probe : ([" ++ ", ".intercalate (rows.map fun x => s!"({x.2.hint}, {x.1.code})") ++
  s!"] : List (Nat × Nat)).all (fun x =>\n    Utmost.Enum.leafB (Decidability.M4N2.checkRoutes : " ++
  s!"List (Utmost.Route {m} 2))\n      (Decidability.M4N2.kind (m := {m}) []) entries [] x.1 x.2) = true := by\n" ++
  "  decide +kernel\n"

def timeLean (file : String) : IO Nat := do
  let t0 ← IO.monoMsNow
  let out ← IO.Process.output { cmd := "lake", args := #["env", "lean", file] }
  let t1 ← IO.monoMsNow
  if out.exitCode != 0 then IO.eprintln s!"{file} failed:\n{String.ofList (out.stdout.toList.take 400)}"
  return t1 - t0

def calibrate (m : Nat) [NeZero m] (o : Opts) (plan : Array Row) (dir : String) : IO UInt32 := do
  let costs ← readCosts m o
  let st ← readStore m o
  let count := o.nat "count" 24
  IO.FS.createDirAll dir
  let kinds := (plan.toList.map (·.kind)).eraseDups
  let ls := labels m
  let base := s!"{dir}/ProbeBase.lean"
  IO.FS.writeFile base (probeText m [])
  let mut probes : List (String × Nat × Nat × String) := []
  for k in kinds do
    let rows := plan.filter (·.kind == k)
    -- More rows of a cheap kind, so that its time stands out from the base.
    let cheap := match k.toNat? with
      | some i => costs.route.getD i 1000
      | none => 1000
    let count := if cheap < 100 then 20 * count else if cheap < 1000 then 4 * count
      else if k == "-" then 3 * count else count
    let step := max 1 (rows.size / max 1 count)
    let picked := ((List.range count).filterMap fun i => rows[i * step]?).map fun r =>
      (r, rowOut m costs st (o.nat "heavy" 60000) r)
    let picked := picked.filter (·.2.hole.isNone)
    -- The tables of the core, by the kind of certificate each is filed with.
    let buckets : List (String × List (Row × Out)) :=
      if k == "-" then
        (picked.map (·.2.how)).eraseDups.map fun h => (h, picked.filter (·.2.how == h))
      else [(k, picked)]
    for (b, ps) in buckets do
      if ps.isEmpty || b == "filed" then continue
      let file := s!"{dir}/Probe{if k == "-" then b else k}.lean"
      IO.FS.writeFile file (probeText m ps)
      let size := ps.foldl (fun acc x => acc + (x.2.entry.getD "").length) 0
      probes := probes ++ [(if k == "-" then b else k, ps.length, size, file)]
  let b0 ← timeLean base
  IO.eprintln s!"base {b0} ms"
  -- The probes run `jobs` at a time, one by default: Lean processes side by
  -- side slow each other down, and the times are wall times.
  let par := max 1 (o.nat "jobs" 1)
  let mut results : List (String × Nat × Nat × Except IO.Error Nat) := []
  let mut todo := probes
  while !todo.isEmpty do
    let batch := todo.take par
    todo := todo.drop par
    let mut tasks := []
    for (k, rows, size, file) in batch do
      tasks := tasks ++ [(k, rows, size, ← IO.asTask (timeLean file))]
    for (k, rows, size, t) in tasks do
      results := results ++ [(k, rows, size, t.get)]
  for (k, rows, size, r) in results do
    match r with
    | .ok ms =>
      let net := ms - b0
      IO.eprintln s!"{k}: {rows} rows, {size} bytes of witness, {net} ms"
      if k == "rank" || k == "walk" || k == "trail" then
        IO.println s!"{k}/kb\t{net * 20 * 1000 / max 1 size}"
      else if k == "filed" then pure ()
      else IO.println s!"{match k.toNat? with | some i => ls[i]! | none => k}\t{net * 20 / rows}"
    | .error e => IO.eprintln s!"{k}: {e}"
  return 0

/-! ## Commands -/

def usage : String :=
  "usage: enum count M | enum plan M [threads= step= lo= hi= costs=] | " ++
  "enum emit M PLAN ROOT MODULE [certs= proved= trail= walk= drop= weight= group= heavy= lo= hi= costs= holes= heavy-out= cuts= cuts-out= threads=] | " ++
  "enum calibrate M PLAN DIR [certs= trail= walk= count=] | enum costs M | enum key M SPEC... | enum orbit M SPEC..."

def run (m : Nat) [NeZero m] (cmd : String) (o : Opts) : IO UInt32 := do
  let n := 2
  let W := Cell.radix m n ^ (m * n)
  match cmd, o.pos with
  | "count", _ =>
    let ls := leaves m n 0 (total m n)
    IO.println s!"{ls.size} tables over {skeletons ls} skeletons"
    return 0
  | "costs", _ =>
    IO.print ((defaultCosts m).lines m)
    return 0
  | "plan", _ =>
    let costs ← readCosts m o
    let threads := o.nat "threads" 8
    let step := o.nat "step" 1
    let all := (o.ranges (total m n)).foldl (fun acc r => acc ++ leaves m n r.1 r.2) #[]
    let ls := if step ≤ 1 then all else
      ((List.range (all.size / step)).map fun i => all[i * step]!).toArray
    let per := ls.size / threads + 1
    let tasks := (List.range threads).map fun t =>
      Task.spawn fun _ => ((ls.extract (t * per) ((t + 1) * per)).map (planLine m costs W))
    let out ← IO.getStdout
    for t in tasks do
      for line in t.get do out.putStrLn line
    return 0
  | "key", specs =>
    for sp in specs do
      let M := ofSpec m sp
      let forms := (M :: (syms m n).map fun g => tabulate ((g.toSymmetry m n).onTM M)).filter
        fun M' => Enum.normalB M'
      match forms.foldl (fun (best : Option (TM m 2)) M' =>
          match best with
          | some b => if Enum.key M' < Enum.key b then some M' else some b
          | none => some M') none with
      | some L => IO.println s!"{Enum.key L}\t{L.code}\t{spec L}\t{sp}"
      | none => IO.println s!"-\t-\t-\t{sp}"
    return 0
  | "orbit", specs =>
    for sp in specs do
      let M := ofSpec m sp
      IO.println (" ".intercalate
        (spec M :: (syms m n).map fun g => spec (tabulate ((g.toSymmetry m n).onTM M))))
    return 0
  | "emit", [plan, root, module] => emit m o (← readPlan plan) root module
  | "calibrate", [plan, dir] => calibrate m o (← readPlan plan) dir
  | _, _ =>
    IO.eprintln usage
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
      EnumTool.run m cmd (EnumTool.parseOpts rest)
  | _ =>
    IO.eprintln EnumTool.usage
    return 2
