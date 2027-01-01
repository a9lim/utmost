import Utmost.Macro
import Utmost.Rank

/-!
# Recursive scans on words, ranked by a weighted automaton

Many hand proofs of `(4, 2)` holes have the same skeleton. A *scan* starts in a fixed state
on the first cell of a right word `w` with fixed cells `lam` to its left, and returns when the
head first crosses back over its left boundary. The state on return is the scan's *phase* `q`,
and the cells right of the boundary are then a fixed word `rho q` followed by an *answer* `y`.
A scan of `i :: w` reads a few cells, calls scans on words built from what it has read and from
earlier answers, and either returns, halts or reaches a set the caller already knows settles.
Induction on a measure of `w` then shows that every scan ends, and a separate argument takes
the returns to the rest of the tape.

This module makes the skeleton data.

- `Prog` is a scan's rules as a tree: `read` a cell of the current word, `call` a scan on a
  fixed word followed by the current word and continue by its phase with its answer as the
  current word, `jump` to a scan of such a word whose outcome is this one's (a restart on the
  same left tape), `ret` a phase with a fixed word prefixed to the current word, `stop`, or
  `none` where no word arrives. `Ev` is its meaning on words, with no machine in it.
- `check` is a *weighted automaton* ranking: an automaton reads a word from its far end, each
  cell costs a weight that depends on the automaton's state, and a table gives for each phase,
  input state and answer state either `none` (that triple never happens) or a bound `d` with
  `cost answer + d ≤ cost input`. A negative `d` lets an answer cost more than its input. The
  check is a finite walk over the tree with automaton states in place of words. `bound` says
  returns respect the table, and `total` that every word has an outcome when calls and jumps
  are on words of smaller *measure*, the cost plus a bonus for the automaton's state of the
  whole word.
- `link` replays each rule on the machine with `Macro`'s symbolic executor, the current word
  and the caller's left tape as free tails. `link_sound` turns an outcome into a run: a return
  reaches the caller's `back`, a stop reaches `S` (a halt, or one of the configurations `E` the
  caller has proved settle).

So a scan proof is a `Prog` with step counts, an automaton with a table, and two
`decide +kernel` checks. The table is found by a linear program over the weights and bounds
(`decidability/docket4x2/calls/`); with zero weights and `strict := false` the same check
proves regular invariants of the returns, such as a parity.
-/

namespace Utmost
namespace Calls

open Macro

/-! ## Programs and their meaning on words -/

/-- A scan's rules. The numbers are machine steps, used only by `link`: from the point before
    the instruction to the call's start, to the last cell before the return's final step left,
    or to a halt or a configuration of `E`. -/
inductive Prog (r p n : Nat) where
  /-- Read the first cell of the current word, which becomes the rest; `e` if it is empty. -/
  | read (f : Fin n → Prog r p n) (e : Prog r p n)
  /-- Return phase `q` with answer `pre ++ x`, `x` the current word. -/
  | ret (q : Fin p) (pre : List (Fin n)) (k : Nat)
  /-- The run settles. -/
  | stop (k : Nat)
  /-- Scan `pre ++ x` in frame `j` with `ctx` between the callee's `lam` and the caller's left
      tape, then continue by the callee's phase with its answer as the current word. -/
  | call (j : Fin r) (pre ctx : List (Fin n)) (k : Nat) (next : Fin p → Prog r p n)
  /-- Scan `pre ++ x` in frame `j` on the same left tape; its outcome is this one's. -/
  | jump (j : Fin r) (pre : List (Fin n)) (k : Nat)
  /-- No word reaches this point (a continuation for a phase the call never returns). -/
  | none

/-- What a scan does: settle, or return a phase and an answer. -/
inductive Out (p n : Nat) where
  | stop
  | ret (q : Fin p) (y : List (Fin n))

variable {m n p a r : Nat}

/-- `Ev G pr x o`: the rules `pr` on current word `x` give `o`, calls to frame `j` going to
    `G j`. -/
inductive Ev (G : Fin r → Prog r p n) : Prog r p n → List (Fin n) → Out p n → Prop where
  | nil {f e o} : Ev G e [] o → Ev G (.read f e) [] o
  | cons {f e i w o} : Ev G (f i) w o → Ev G (.read f e) (i :: w) o
  | ret {q pre k x} : Ev G (.ret q pre k) x (.ret q (pre ++ x))
  | stop {k x} : Ev G (.stop k) x .stop
  | callStop {j pre ctx k next x} : Ev G (G j) (pre ++ x) .stop →
      Ev G (.call j pre ctx k next) x .stop
  | callRet {j pre ctx k next x q y o} : Ev G (G j) (pre ++ x) (.ret q y) → Ev G (next q) y o →
      Ev G (.call j pre ctx k next) x o
  | jump {j pre k x o} : Ev G (G j) (pre ++ x) o → Ev G (.jump j pre k) x o

/-! ## Weighted automata -/

/-- An automaton read from the far end of a word, from `z0`, the cost of each cell by the
    state of the part beyond it, and a bonus by the state of the whole word (in the measure
    that calls and jumps must lower, not in the cost the table bounds). -/
structure Auto (n a : Nat) where
  z0 : Fin a
  δ : Fin n → Fin a → Fin a
  wt : Fin n → Fin a → Nat
  bonus : Fin a → Nat := fun _ => 0

namespace Auto

variable (A : Auto n a)

def color : List (Fin n) → Fin a
  | [] => A.z0
  | i :: w => A.δ i (color w)

def cost : List (Fin n) → Nat
  | [] => 0
  | i :: w => cost w + A.wt i (A.color w)

/-- The state after a fixed word read onto state `c`. -/
def colorOf : List (Fin n) → Fin a → Fin a
  | [], c => c
  | i :: u, c => A.δ i (colorOf u c)

/-- The cost of a fixed word read onto state `c`. -/
def costOf : List (Fin n) → Fin a → Nat
  | [], _ => 0
  | i :: u, c => costOf u c + A.wt i (A.colorOf u c)

theorem color_append (u x : List (Fin n)) : A.color (u ++ x) = A.colorOf u (A.color x) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, color, colorOf, ih]

theorem cost_append (u x : List (Fin n)) :
    A.cost (u ++ x) = A.cost x + A.costOf u (A.color x) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    simp only [List.cons_append, cost, costOf, ih, color_append, Nat.add_assoc]

end Auto

/-- For each phase, input state and answer state: `none` if it never happens, or a bound `d`
    with `cost answer + d ≤ cost input`. -/
abbrev Table (p a : Nat) := Fin p → Fin a → Fin a → Option Int

/-- A table for each frame, the input states each frame is entered on, and for each frame an
    offset added to the measure of its scans. -/
structure Credits (r p a : Nat) where
  T : Fin r → Table p a
  entry : Fin r → Fin a → Bool := fun _ _ => true
  off : Fin r → Nat := fun _ => 0

/-- A call or jump to frame `j` on `pre ++ x`, from the current word `x` of state `c` in a scan
    of frame `i` whose input has state `ci`, lowers the measure. -/
def lower (A : Auto n a) (C : Credits r p a) (i : Fin r) (ci : Fin a) (j : Fin r)
    (pre : List (Fin n)) (c : Fin a) (D : Int) : Bool :=
  decide ((A.costOf pre c : Int) + A.bonus (A.colorOf pre c) + C.off j <
    D + A.bonus ci + C.off i)

/-- The walk over the rules of frame `i` with automaton states for words. `ci` is the state of
    the scan's input, `c` that of the current word, and `D` a lower bound on how much less the
    current word costs than the input. With `strict`, calls and jumps lower the measure. -/
def ok (A : Auto n a) (C : Credits r p a) (strict : Bool) (i : Fin r) (ci : Fin a) :
    Prog r p n → Fin a → Int → Bool
  | .read f e, c, D =>
    ((c != A.z0) || ok A C strict i ci e c D) &&
      allFin n fun b => allFin a fun c' =>
        (A.δ b c' != c) || ok A C strict i ci (f b) c' (D + A.wt b c')
  | .ret q pre _, c, D =>
    match C.T i q ci (A.colorOf pre c) with
    | some d => decide ((A.costOf pre c : Int) + d ≤ D)
    | none => false
  | .stop _, _, _ => true
  | .none, _, _ => false
  | .call j pre _ _ next, c, D =>
    C.entry j (A.colorOf pre c) && (!strict || lower A C i ci j pre c D) &&
      allFin p fun q => allFin a fun cy =>
        match C.T j q (A.colorOf pre c) cy with
        | none => true
        | some d => ok A C strict i ci (next q) cy (D - A.costOf pre c + d)
  | .jump j pre _, c, D =>
    C.entry j (A.colorOf pre c) && (!strict || lower A C i ci j pre c D) &&
      allFin p fun q => allFin a fun cy =>
        match C.T j q (A.colorOf pre c) cy with
        | none => true
        | some d1 =>
          match C.T i q ci cy with
          | some d => decide (d ≤ d1 + D - A.costOf pre c)
          | none => false

/-- The ranking: the walk passes in every frame from every input state it is entered on. -/
def check (A : Auto n a) (C : Credits r p a) (strict : Bool) (G : Fin r → Prog r p n) : Bool :=
  allFin r fun i => allFin a fun c => !C.entry i c || ok A C strict i c (G i) c 0

section Rank

variable {A : Auto n a} {C : Credits r p a} {strict : Bool} {G : Fin r → Prog r p n}

theorem check_root (hG : check A C strict G = true) {i : Fin r} {c : Fin a}
    (hc : C.entry i c = true) : ok A C strict i c (G i) c 0 = true := by
  have := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hG i) c
  simp only [hc, Bool.not_true, Bool.false_or] at this
  exact this

theorem bound_aux (hG : check A C strict G = true) :
    ∀ {pr x o}, Ev G pr x o → ∀ i ci (D W : Int), ok A C strict i ci pr (A.color x) D = true →
      (A.cost x : Int) + D ≤ W → ∀ q y, o = .ret q y →
      ∃ d, C.T i q ci (A.color y) = some d ∧ (A.cost y : Int) + d ≤ W := by
  intro pr x o h
  induction h with
  | nil _ ih =>
    intro i ci D W hok hW
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
    exact ih i ci D W (hok.1.resolve_left (by simp [Auto.color])) hW
  | @cons f e b w o _ ih =>
    intro i ci D W hok hW
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
    have := (allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hok.2 b)) (A.color w)
    simp only [Auto.color, bne_self_eq_false, Bool.false_or] at this
    exact ih i ci _ W this (by simp only [Auto.cost] at hW; omega)
  | @ret q pre k x =>
    intro i ci D W hok hW q' y e
    simp only [Out.ret.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [ok] at hok
    rw [Auto.color_append, Auto.cost_append]
    split at hok
    · rename_i d hd
      exact ⟨d, hd, by simp only [decide_eq_true_eq] at hok; omega⟩
    · exact absurd hok (by simp)
  | stop => intro _ _ _ _ _ _ _ _ e; cases e
  | callStop => intro _ _ _ _ _ _ _ _ e; cases e
  | @callRet j pre ctx k next x q y o _ _ ih1 ih2 =>
    intro i ci D W hok hW q' y' e
    simp only [ok, Bool.and_eq_true] at hok
    have he : C.entry j (A.color (pre ++ x)) = true := by rw [Auto.color_append]; exact hok.1.1
    obtain ⟨d1, hd1, hle1⟩ := ih1 j (A.color (pre ++ x)) 0 (A.cost (pre ++ x))
      (check_root hG he) (by simp) q y rfl
    have hn := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hok.2 q) (A.color y)
    rw [← Auto.color_append, hd1] at hn
    rw [Auto.cost_append] at hle1
    exact ih2 i ci _ W hn (by omega) q' y' e
  | @jump j pre k x o _ ih =>
    intro i ci D W hok hW q y e
    simp only [ok, Bool.and_eq_true] at hok
    have he : C.entry j (A.color (pre ++ x)) = true := by rw [Auto.color_append]; exact hok.1.1
    obtain ⟨d1, hd1, hle1⟩ := ih j (A.color (pre ++ x)) 0 (A.cost (pre ++ x))
      (check_root hG he) (by simp) q y e
    have hn := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hok.2 q) (A.color y)
    rw [← Auto.color_append, hd1] at hn
    simp only at hn
    rw [Auto.cost_append] at hle1
    split at hn
    · rename_i d hd
      exact ⟨d, hd, by simp only [decide_eq_true_eq] at hn; omega⟩
    · exact absurd hn (by simp)

/-- Every return of a scan of frame `i`, on a word it is entered on, respects that frame's
    table. -/
theorem bound (hG : check A C strict G = true) {i : Fin r} {w : List (Fin n)} {q : Fin p}
    {y : List (Fin n)} (hw : C.entry i (A.color w) = true) (h : Ev G (G i) w (.ret q y)) :
    ∃ d, C.T i q (A.color w) (A.color y) = some d ∧ (A.cost y : Int) + d ≤ A.cost w :=
  bound_aux hG h i _ 0 _ (check_root hG hw) (by simp) q y rfl

theorem total_aux (hG : check A C true G = true) :
    ∀ pr x i ci (D : Int) (W : Nat), ok A C true i ci pr (A.color x) D = true →
      (A.cost x : Int) + D ≤ W →
      (∀ j v, C.entry j (A.color v) = true →
        A.cost v + A.bonus (A.color v) + C.off j < W + A.bonus ci + C.off i →
        ∃ o, Ev G (G j) v o) →
      ∃ o, Ev G pr x o := by
  intro pr
  induction pr with
  | read f e ihf ihe =>
    intro x i ci D W hok hW hv
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
    match x with
    | [] =>
      obtain ⟨o, h⟩ := ihe [] i ci D W (hok.1.resolve_left (by simp [Auto.color])) hW hv
      exact ⟨o, .nil h⟩
    | b :: w =>
      have := (allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hok.2 b)) (A.color w)
      simp only [Auto.color, bne_self_eq_false, Bool.false_or] at this
      obtain ⟨o, h⟩ := ihf b w i ci _ W this (by simp only [Auto.cost] at hW; omega) hv
      exact ⟨o, .cons h⟩
  | ret q pre k => intro x _ _ _ _ _ _ _; exact ⟨_, .ret⟩
  | stop k => intro x _ _ _ _ _ _ _; exact ⟨_, .stop⟩
  | none => intro x i ci D W hok; simp [ok] at hok
  | call j pre ctx k next ih =>
    intro x i ci D W hok hW hv
    simp only [ok, lower, Bool.and_eq_true, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at hok
    have he : C.entry j (A.color (pre ++ x)) = true := by rw [Auto.color_append]; exact hok.1.1
    obtain ⟨o1, h1⟩ := hv j (pre ++ x) he
      (by rw [Auto.cost_append, Auto.color_append]; omega)
    match o1, h1 with
    | .stop, h1 => exact ⟨_, .callStop h1⟩
    | .ret q y, h1 =>
      obtain ⟨d1, hd1, hle1⟩ := bound hG he h1
      have hn := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hok.2 q) (A.color y)
      rw [← Auto.color_append, hd1] at hn
      rw [Auto.cost_append] at hle1
      obtain ⟨o, h2⟩ := ih q y i ci _ W hn (by omega) hv
      exact ⟨o, .callRet h1 h2⟩
  | jump j pre k =>
    intro x i ci D W hok hW hv
    simp only [ok, lower, Bool.and_eq_true, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at hok
    have he : C.entry j (A.color (pre ++ x)) = true := by rw [Auto.color_append]; exact hok.1.1
    obtain ⟨o, h⟩ := hv j (pre ++ x) he
      (by rw [Auto.cost_append, Auto.color_append]; omega)
    exact ⟨o, .jump h⟩

/-- With strict falls of the measure at calls and jumps, every word a frame is entered on has
    an outcome in that frame. -/
theorem total (hG : check A C true G = true) {i : Fin r} {w : List (Fin n)}
    (hw : C.entry i (A.color w) = true) : ∃ o, Ev G (G i) w o := by
  generalize he : A.cost w + A.bonus (A.color w) + C.off i = N
  induction N using Nat.strongRecOn generalizing i w with
  | _ N ih =>
    exact total_aux hG (G i) w i (A.color w) 0 (A.cost w) (check_root hG hw) (by simp)
      fun j v hj hv => ih _ (he ▸ hv) hj rfl

end Rank

/-! ## The machine -/

/-- Where scans start and return. A scan of `w` starts in `s0` on its first cell with `lam`
    and then the caller's tape on the left. It returns in phase `q` in state `st q` on the
    caller's first cell with `rho q` and then the answer on the right. -/
structure Frame (m n p : Nat) where
  s0 : Fin m
  lam : List (Fin n)
  st : Fin p → Fin m
  rho : Fin p → List (Fin n)

variable [NeZero n]

def Frame.start (F : Frame m n p) (w l : List (Fin n)) : Config m n :=
  .running F.s0 (Tape.atR (F.lam ++ l) w)

def Frame.back (F : Frame m n p) (q : Fin p) (y l : List (Fin n)) : Config m n :=
  .running (F.st q) (Tape.atL l (F.rho q ++ y))

/-- A symbolic configuration with explicit cells only: `L` and then the free left tape, `R`
    and then the current word (`free`) or blanks. -/
def pt (q : Fin m) (L R : List (Fin n)) (free : Bool) : SCfg m n :=
  ⟨q, ⟨L.map Seg.cell, true⟩, ⟨R.map Seg.cell, free⟩⟩

/-- Values for the variables of `Macro`'s configurations, which these have none of. -/
def ν₀ : Nat → Nat := fun _ => 0

theorem pt_denote (q : Fin m) (L R : List (Fin n)) (free : Bool) (l x : List (Fin n)) :
    (pt q L R free).denote ν₀ l x = .running q (Tape.atR (L ++ l) (R ++ tailOf free x)) := by
  simp only [pt, SCfg.denote, Side.denote, flat_cells]
  rfl

/-- Where a scan of `F` starts, before it has read anything. -/
def Frame.root (F : Frame m n p) : SCfg m n := pt F.s0 F.lam [] true

theorem Frame.root_denote (F : Frame m n p) (l w : List (Fin n)) :
    F.root.denote ν₀ l w = F.start w l := by
  simp only [Frame.root, pt_denote, tailOf, if_true, List.nil_append, Frame.start]

/-- The last step of a return: the explicit left part is used up and the head moves left onto
    the caller's tape. The state and right part it leaves. -/
def lastL (M : TM m n) (c : SCfg m n) : Option (Fin m × List (Seg n)) :=
  if c.L.segs.isEmpty && c.L.free then
    match headCell c.R.segs c.R.free with
    | none => none
    | some (a, R') =>
      match M.trans c.q a with
      | .step w .L q' => some (q', .cell w :: R')
      | _ => none
  else none

theorem lastL_spec {M : TM m n} {c : SCfg m n} {q' : Fin m} {R2 : List (Seg n)}
    (h : lastL M c = some (q', R2)) (l x : List (Fin n)) :
    Reaches M (c.denote ν₀ l x) (.running q' (Tape.atL l (flat R2 ν₀ ++ tailOf c.R.free x))) := by
  obtain ⟨q, ⟨Ls, Lf⟩, ⟨Rs, Rf⟩⟩ := c
  simp only [lastL, Bool.and_eq_true, List.isEmpty_iff] at h
  split at h
  · rename_i hL
    obtain ⟨rfl, rfl⟩ := hL
    split at h
    · exact absurd h (by simp)
    · rename_i a R' hR
      obtain ⟨hd, tl⟩ := headCell_spec Rs Rf a R' hR ν₀ x
      split at h
      · rename_i w q'' ht
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨1, ?_⟩
        show step M (.running q (Tape.atR l (flat Rs ν₀ ++ tailOf Rf x))) =
          .running q'' (Tape.atL l (w :: (flat R' ν₀ ++ tailOf Rf x)))
        generalize flat Rs ν₀ ++ tailOf Rf x = Rd at hd tl
        unfold step
        simp only [Tape.atR, hd, ht, Tape.move, Tape.moveLeft, tl]
        cases l <;> rfl
      · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- A return in phase `q` with answer `pre` before the current word, `k` steps then one left. -/
def retOK (M : TM m n) (F : Frame m n p) (c : SCfg m n) (k : Nat) (q : Fin p)
    (pre : List (Fin n)) : Bool :=
  match microN M k c with
  | .run c' =>
    match lastL M c' with
    | some (q', R2) =>
      q' == F.st q && segsBeq R2 ((F.rho q ++ pre).map Seg.cell) && c'.R.free == c.R.free
    | none => false
  | _ => false

/-- A halt, or a configuration of `E`, in `k` steps. -/
def stopOK (M : TM m n) (E : List (SCfg m n)) (c : SCfg m n) (k : Nat) : Bool :=
  match microN M k c with
  | .halted => true
  | .run c' => E.any fun e => c'.beq e
  | .stuck => false

/-- The callee's start in `k` steps. -/
def callOK (M : TM m n) (F : Frame m n p) (c : SCfg m n) (k : Nat) (pre ctx : List (Fin n)) :
    Bool :=
  match microN M k c with
  | .run c' => c'.beq (pt F.s0 (F.lam ++ ctx) pre c.R.free)
  | _ => false

/-- Two frames return alike, so a jump from one to the other keeps the caller's returns. -/
def sameBack (F F' : Frame m n p) : Bool :=
  allFin p fun q => decide (F.st q = F'.st q ∧ F.rho q = F'.rho q)

theorem sameBack_back {F F' : Frame m n p} (h : sameBack F F' = true) (q : Fin p)
    (y l : List (Fin n)) : F'.back q y l = F.back q y l := by
  have := allFin_eq_true_iff.mp h q
  simp only [decide_eq_true_eq] at this
  simp only [Frame.back, this.1, this.2]

/-- Every rule of `pr`, in a scan of frame `i`, replayed on the machine from `c`. After a call
    to frame `j` the caller's first context cell is under the head and the callee's `rho` and
    answer are to its right. A jump reaches the start of a scan of a frame that returns alike
    on the same left tape. -/
def link (M : TM m n) (F : Fin r → Frame m n p) (E : List (SCfg m n)) (i : Fin r) :
    Prog r p n → SCfg m n → Bool
  | .read f e, c =>
    if c.R.free then
      link M F E i e ⟨c.q, c.L, ⟨c.R.segs, false⟩⟩ &&
        allFin n fun b => link M F E i (f b) ⟨c.q, c.L, ⟨c.R.segs ++ [.cell b], true⟩⟩
    else link M F E i e c
  | .ret q pre k, c => retOK M (F i) c k q pre
  | .stop k, c => stopOK M E c k
  | .none, _ => true
  | .jump j pre k, c => sameBack (F i) (F j) && callOK M (F j) c k pre []
  | .call j pre ctx k next, c =>
    match ctx with
    | [] => false
    | k0 :: κ =>
      callOK M (F j) c k pre (k0 :: κ) &&
        allFin p fun q => link M F E i (next q) (pt ((F j).st q) κ (k0 :: (F j).rho q) true)

/-- Every frame's rules replayed from its root. -/
def linked (M : TM m n) (F : Fin r → Frame m n p) (E : List (SCfg m n))
    (G : Fin r → Prog r p n) : Bool :=
  allFin r fun j => link M F E j (G j) (F j).root

section Link

variable {M : TM m n} {F : Fin r → Frame m n p} {E : List (SCfg m n)}
  {G : Fin r → Prog r p n} {S : Config m n → Bool}

theorem rank_of_reaches {c c' : Config m n} (h : Reaches M c c') (h' : Rank.Reaches M S c') :
    Rank.Reaches M S c := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a + b, by rw [run_add]; exact hb⟩

theorem rank_of_halts (hS : ∀ t, S (.halted t) = true) {c : Config m n} (h : Halts M c) :
    Rank.Reaches M S c := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  cases e : run M k c with
  | halted t => exact hS t
  | running _ _ => rw [e] at hk; exact absurd hk Bool.false_ne_true

omit [NeZero n] in
theorem denote_tail (c : SCfg m n) {x : List (Fin n)} (hx : c.R.free = false → x = []) :
    tailOf c.R.free x = x := by
  cases h : c.R.free with
  | true => rfl
  | false => rw [hx h]; rfl

theorem link_sound (hG : linked M F E G = true) (hS : ∀ t, S (.halted t) = true)
    (hE : ∀ e ∈ E, ∀ l x, Rank.Reaches M S (e.denote ν₀ l x)) :
    ∀ {pr x o}, Ev G pr x o → ∀ i c, link M F E i pr c = true → (c.R.free = false → x = []) →
      ∀ l, (o = .stop → Rank.Reaches M S (c.denote ν₀ l x)) ∧
        (∀ q y, o = .ret q y → Reaches M (c.denote ν₀ l x) ((F i).back q y l)) := by
  have root : ∀ j, link M F E j (G j) (F j).root = true := allFin_eq_true_iff.mp hG
  have rootR : ∀ j, (F j).root.R.free = false → False := fun j h => absurd h (by simp [Frame.root, pt])
  intro pr x o h
  induction h with
  | @nil f e o _ ih =>
    intro i c hl _ l
    let c' : SCfg m n := ⟨c.q, c.L, ⟨c.R.segs, false⟩⟩
    have t0 : ∀ b, tailOf b ([] : List (Fin n)) = [] := by intro b; cases b <;> rfl
    have same : c'.denote ν₀ l [] = c.denote ν₀ l [] := by
      simp only [c', SCfg.denote, Side.denote, t0]
    by_cases hf : c.R.free = true
    · simp only [link, hf, if_true, Bool.and_eq_true] at hl
      have := ih i c' hl.1 (fun _ => rfl) l
      rw [same] at this
      exact this
    · simp only [link, hf, if_false, Bool.false_eq_true] at hl
      exact ih i c hl (fun _ => rfl) l
  | @cons f e b w o _ ih =>
    intro i c hl hx l
    by_cases hf : c.R.free = true
    · simp only [link, hf, if_true, Bool.and_eq_true] at hl
      let c' : SCfg m n := ⟨c.q, c.L, ⟨c.R.segs ++ [.cell b], true⟩⟩
      have same : c'.denote ν₀ l w = c.denote ν₀ l (b :: w) := by
        simp only [c', SCfg.denote, Side.denote, tailOf, if_true, hf, flat_append, flat,
          Seg.denote, List.append_assoc, List.singleton_append, List.append_nil]
      have := ih i c' (allFin_eq_true_iff.mp hl.2 b) (fun h => absurd h (by simp [c'])) l
      rw [same] at this
      exact this
    · exact absurd (hx (by simpa using hf)) (by simp)
  | @ret q pre k x =>
    intro i c hl hx l
    refine ⟨(fun e => by cases e), fun q' y e => ?_⟩
    simp only [Out.ret.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [link, retOK] at hl
    have hm := microN_good M ν₀ l x k c
    split at hl
    · rename_i c' hc'
      rw [hc'] at hm
      simp only [Res.Good] at hm
      split at hl
      · rename_i q'' R2 hL
        simp only [Bool.and_eq_true, beq_iff_eq] at hl
        obtain ⟨⟨hq, hR⟩, hfr⟩ := hl
        have hlast := lastL_spec hL l x
        rw [hfr, hq, denote_tail c hx, flat_beq hR, flat_cells, List.append_assoc] at hlast
        exact Reaches.trans hm hlast
      · exact absurd hl (by simp)
    · exact absurd hl (by simp)
  | @stop k x =>
    intro i c hl hx l
    refine ⟨fun _ => ?_, (fun _ _ e => by cases e)⟩
    simp only [link, stopOK] at hl
    have hm := microN_good M ν₀ l x k c
    split at hl
    · rename_i hc'
      rw [hc'] at hm
      simp only [Res.Good] at hm
      exact rank_of_halts hS hm
    · rename_i c' hc'
      rw [hc'] at hm
      simp only [Res.Good] at hm
      obtain ⟨e, he, hb⟩ := List.any_eq_true.mp hl
      have := SCfg.denote_beq hb ν₀ l x
      rw [this] at hm
      exact rank_of_reaches hm (hE e he l x)
    · exact absurd hl (by simp)
  | @callStop j pre ctx k next x _ ih =>
    intro i c hl hx l
    refine ⟨fun _ => ?_, (fun _ _ e => by cases e)⟩
    match ctx, hl with
    | k0 :: κ, hl =>
      simp only [link, Bool.and_eq_true, callOK] at hl
      have hm := microN_good M ν₀ l x k c
      split at hl
      · rename_i c' hc'
        rw [hc'] at hm
        simp only [Res.Good] at hm
        have e := SCfg.denote_beq hl.1 ν₀ l x
        rw [e, pt_denote, denote_tail c hx, List.append_assoc] at hm
        have := (ih j (F j).root (root j) (fun h => (rootR j h).elim) (k0 :: κ ++ l)).1 rfl
        rw [Frame.root_denote] at this
        exact rank_of_reaches hm this
      · exact absurd hl.1 (by simp)
  | @callRet j pre ctx k next x q y o _ _ ih1 ih2 =>
    intro i c hl hx l
    match ctx, hl with
    | k0 :: κ, hl =>
      simp only [link, Bool.and_eq_true, callOK] at hl
      have hm := microN_good M ν₀ l x k c
      split at hl
      · rename_i c' hc'
        rw [hc'] at hm
        simp only [Res.Good] at hm
        have e := SCfg.denote_beq hl.1 ν₀ l x
        rw [e, pt_denote, denote_tail c hx, List.append_assoc] at hm
        have r1 := (ih1 j (F j).root (root j) (fun h => (rootR j h).elim) (k0 :: κ ++ l)).2 q y rfl
        rw [Frame.root_denote] at r1
        have back : (F j).back q y (k0 :: κ ++ l) =
            (pt ((F j).st q) κ (k0 :: (F j).rho q) true).denote ν₀ l y := by
          simp only [Frame.back, pt_denote, tailOf, if_true, List.cons_append, Tape.atL_cons]
        rw [back] at r1
        have r2 := ih2 i _ (allFin_eq_true_iff.mp hl.2 q) (fun h => absurd h (by simp [pt])) l
        exact ⟨fun eo => rank_of_reaches hm (rank_of_reaches r1 (r2.1 eo)),
          fun q' y' eo => Reaches.trans hm (Reaches.trans r1 (r2.2 q' y' eo))⟩
      · exact absurd hl.1 (by simp)
  | @jump j pre k x o _ ih =>
    intro i c hl hx l
    simp only [link, callOK, Bool.and_eq_true] at hl
    obtain ⟨hb, hl⟩ := hl
    have hm := microN_good M ν₀ l x k c
    split at hl
    · rename_i c' hc'
      rw [hc'] at hm
      simp only [Res.Good] at hm
      have e := SCfg.denote_beq hl ν₀ l x
      rw [e, pt_denote, denote_tail c hx, List.append_nil] at hm
      have r := ih j (F j).root (root j) (fun h => (rootR j h).elim) l
      rw [Frame.root_denote] at r
      exact ⟨fun eo => rank_of_reaches hm (r.1 eo), fun q y eo => by
        rw [← sameBack_back hb]; exact Reaches.trans hm (r.2 q y eo)⟩
    · exact absurd hl (by simp)

/-- A scan of frame `i` that ends: it settles, or returns at that frame's `back`, for every
    left tape. -/
theorem settles_or_returns (hG : linked M F E G = true) (hS : ∀ t, S (.halted t) = true)
    (hE : ∀ e ∈ E, ∀ l x, Rank.Reaches M S (e.denote ν₀ l x)) {i : Fin r} {w : List (Fin n)}
    {o : Out p n} (h : Ev G (G i) w o) :
    (o = .stop → ∀ l, Rank.Reaches M S ((F i).start w l)) ∧
      (∀ q y, o = .ret q y → ∀ l, Reaches M ((F i).start w l) ((F i).back q y l)) := by
  have s := fun l => link_sound hG hS hE h i (F i).root (allFin_eq_true_iff.mp hG i)
    (fun h => absurd h (by simp [Frame.root, pt])) l
  refine ⟨fun eo l => ?_, fun q y eo l => ?_⟩
  · have := (s l).1 eo
    rwa [Frame.root_denote] at this
  · have := (s l).2 q y eo
    rwa [Frame.root_denote] at this

end Link

/-! ## The left continuation

A scan of frame `i` returns at `(F i).back q y l`, the head on the first cell of the left tape
`l`. What the machine does next is to cross that cell: a finite program of the same kind, run
from the return point with the cell under the head and the answer to its right, that settles,
returns at another point one cell further left, or scans. By induction on `l` every return
point settles, if it does over the blank left tape (`settles_left`). -/

/-- No `none` in the program, so that every word has an outcome once every scan does. -/
def Prog.full : Prog r p n → Bool
  | .read f e => (allFin n fun b => (f b).full) && e.full
  | .ret .. | .stop _ | .jump .. => true
  | .none => false
  | .call _ _ _ _ next => allFin p fun q => (next q).full

omit [NeZero n] in
theorem Prog.outcome {G : Fin r → Prog r p n} (htot : ∀ j w, ∃ o, Ev G (G j) w o) :
    ∀ pr : Prog r p n, pr.full = true → ∀ x, ∃ o, Ev G pr x o := by
  intro pr
  induction pr with
  | read f e ihf ihe =>
    intro h x
    simp only [Prog.full, Bool.and_eq_true] at h
    match x with
    | [] =>
      obtain ⟨o, h⟩ := ihe h.2 []
      exact ⟨o, .nil h⟩
    | b :: w =>
      obtain ⟨o, h⟩ := ihf b (allFin_eq_true_iff.mp h.1 b) w
      exact ⟨o, .cons h⟩
  | ret => intro _ _; exact ⟨_, .ret⟩
  | stop => intro _ _; exact ⟨_, .stop⟩
  | none => intro h; cases h
  | call j pre ctx k next ih =>
    intro h x
    obtain ⟨o1, h1⟩ := htot j (pre ++ x)
    match o1, h1 with
    | .stop, h1 => exact ⟨_, .callStop h1⟩
    | .ret q y, h1 =>
      obtain ⟨o, h2⟩ := ih q (allFin_eq_true_iff.mp h q) y
      exact ⟨o, .callRet h1 h2⟩
  | jump j pre k =>
    intro _ x
    obtain ⟨o, h⟩ := htot j (pre ++ x)
    exact ⟨o, .jump h⟩

section Left

variable {M : TM m n} {F : Fin r → Frame m n p} {E : List (SCfg m n)}
  {G : Fin r → Prog r p n} {S : Config m n → Bool}

/-- Where the crossing of cell `b` from return point `q` of frame `i` starts. -/
def crossAt (F : Frame m n p) (q : Fin p) (b : Fin n) : SCfg m n :=
  pt (F.st q) [] (b :: F.rho q) true

/-- Every crossing is complete and replayed on the machine. -/
def crosses (M : TM m n) (F : Fin r → Frame m n p) (E : List (SCfg m n)) (i : Fin r)
    (X : Fin p → Fin n → Prog r p n) : Bool :=
  allFin p fun q => allFin n fun b => (X q b).full && link M F E i (X q b) (crossAt (F i) q b)

theorem settles_left (hG : linked M F E G = true) (hS : ∀ t, S (.halted t) = true)
    (hE : ∀ e ∈ E, ∀ l x, Rank.Reaches M S (e.denote ν₀ l x))
    (htot : ∀ j w, ∃ o, Ev G (G j) w o) {i : Fin r} {X : Fin p → Fin n → Prog r p n}
    (hX : crosses M F E i X = true) (base : ∀ q x, Rank.Reaches M S ((F i).back q x [])) :
    ∀ l q x, Rank.Reaches M S ((F i).back q x l) := by
  intro l
  induction l with
  | nil => exact base
  | cons b l ih =>
    intro q x
    have h := allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hX q) b
    simp only [Bool.and_eq_true] at h
    obtain ⟨o, ho⟩ := Prog.outcome htot _ h.1 x
    have s := link_sound hG hS hE ho i _ h.2 (fun h => absurd h (by simp [crossAt, pt])) l
    have e : (crossAt (F i) q b).denote ν₀ l x = (F i).back q x (b :: l) := by
      simp only [crossAt, pt_denote, tailOf, if_true, List.nil_append, Frame.back]
      rfl
    rw [e] at s
    cases o with
    | stop => exact s.1 rfl
    | ret q' y => exact rank_of_reaches (s.2 q' y rfl) (ih q' y)

end Left

end Calls
end Utmost
