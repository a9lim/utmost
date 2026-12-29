import Utmost.Macro
import Utmost.Exempt
import Utmost.Ltg

/-!
# Macro graphs

A finite set of symbolic configurations, the **nodes**, each a state and fixed cells around the
head with each side ending in a free tail or the blank end, and for each node a **split tree**:
its instances split on the next cell of a tail (`$ | 0 … | 1 …`) until every leaf is the
left-hand side of a checked rule (`Utmost.Macro.checkRules`). Each rule's right-hand side is an
**exit**:
- a halt;
- a configuration every instance of which lies in the closed set;
- an instance of a node, the cells past that node's pattern going onto its tails.

A pass over any word of tokens is then one loop at one node.

`Graph.check` checks all of it, and that every configuration of the exempt set `E` is an
instance of a start node. The start nodes are read off the side automata: each is the cells that
every half-tape of a marked class starts with (`forced`).

What it leaves is that no path through node exits is infinite. A node's **quantities** are the
symbol counts of its free tails, and each node exit maps them by an affine map with natural
coefficients (`Graph.ltg`, computed here from the graph). `Graph.hE` turns well-foundedness of
the relation those maps generate into `hE` of `machineDecidedBy_of_rank_exempt`.
-/

namespace Utmost
namespace MacroGraph

open Macro

variable {m n : Nat}

/-! ## Counts -/

def cnt (a : Nat) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => (if x.val == a then 1 else 0) + cnt a xs

theorem cnt_append (a : Nat) : ∀ (l l' : List (Fin n)), cnt a (l ++ l') = cnt a l + cnt a l'
  | [], l' => by simp [cnt]
  | x :: xs, l' => by simp only [List.cons_append, cnt, cnt_append a xs l', Nat.add_assoc]

/-- The symbol counts of a half-tape. -/
def cnts (l : List (Fin n)) : List Nat := (List.range n).map (fun a => cnt a l)

/-- The quantities of an instance of a node: the counts of each free tail. -/
def qty (c : SCfg m n) (tl tr : List (Fin n)) : List Nat :=
  (if c.L.free then cnts tl else []) ++ (if c.R.free then cnts tr else [])

/-! ## Cells past a pattern -/

/-- The cells `u` with `c = s ++ u`, a free side only from a free side, a blank end only with no
    cells past it. -/
def prefixOf (s c : Side n) : Option (List (Fin n)) :=
  match cellsOf (c.segs.drop s.segs.length) with
  | none => none
  | some u =>
    if segsBeq c.segs (s.segs ++ u.map Seg.cell) && (s.free || (!c.free && u.isEmpty)) then
      some u
    else none

theorem prefixOf_spec {s c : Side n} {u : List (Fin n)} (h : prefixOf s c = some u) :
    (∀ ν, flat c.segs ν = flat s.segs ν ++ u) ∧ (s.free = false → c.free = false ∧ u = []) := by
  unfold prefixOf at h
  split at h
  · cases h
  · rename_i u' _
    by_cases hb : (segsBeq c.segs (s.segs ++ u'.map Seg.cell) && (s.free || (!c.free && u'.isEmpty)))
      = true
    · rw [if_pos hb] at h
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hb
      refine ⟨fun ν => by rw [flat_beq hb.1 ν, flat_append, flat_cells], fun hs => ?_⟩
      rcases hb.2 with h' | h'
      · rw [hs] at h'; cases h'
      · exact h'
    · rw [if_neg hb] at h; cases h

/-- Affine arguments of one side: for each symbol, its count in the cells past the pattern, plus
    the variable `a + off` (the count in the case's own tail) if that tail is free. -/
def sideArgs (s c : Side n) (off : Nat) : List Ltg.Aff :=
  if s.free then
    (List.range n).map (fun a => ⟨cnt a ((prefixOf s c).getD []),
      if c.free then Exp.unit (a + off) else []⟩)
  else []

theorem dotL_unit : ∀ (i : Nat) (y : Nat → Nat), Ltg.dotL (Exp.unit i) y = y i
  | 0, y => by simp [Exp.unit, Ltg.dotL]
  | i + 1, y => by simp [Exp.unit, Ltg.dotL, dotL_unit i]

theorem side_link {s c : Side n} {u : List (Fin n)} (hp : prefixOf s c = some u) (off : Nat)
    (v : Nat → Nat) (t' : List (Fin n)) (hv : ∀ a, a < n → v (a + off) = cnt a t') (ν : Nat → Nat) :
    s.denote ν (u ++ tailOf c.free t') = c.denote ν t' ∧
      (if s.free then cnts (u ++ tailOf c.free t') else []) =
        (sideArgs s c off).map (fun e => e.eval v) := by
  obtain ⟨hf, hfree⟩ := prefixOf_spec hp
  cases hs : s.free with
  | false =>
    obtain ⟨hc, rfl⟩ := hfree hs
    refine ⟨?_, by simp [sideArgs, hs]⟩
    simp [Side.denote, tailOf, hs, hc, hf ν]
  | true =>
    refine ⟨by simp [Side.denote, tailOf, hs, hf ν, List.append_assoc], ?_⟩
    simp only [if_true, sideArgs, hs, hp, Option.getD_some, cnts, List.map_map]
    apply List.map_congr_left
    intro a ha
    have ha' : a < n := List.mem_range.1 ha
    simp only [Function.comp, Ltg.Aff.eval, cnt_append]
    cases hc : c.free with
    | true => simp [tailOf, dotL_unit, hv a ha']
    | false => simp [tailOf, cnt, Ltg.dotL]

/-! ## Classes -/

/-- The class a side automaton `d` gives a half-tape, read from its far end. -/
def cls (d : Nat → Nat → Nat) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => d (cls d xs) x.val

theorem classL_eq (A : Mitm) : ∀ l : List (Fin n), A.classL l = cls A.dL l
  | [] => rfl
  | x :: xs => by simp only [Mitm.classL, cls, classL_eq A xs]

theorem classR_eq (A : Mitm) : ∀ l : List (Fin n), A.classR l = cls A.dR l
  | [] => rfl
  | x :: xs => by simp only [Mitm.classR, cls, classR_eq A xs]

/-- `S` holds the start state and is closed under `d`. -/
def closedSet (d : Nat → Nat → Nat) (n : Nat) (S : List Nat) : Bool :=
  S.contains 0 && S.all (fun s => (List.range n).all (fun x => S.contains (d s x)))

theorem cls_mem {d : Nat → Nat → Nat} {S : List Nat} (h : closedSet d n S = true) :
    ∀ l : List (Fin n), cls d l ∈ S
  | [] => by
    simp only [closedSet, Bool.and_eq_true, List.contains_iff_mem] at h
    exact h.1
  | x :: xs => by
    have ih := cls_mem h xs
    simp only [closedSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    exact h.2 _ ih x.val (List.mem_range.2 x.isLt)

/-- The classes of `w ++ t` for `t` of a class in `S`. -/
def img (d : Nat → Nat → Nat) : List (Fin n) → List Nat → List Nat
  | [], S => S
  | x :: w, S => (img d w S).map (fun s => d s x.val)

theorem cls_img (d : Nat → Nat → Nat) (S : List Nat) (t : List (Fin n)) (ht : cls d t ∈ S) :
    ∀ w : List (Fin n), cls d (w ++ t) ∈ img d w S
  | [] => ht
  | x :: w => List.mem_map.2 ⟨_, cls_img d S t ht w, rfl⟩

/-- Every half-tape whose class is `a` starts with `w` (classes from `S`). -/
def forced (S : List Nat) (d : Nat → Nat → Nat) : List (Fin n) → Nat → Bool
  | [], _ => true
  | x :: w, a => a != 0 && S.all (fun s => (List.range n).all (fun y =>
      d s y != a || (y == x.val && forced S d w s)))

theorem forced_spec {S : List Nat} {d : Nat → Nat → Nat} (hS : ∀ l : List (Fin n), cls d l ∈ S) :
    ∀ (w : List (Fin n)) (l : List (Fin n)), forced S d w (cls d l) = true → ∃ l', l = w ++ l'
  | [], l, _ => ⟨l, rfl⟩
  | x :: w, [], h => by simp [forced, cls] at h
  | x :: w, y :: l, h => by
    simp only [forced, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
      ne_eq, beq_iff_eq] at h
    have hy := h.2 (cls d l) (hS l) y.val (List.mem_range.2 y.isLt)
    rcases hy with hy | ⟨hyx, hw⟩
    · exact absurd rfl hy
    · obtain ⟨l', rfl⟩ := forced_spec hS w l hw
      exact ⟨l', by rw [Fin.ext hyx]; rfl⟩

/-! ## The closed set -/

/-- Every instance of `d` lies in the closed set of `A`, its free tails taking any class of
    `SL`/`SR`. -/
def markedOK [NeZero n] (A : Mitm) (SL SR : List Nat) (d : SCfg m n) : Bool :=
  match cellsOf d.L.segs, headCell d.R.segs d.R.free with
  | some wl, some (h, rest) =>
    match cellsOf rest with
    | some wr =>
      (img A.dL wl (if d.L.free then SL else [0])).all (fun a =>
        (img A.dR wr (if d.R.free then SR else [0])).all (fun b => A.nonhalt a d.q.val h.val b))
    | none => false
  | _, _ => false

section
variable [NeZero n]

theorem tail_cls {d : Nat → Nat → Nat} {S : List Nat} (hS : closedSet d n S = true) (free : Bool)
    (t : List (Fin n)) : cls d (tailOf free t) ∈ (if free then S else [0]) := by
  cases free with
  | true => exact cls_mem hS t
  | false => simp [tailOf, cls]

theorem markedOK_spec {A : Mitm} {SL SR : List Nat} (hL : closedSet A.dL n SL = true)
    (hR : closedSet A.dR n SR = true) {d : SCfg m n} (h : markedOK A SL SR d = true)
    (ν : Nat → Nat) (tl tr : List (Fin n)) :
    Rank.settled A (d.denote ν tl tr) = true := by
  unfold markedOK at h
  split at h
  · rename_i wl h0 rest hwl hhc
    split at h
    · rename_i wr hwr
      have hl : flat d.L.segs ν = wl := by rw [cellsOf_spec _ _ hwl, flat_cells]
      have hr : flat rest ν = wr := by rw [cellsOf_spec _ _ hwr, flat_cells]
      obtain ⟨hh, ht⟩ := headCell_spec _ _ _ _ hhc ν tr
      simp only [List.all_eq_true] at h
      show A.inN d.q (Tape.atR (d.L.denote ν tl) (d.R.denote ν tr)) = true
      simp only [Mitm.inN, Tape.atR, Side.denote]
      rw [hh, ht, hl, hr, classL_eq, classR_eq]
      exact h _ (cls_img _ _ _ (tail_cls hL _ _) wl) _ (cls_img _ _ _ (tail_cls hR _ _) wr)
    · cases h
  · cases h

end

/-! ## Graphs -/

inductive Exit where
  | halt
  | marked
  | node (j : Nat)
  deriving Repr

structure Edge where
  /-- The node the case belongs to. -/
  src : Nat
  /-- The checked rule whose left-hand side is the case. -/
  rule : Nat
  exit : Exit
  deriving Repr

/-- How a node's instances split: on the next cell of a tail (the blank end, then each symbol in
    turn, `cell` … `done`) down to edges. -/
inductive Split where
  | leaf (e : Nat)
  | tail (right : Bool) (blank : Split) (cells : Split)
  | cell (here : Split) (more : Split)
  | done
  deriving Repr

structure Graph (m n : Nat) where
  nodes : List (SCfg m n)
  /-- The first `starts` nodes cover the exempt set. -/
  starts : Nat
  rules : List (Rule m n × Cert)
  edges : List Edge
  /-- One per node. -/
  splits : List Split
  /-- Closed sets of left and right classes (each holding every class a half-tape can have). -/
  SL : List Nat
  SR : List Nat

/-- A side with no tail. -/
def _root_.Utmost.Macro.Side.close (s : Side n) : Side n := ⟨s.segs, false⟩

/-- A side with one more cell before its tail. -/
def _root_.Utmost.Macro.Side.ext (s : Side n) (a : Fin n) : Side n := ⟨s.segs ++ [.cell a], s.free⟩

def _root_.Utmost.Macro.SCfg.onSide (c : SCfg m n) (right : Bool) (f : Side n → Side n) : SCfg m n :=
  if right then ⟨c.q, c.L, f c.R⟩ else ⟨c.q, f c.L, c.R⟩

def _root_.Utmost.Macro.SCfg.side (c : SCfg m n) (right : Bool) : Side n := if right then c.R else c.L

/-- The exit of a rule, from node `s`. -/
def exitOK [NeZero n] (G : Graph m n) (A : Mitm) (r : Rule m n) : Exit → Bool
  | .halt => r.rhs.isNone
  | .marked => match r.rhs with
    | some d => markedOK A G.SL G.SR d
    | none => false
  | .node j => match r.rhs, Exp.nth G.nodes j with
    | some d, some t => (prefixOf t.L d.L).isSome && (prefixOf t.R d.R).isSome && t.q == d.q
    | _, _ => false

/-- Edge `e` is a case of node `i` whose left-hand side is `c`, and its exit holds. -/
def leafOK [NeZero n] (G : Graph m n) (A : Mitm) (i e : Nat) (c : SCfg m n) : Bool :=
  match Exp.nth G.edges e with
  | some ed => match Exp.nth G.rules ed.rule, Exp.nth G.nodes i with
    | some (r, _), some s => ed.src == i && r.lhs.beq c && exitOK G A r ed.exit &&
        (prefixOf s.L r.lhs.L).isSome && (prefixOf s.R r.lhs.R).isSome
    | _, _ => false
  | none => false

def finOf [NeZero n] (a : Nat) : Fin n := ⟨a % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- The split tree of node `i` from pattern `c`; `chain = some (right, a)` inside the cells of a
    split, at symbol `a`. -/
def checkSplit [NeZero n] (G : Graph m n) (A : Mitm) (i : Nat) :
    Split → SCfg m n → Option (Bool × Nat) → Bool
  | .leaf e, c, none => leafOK G A i e c
  | .tail right b k, c, none => (c.side right).free &&
      checkSplit G A i b (c.onSide right Side.close) none &&
      checkSplit G A i k c (some (right, 0))
  | .cell h k, c, some (right, a) => decide (a < n) &&
      checkSplit G A i h (c.onSide right (fun s => s.ext (finOf a))) none &&
      checkSplit G A i k c (some (right, a + 1))
  | .done, _, some (_, a) => a == n
  | _, _, _ => false

/-- Every exempt class tuple has a start node: its state and head symbol, and the cells forced
    on each side. -/
def startOK (G : Graph m n) (A : Mitm) (a q s b : Nat) (nd : SCfg m n) : Bool :=
  nd.q.val == q && nd.L.free && nd.R.free &&
  match cellsOf nd.L.segs, nd.R.segs with
  | some wl, .cell h :: rest => h.val == s && forced G.SL A.dL wl a &&
      match cellsOf rest with
      | some wr => forced G.SR A.dR wr b
      | none => false
  | _, _ => false

def coverOK (G : Graph m n) (A : Mitm) (E : Nat → Nat → Nat → Nat → Bool) : Bool :=
  G.SL.all fun a => (List.range m).all fun q => (List.range n).all fun s => G.SR.all fun b =>
    !E a q s b || (G.nodes.take G.starts).any (startOK G A a q s b)

def nodesOK [NeZero n] (G : Graph m n) (A : Mitm) : Bool :=
  G.splits.length == G.nodes.length &&
  ((List.range G.nodes.length).all fun i =>
    match Exp.nth G.nodes i, Exp.nth G.splits i with
    | some s, some sp => checkSplit G A i sp s none
    | _, _ => false)

def Graph.check [NeZero n] (G : Graph m n) (M : TM m n) (A : Mitm)
    (E : Nat → Nat → Nat → Nat → Bool) : Bool :=
  checkRules M G.rules && closedSet A.dL n G.SL && closedSet A.dR n G.SR &&
  coverOK G A E && nodesOK G A

/-! ## The transition graph of quantities -/

/-- A node-to-node exit as an edge over quantities: the case's tail counts are the variables,
    `0 … n-1` for the left tail and `n … 2n-1` for the right. -/
def edgeOf (G : Graph m n) (ed : Edge) : Option Ltg.Edge :=
  match ed.exit, Exp.nth G.rules ed.rule, Exp.nth G.nodes ed.src with
  | .node j, some (r, _), some s => match r.rhs, Exp.nth G.nodes j with
    | some d, some t => some ⟨ed.src, sideArgs s.L r.lhs.L 0 ++ sideArgs s.R r.lhs.R n,
        j, sideArgs t.L d.L 0 ++ sideArgs t.R d.R n⟩
    | _, _ => none
  | _, _, _ => none

/-- The linear transition graph of `G`, for `utmost ltg` and `Ltg.wf_of_check`. -/
def Graph.ltg (G : Graph m n) : List Ltg.Edge := G.edges.filterMap (edgeOf G)

/-! ## Soundness -/

section
variable [NeZero n]

def ν0 : Nat → Nat := fun _ => 0

/-- `c` is an instance of node `s.1` whose quantities are `s.2`. -/
def Graph.Abs (G : Graph m n) (c : Config m n) (s : Ltg.State) : Prop :=
  ∃ nd tl tr, Exp.nth G.nodes s.1 = some nd ∧ c = nd.denote ν0 tl tr ∧ s.2 = qty nd tl tr

/-- An instance of the pattern `c` is an instance of a leaf of the split, side by side. -/
def Leaf (G : Graph m n) (A : Mitm) (i : Nat) (c : SCfg m n) (tl tr : List (Fin n)) : Prop :=
  ∃ e c' tl' tr', leafOK G A i e c' = true ∧ c'.q = c.q ∧
    c.L.denote ν0 tl = c'.L.denote ν0 tl' ∧ c.R.denote ν0 tr = c'.R.denote ν0 tr'

theorem leaf_close {G : Graph m n} {A : Mitm} {i : Nat} {c : SCfg m n} (right : Bool)
    {tl tr : List (Fin n)} (h : Leaf G A i (c.onSide right Side.close) tl tr) :
    Leaf G A i c (if right then tl else []) (if right then [] else tr) := by
  obtain ⟨e, c', tl', tr', h1, h2, h3, h4⟩ := h
  refine ⟨e, c', tl', tr', h1, ?_, ?_, ?_⟩ <;> cases right <;>
    simp_all [SCfg.onSide, Side.close, Side.denote, tailOf]

theorem leaf_ext {G : Graph m n} {A : Mitm} {i : Nat} {c : SCfg m n} (right : Bool) (x : Fin n)
    (hf : (c.side right).free = true) {tl tr t : List (Fin n)}
    (h : Leaf G A i (c.onSide right (fun s => s.ext x)) (if right then tl else t)
      (if right then t else tr)) :
    Leaf G A i c (if right then tl else x :: t) (if right then x :: t else tr) := by
  obtain ⟨e, c', tl', tr', h1, h2, h3, h4⟩ := h
  refine ⟨e, c', tl', tr', h1, ?_, ?_, ?_⟩ <;> cases right <;>
    simp_all [SCfg.onSide, SCfg.side, Side.ext, Side.denote, tailOf, flat_append, flat, Seg.denote]

theorem finOf_eq {a : Nat} (x : Fin n) (h : x.val = a) : finOf (n := n) a = x := by
  apply Fin.ext
  simp [finOf, ← h, Nat.mod_eq_of_lt x.isLt]

theorem checkSplit_sound {G : Graph m n} {A : Mitm} {i : Nat} : ∀ (sp : Split) (c : SCfg m n),
    (checkSplit G A i sp c none = true → ∀ tl tr, Leaf G A i c tl tr) ∧
    (∀ right a, checkSplit G A i sp c (some (right, a)) = true → (c.side right).free = true →
      ∀ (x : Fin n), a ≤ x.val → ∀ t tl tr,
        Leaf G A i c (if right then tl else x :: t) (if right then x :: t else tr)) := by
  intro sp
  induction sp with
  | leaf e =>
    intro c
    refine ⟨fun h tl tr => ⟨e, c, tl, tr, h, rfl, rfl, rfl⟩, ?_⟩
    intro right a h; simp [checkSplit] at h
  | tail right b k ihb ihk =>
    intro c
    refine ⟨fun h tl tr => ?_, fun _ _ h => by simp [checkSplit] at h⟩
    simp only [checkSplit, Bool.and_eq_true] at h
    obtain ⟨⟨hfree, hb⟩, hk⟩ := h
    cases right with
    | false =>
      cases tl with
      | nil => simpa using leaf_close false ((ihb _).1 hb [] tr)
      | cons x t => simpa using (ihk c).2 false 0 hk hfree x (Nat.zero_le _) t [] tr
    | true =>
      cases tr with
      | nil => simpa using leaf_close true ((ihb _).1 hb tl [])
      | cons x t => simpa using (ihk c).2 true 0 hk hfree x (Nat.zero_le _) t tl []
  | cell h k ihh ihk =>
    intro c
    refine ⟨fun hh => by simp [checkSplit] at hh, ?_⟩
    intro right a hh hf x hx t tl tr
    simp only [checkSplit, Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨ha, hh⟩, hk⟩ := hh
    rcases Nat.lt_or_eq_of_le hx with hlt | heq
    · exact (ihk c).2 right (a + 1) hk hf x hlt t tl tr
    · rw [finOf_eq x heq.symm] at hh
      exact leaf_ext right x hf (by cases right <;> exact (ihh _).1 hh _ _)
  | done =>
    intro c
    refine ⟨fun hh => by simp [checkSplit] at hh, ?_⟩
    intro right a hh _ x hx
    simp only [checkSplit, beq_iff_eq] at hh
    subst hh
    exact absurd x.isLt (Nat.not_lt.2 hx)

theorem rank_reaches_of_halts {M : TM m n} {A : Mitm} {c : Config m n} (h : Halts M c) :
    Rank.Reaches M (Rank.settled A) c := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  cases hc : run M k c with
  | halted t => rfl
  | running q t => rw [hc] at hk; cases hk

theorem nth_of_mem {α : Type} : ∀ {l : List α} {x : α}, x ∈ l → ∃ i, Exp.nth l i = some x
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := nth_of_mem h'
      exact ⟨i + 1, hi⟩

theorem nth_lt {α : Type} : ∀ {l : List α} {i : Nat} {x : α}, Exp.nth l i = some x → i < l.length
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: l, i + 1, _, h => Nat.succ_lt_succ (nth_lt (l := l) h)

theorem nth_isSome {α : Type} : ∀ {l : List α} {i : Nat}, i < l.length → ∃ x, Exp.nth l i = some x
  | _ :: _, 0, _ => ⟨_, rfl⟩
  | _ :: l, i + 1, h => nth_isSome (l := l) (Nat.lt_of_succ_lt_succ h)

/-- Equal instances of one free side have tails with equal counts. -/
theorem qside_congr {s : Side n} {t t' : List (Fin n)} (h : s.denote ν0 t = s.denote ν0 t') :
    (if s.free then cnts t else []) = (if s.free then cnts t' else []) := by
  cases hs : s.free with
  | false => rfl
  | true =>
    simp only [Side.denote, tailOf, hs, if_true] at h
    simp [List.append_cancel_left h]

theorem SCfg.denote_eq {c c' : SCfg m n} {tl tr tl' tr' : List (Fin n)} (hq : c'.q = c.q)
    (hl : c.L.denote ν0 tl = c'.L.denote ν0 tl') (hr : c.R.denote ν0 tr = c'.R.denote ν0 tr') :
    c.denote ν0 tl tr = c'.denote ν0 tl' tr' := by
  simp only [SCfg.denote, hq, hl, hr]

/-- Each instance of a node of a checked graph halts, enters the closed set, or reaches an
    instance of a node along an edge of `G.ltg`: the hypothesis of `Ltg.reaches_of_abs`. -/
theorem Graph.abs_step {G : Graph m n} {M : TM m n} {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool}
    (hG : G.check M A E = true) : ∀ c s, G.Abs c s →
      Rank.Reaches M (Rank.settled A) c ∨
        ∃ c' s', Reaches M c c' ∧ G.Abs c' s' ∧ Ltg.Step G.ltg s s' := by
  rintro c ⟨i, x⟩ ⟨nd, tl, tr, hnd, rfl, rfl⟩
  simp only [Graph.check, Bool.and_eq_true] at hG
  obtain ⟨⟨⟨⟨hrules, hSL⟩, hSR⟩, _⟩, hnodes⟩ := hG
  simp only [nodesOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hnodes
  have hi := nth_lt hnd
  obtain ⟨sp, hsp⟩ := nth_isSome (hnodes.1 ▸ hi : i < G.splits.length)
  have hc := hnodes.2 i (List.mem_range.2 hi)
  rw [hnd, hsp] at hc
  obtain ⟨e, c', tl', tr', hleaf, hq, hl, hr⟩ := (checkSplit_sound sp nd).1 hc tl tr
  unfold leafOK at hleaf
  split at hleaf
  · rename_i ed hed
    split at hleaf
    · rename_i r cert s hr' hs
      rw [hnd] at hs
      cases hs
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hleaf
      obtain ⟨⟨⟨⟨hsrc, hbeq⟩, hexit⟩, ⟨uL, huL⟩⟩, ⟨uR, huR⟩⟩ := hleaf
      have hrule := holds_of_check hrules hr' ν0 tl' tr'
      have hb := hbeq
      simp only [SCfg.beq, Bool.and_eq_true] at hb
      have hbL := Side.denote_beq hb.1.2 ν0 tl'
      have hbR := Side.denote_beq hb.2 ν0 tr'
      have heq : nd.denote ν0 tl tr = r.lhs.denote ν0 tl' tr' := by
        rw [SCfg.denote_eq hq hl hr, SCfg.denote_beq hbeq]
      rw [heq]
      cases hx : ed.exit with
      | halt =>
        rw [hx] at hexit
        simp only [exitOK, Option.isNone_iff_eq_none] at hexit
        rw [hexit] at hrule
        exact Or.inl (rank_reaches_of_halts hrule)
      | marked =>
        rw [hx] at hexit
        simp only [exitOK] at hexit
        split at hexit
        · rename_i d hd
          rw [hd] at hrule
          exact Or.inl (Rank.reaches_of_reaches hrule ⟨0, markedOK_spec hSL hSR hexit ν0 tl' tr'⟩)
        · cases hexit
      | node j =>
        rw [hx] at hexit
        simp only [exitOK] at hexit
        split at hexit
        · rename_i d t hd ht
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hexit
          obtain ⟨⟨⟨xL, hxL⟩, ⟨xR, hxR⟩⟩, htq⟩ := hexit
          rw [hd] at hrule
          right
          let y : Nat → Nat := fun k => if k < n then cnt k tl' else cnt (k - n) tr'
          have hyL : ∀ a, a < n → y (a + 0) = cnt a tl' := fun a ha => by simp [y, ha]
          have hyR : ∀ a, a < n → y (a + n) = cnt a tr' := fun a _ => by
            simp [y, Nat.not_lt.2 (Nat.le_add_left n a)]
          obtain ⟨tL, qL⟩ := side_link hxL 0 y tl' hyL ν0
          obtain ⟨tR, qR⟩ := side_link hxR n y tr' hyR ν0
          obtain ⟨sL, pL⟩ := side_link huL 0 y tl' hyL ν0
          obtain ⟨sR, pR⟩ := side_link huR n y tr' hyR ν0
          refine ⟨d.denote ν0 tl' tr', (j, qty t (xL ++ tailOf d.L.free tl') (xR ++ tailOf d.R.free tr')),
            hrule, ⟨t, _, _, ht, ?_, rfl⟩, ?_⟩
          · simp only [SCfg.denote, htq, tL, tR]
          · refine ⟨⟨i, sideArgs nd.L r.lhs.L 0 ++ sideArgs nd.R r.lhs.R n, j,
              sideArgs t.L d.L 0 ++ sideArgs t.R d.R n⟩,
              List.mem_filterMap.2 ⟨ed, nth_mem hed, ?_⟩, y, ?_, ?_⟩
            · have hnd' : Exp.nth G.nodes i = some nd := hnd
              simp only [edgeOf, hx, hr', hsrc, hnd', hd, ht]
            · simp only [Prod.mk.injEq, true_and, List.map_append, ← hsrc, qty]
              have e1 := qside_congr (s := nd.L) (t := tl) (t' := uL ++ tailOf r.lhs.L.free tl')
                (by rw [hl, sL, hbL])
              have e2 := qside_congr (s := nd.R) (t := tr) (t' := uR ++ tailOf r.lhs.R.free tr')
                (by rw [hr, sR, hbR])
              rw [e1, e2, pL, pR]
            · simp only [Prod.mk.injEq, true_and, List.map_append, qty, qL, qR]
        · cases hexit
    · cases hleaf
  · cases hleaf

/-- `hE` of `machineDecidedBy_of_rank_exempt` from a checked graph and well-foundedness of its
    transition graph (for instance `Ltg.wf_of_check` on `G.ltg`). -/
theorem Graph.hE {G : Graph m n} {M : TM m n} {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool}
    (hG : G.check M A E = true) (hwf : WellFounded (fun t s => Ltg.Step G.ltg s t)) :
    ∀ (q : Fin m) (t : Tape n), (A.mark E).inN q t = true →
      Rank.Reaches M (Rank.settled A) (.running q t) := by
  intro q t hin
  have hG' := hG
  simp only [Graph.check, Bool.and_eq_true] at hG'
  obtain ⟨⟨⟨⟨_, hSL⟩, hSR⟩, hcov⟩, _⟩ := hG'
  rw [Mitm.mark_inN, classL_eq, classR_eq] at hin
  simp only [coverOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true] at hcov
  rcases hcov _ (cls_mem hSL t.left) q.val (List.mem_range.2 q.isLt) t.head.val
    (List.mem_range.2 t.head.isLt) _ (cls_mem hSR t.right) with h | ⟨nd, hmem, hst⟩
  · rw [h] at hin; cases hin
  · obtain ⟨i, hi⟩ := nth_of_mem (List.mem_of_mem_take hmem)
    simp only [startOK, Bool.and_eq_true, beq_iff_eq] at hst
    obtain ⟨⟨⟨hq, hLf⟩, hRf⟩, hrest⟩ := hst
    split at hrest
    · rename_i wl h rest hwl hR
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨hh, hfl⟩, hrest⟩ := hrest
      split at hrest
      · rename_i wr hwr
        obtain ⟨l', hl'⟩ := forced_spec (cls_mem hSL) wl t.left hfl
        obtain ⟨r', hr'⟩ := forced_spec (cls_mem hSR) wr t.right hrest
        apply Ltg.reaches_of_abs hwf G.Abs (Graph.abs_step hG) (i, qty nd l' r')
        refine ⟨nd, l', r', hi, ?_, rfl⟩
        have hq' : nd.q = q := Fin.ext hq
        have hh' : h = t.head := Fin.ext hh
        obtain ⟨tl, th, tr⟩ := t
        simp only at hl' hr' hh'
        have fl : flat nd.L.segs ν0 = wl := by rw [cellsOf_spec _ _ hwl, flat_cells]
        have fr : flat rest ν0 = wr := by rw [cellsOf_spec _ _ hwr, flat_cells]
        simp only [SCfg.denote, Side.denote, tailOf, hLf, hRf, if_true, hR, hq', flat,
          Seg.denote, fl, fr, Tape.atR, hl', hr', hh']
        rfl
      · cases hrest
    · cases hrest

end

end MacroGraph
end Utmost
