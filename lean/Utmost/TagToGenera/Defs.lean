import Utmost.GeneraTag
import Utmost.TwoTag

/-!
# From 2-tag systems to Genera Tag: the translation

The definitions of `Utmost/TagToGenera.lean`, and what each symbol of the
Genera Tag system does. The account of the construction is in the header of
that file.
-/

namespace Utmost

namespace TagToGenera

variable {k : Nat}

/-- What the tree of a production ends in: a tag symbol, the symbol that acts
    as the empty word, or the halt symbol. -/
inductive Leaf (k : Nat) where
  | tag (a : Fin k)
  | eps
  | halt
  deriving DecidableEq, Repr

/-- The leaves of the tree of the tag symbol `a`: its production, or the halt
    leaf alone if `a` is a halting symbol. -/
def leaves (S : TwoTag (Fin k)) (a : Fin k) : List (Leaf k) :=
  match S.prod a with
  | none => [.halt]
  | some p => p.map .tag

/-- The largest of `f 0, …, f (n - 1)`. -/
def maxBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxBelow f n) (f n)

theorem le_maxBelow (f : Nat → Nat) {i n : Nat} (h : i < n) : f i ≤ maxBelow f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [maxBelow]
    by_cases hi : i = n
    · subst hi
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- The largest number of leaves of a tree. -/
def maxLen (S : TwoTag (Fin k)) : Nat :=
  maxBelow (fun i => if h : i < k then (leaves S ⟨i, h⟩).length else 0) k

/-- The depth of every tree: the least `D ≥ 2` with `2 ^ D` at least the
    largest number of leaves. A symbol read at position 0 becomes its leaves
    `D` generations later. Depth 1 would do for productions of length two,
    but then the symbols before a halt symbol could yield another in the
    next generation, which the definition of Genera Tag leaves undefined
    (`halt_not_mem_gen_prefix`). -/
def depth (S : TwoTag (Fin k)) : Nat := max 2 ((maxLen S - 1).log2 + 1)

/-- The number of leaves of every tree once padded: `2 ^ depth S`. -/
def width (S : TwoTag (Fin k)) : Nat := 2 ^ depth S

theorem two_le_depth (S : TwoTag (Fin k)) : 2 ≤ depth S := Nat.le_max_left _ _

theorem depth_pos (S : TwoTag (Fin k)) : 0 < depth S :=
  Nat.lt_of_lt_of_le (by decide) (two_le_depth S)

theorem width_pos (S : TwoTag (Fin k)) : 0 < width S := Nat.two_pow_pos _

theorem length_leaves_le (S : TwoTag (Fin k)) (a : Fin k) : (leaves S a).length ≤ width S := by
  have h₁ : (leaves S a).length ≤ maxLen S := by
    have := le_maxBelow (fun i => if h : i < k then (leaves S ⟨i, h⟩).length else 0) a.isLt
    simpa [maxLen] using this
  have h₂ : maxLen S - 1 < 2 ^ ((maxLen S - 1).log2 + 1) := Nat.lt_log2_self
  have h₃ : 2 ^ ((maxLen S - 1).log2 + 1) ≤ width S :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  omega

/-- The number of symbols of the Genera Tag system: the `k` tag symbols,
    `width S` tree nodes for each of them, the empty symbol and the halt
    symbol. -/
def size (S : TwoTag (Fin k)) : Nat := k + width S * k + 2

/-- The tag symbol `a`, as a Genera Tag symbol: index `a`. -/
def tagSym (S : TwoTag (Fin k)) (a : Fin k) : Fin (size S) :=
  ⟨a.val, by unfold size; omega⟩

/-- The symbol that acts as the empty word. -/
def eps (S : TwoTag (Fin k)) : Fin (size S) :=
  ⟨k + width S * k, by unfold size; omega⟩

/-- The halt symbol, the last one. -/
def haltSym (S : TwoTag (Fin k)) : Fin (size S) :=
  ⟨k + width S * k + 1, by unfold size; omega⟩

theorem node_bound (S : TwoTag (Fin k)) (a : Fin k) {h : Nat} (hh : h < width S) :
    k + (width S * a.val + h) < k + width S * k := by
  have : width S * a.val + width S ≤ width S * k := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ a.isLt
  omega

/-- Node `h` of the tree of `a`, in heap numbering: the root is 1 and the
    children of `h` are `2 h` and `2 h + 1`. Only `2 ≤ h < width S` is used;
    the root is the tag symbol itself. -/
def node (S : TwoTag (Fin k)) (a : Fin k) (h : Nat) : Fin (size S) :=
  if hh : h < width S then
    ⟨k + (width S * a.val + h), by have := node_bound S a hh; unfold size; omega⟩
  else eps S

theorem div_width_lt (S : TwoTag (Fin k)) {i : Nat} (h : i < width S * k) : i / width S < k :=
  (Nat.div_lt_iff_lt_mul (width_pos S)).mpr (by rw [Nat.mul_comm]; exact h)

/-- A leaf as a Genera Tag symbol. -/
def enc (S : TwoTag (Fin k)) : Leaf k → Fin (size S)
  | .tag a => tagSym S a
  | .eps => eps S
  | .halt => haltSym S

/-- Leaf `i` of the tree of `a`, the empty symbol past the end. -/
def leafAt (S : TwoTag (Fin k)) (a : Fin k) (i : Nat) : Leaf k := (leaves S a).getD i .eps

/-- Node `h` of the tree of `a` with the leaves as the last row: a node for
    `h < width S`, and leaf `h - width S` from there on. -/
def vnode (S : TwoTag (Fin k)) (a : Fin k) (h : Nat) : Fin (size S) :=
  if h < width S then node S a h else enc S (leafAt S a (h - width S))

/-- The Genera Tag system of a 2-tag system. A tag symbol has odd width; at
    position 0 it yields the two children of the root of its tree, at
    position 1 two empty symbols. A node has even width and yields its two
    children. The empty symbol and the halt symbol have even width and yield
    two empty symbols. -/
def system (S : TwoTag (Fin k)) : Genera (size S) where
  odd y := decide (y.val < k)
  prod y p :=
    if h : y.val < k then
      if p then (eps S, eps S) else (vnode S ⟨y.val, h⟩ 2, vnode S ⟨y.val, h⟩ 3)
    else if h' : y.val < k + width S * k then
      (vnode S ⟨(y.val - k) / width S, div_width_lt S (by omega)⟩
          (2 * ((y.val - k) % width S)),
        vnode S ⟨(y.val - k) / width S, div_width_lt S (by omega)⟩
          (2 * ((y.val - k) % width S) + 1))
    else (eps S, eps S)
  halt := haltSym S

/-- The start word: the tag word, symbol for symbol. -/
def word (S : TwoTag (Fin k)) (w : List (Fin k)) : List (Fin (size S)) := w.map (tagSym S)

/-! ## What each symbol does -/

section Symbols

variable (S : TwoTag (Fin k))

@[simp] theorem halt_system : (system S).halt = haltSym S := rfl

@[simp] theorem odd_tagSym (a : Fin k) : (system S).odd (tagSym S a) = true := by
  simp [system, tagSym]

@[simp] theorem odd_eps : (system S).odd (eps S) = false := by
  simp [system, eps]

@[simp] theorem odd_haltSym : (system S).odd (haltSym S) = false := by
  simp [system, haltSym]
  omega

theorem odd_node (a : Fin k) {h : Nat} (hh : h < width S) :
    (system S).odd (node S a h) = false := by
  simp [system, node, hh]

@[simp] theorem prod_tagSym_false (a : Fin k) :
    (system S).prod (tagSym S a) false = (vnode S a 2, vnode S a 3) := by
  simp [system, tagSym]

@[simp] theorem prod_tagSym_true (a : Fin k) :
    (system S).prod (tagSym S a) true = (eps S, eps S) := by
  simp [system, tagSym]

@[simp] theorem prod_eps (p : Bool) : (system S).prod (eps S) p = (eps S, eps S) := by
  have h₁ : ¬ k + width S * k < k := by omega
  simp [system, eps, h₁]

@[simp] theorem prod_haltSym (p : Bool) : (system S).prod (haltSym S) p = (eps S, eps S) := by
  have h₁ : ¬ k + width S * k + 1 < k := by omega
  have h₂ : ¬ k + width S * k + 1 < k + width S * k := by omega
  simp [system, haltSym, h₁, h₂]

theorem prod_node (a : Fin k) {h : Nat} (hh : h < width S) (p : Bool) :
    (system S).prod (node S a h) p = (vnode S a (2 * h), vnode S a (2 * h + 1)) := by
  have h₁ : ¬ k + (width S * a.val + h) < k := by omega
  have h₂ : k + (width S * a.val + h) < k + width S * k := node_bound S a hh
  have e₀ : k + (width S * a.val + h) - k = width S * a.val + h := by omega
  have e₁ : (width S * a.val + h) / width S = a.val := by
    rw [Nat.mul_add_div (width_pos S), Nat.div_eq_of_lt hh, Nat.add_zero]
  have e₂ : (width S * a.val + h) % width S = h := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hh]
  simp [system, node, hh, h₁, h₂, e₀, e₁, e₂]

theorem tagSym_ne_halt (a : Fin k) : tagSym S a ≠ haltSym S := by
  intro h
  have := congrArg Fin.val h
  simp [tagSym, haltSym] at this
  omega

theorem eps_ne_halt : eps S ≠ haltSym S := by
  intro h
  have := congrArg Fin.val h
  simp only [eps, haltSym] at this
  omega

theorem node_ne_halt (a : Fin k) (h : Nat) : node S a h ≠ haltSym S := by
  unfold node
  split
  · rename_i hh
    intro e
    have := congrArg Fin.val e
    have hb := node_bound S a hh
    simp [haltSym] at this
    omega
  · exact eps_ne_halt S

theorem enc_eq_halt (l : Leaf k) : enc S l = haltSym S ↔ l = .halt := by
  cases l with
  | tag a => simp [enc, tagSym_ne_halt]
  | eps => simp [enc, eps_ne_halt]
  | halt => simp [enc]

theorem vnode_of_lt (a : Fin k) {h : Nat} (hh : h < width S) : vnode S a h = node S a h := by
  simp [vnode, hh]

theorem vnode_width_add (a : Fin k) (i : Nat) :
    vnode S a (width S + i) = enc S (leafAt S a i) := by
  have h₁ : ¬ width S + i < width S := by omega
  simp [vnode, h₁]

end Symbols

end TagToGenera

end Utmost
