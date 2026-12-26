import Utmost.TagToGenera.Defs

/-!
# From 2-tag systems to Genera Tag: generations

`depth S` generations of the Genera Tag system are one step of a system on
words of leaves, `pass`: the leaves read at position 0 are replaced by the
leaves of their trees, which is what a pass of the tag system does to the
word. Between two such steps the word is made of tree nodes and empty symbols
(`lvl`), and has no halt symbol.

- `pass_step`: `depth S` generations from the word of `c` give the word of
  `pass S c`.
- `iter_pass`, `iter_mid`: every generation of a run in closed form.
- `halts_iff_pass`: the Genera Tag system halts exactly when some word of
  the run of `pass` has a halt leaf.
- `word_boundary`, `halt_not_mem_mid`, `count_enc_halt`: the halt symbols of
  a generation.
- `halt_not_mem_gen_prefix`: a generation from the part of a word before its
  halt symbol has no halt symbol.
-/

namespace Utmost

namespace TagToGenera

/-- The last of `n + 1` steps. -/
theorem iter_succ' {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := by
  rw [iter_add]
  rfl

variable {k : Nat}

/-! ## Generations over words of one kind -/

theorem gen_append {n : Nat} (G : Genera n) (u v : List (Fin n)) (p : Bool) :
    G.gen (u ++ v) p =
      ((G.gen u p).1 ++ (G.gen v (G.gen u p).2).1, (G.gen v (G.gen u p).2).2) := by
  induction u generalizing p with
  | nil => simp [Genera.gen]
  | cons y u ih => simp [Genera.gen, ih]

theorem gen_replicate_eps (S : TwoTag (Fin k)) (n : Nat) (p : Bool) :
    (system S).gen (List.replicate n (eps S)) p = (List.replicate (2 * n) (eps S), p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 from by omega]
    simp [List.replicate_succ, Genera.gen, ih]

/-- A generation over nodes of the tree of `a`: each yields its children. -/
theorem gen_map_vnode (S : TwoTag (Fin k)) (a : Fin k) (l : List Nat)
    (hl : ∀ h ∈ l, h < width S) (p : Bool) :
    (system S).gen (l.map (vnode S a)) p =
      (l.flatMap (fun h => [vnode S a (2 * h), vnode S a (2 * h + 1)]), p) := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    have hh : h < width S := hl h (by simp)
    have ih' := ih fun h' hm => hl h' (by simp [hm])
    simp [Genera.gen, vnode_of_lt S a hh, odd_node S a hh, prod_node S a hh, ih']

theorem flatMap_range'_double {β : Type} (f : Nat → β) (s n : Nat) :
    (List.range' s n).flatMap (fun h => [f (2 * h), f (2 * h + 1)]) =
      (List.range' (2 * s) (2 * n)).map f := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 from by omega, List.range'_succ, List.range'_succ,
      List.range'_succ, List.flatMap_cons, ih (s + 1),
      show 2 * (s + 1) = 2 * s + 1 + 1 from by omega]
    rfl

/-- Row `j` of the tree of `a`: the nodes `2 ^ j, …, 2 ^ (j + 1) - 1`. Row
    `depth S` is the leaves. -/
def row (S : TwoTag (Fin k)) (a : Fin k) (j : Nat) : List (Fin (size S)) :=
  (List.range' (2 ^ j) (2 ^ j)).map (vnode S a)

theorem lt_width_of_mem_row (S : TwoTag (Fin k)) {j h : Nat} (hj : j < depth S)
    (hm : h ∈ List.range' (2 ^ j) (2 ^ j)) : h < width S := by
  have h₁ := (List.mem_range'_1.mp hm).2
  have h₂ : 2 ^ (j + 1) ≤ 2 ^ depth S := Nat.pow_le_pow_right (by omega) hj
  have h₃ : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
  unfold width
  omega

/-- A generation takes a row to the next. -/
theorem gen_row (S : TwoTag (Fin k)) (a : Fin k) {j : Nat} (hj : j < depth S) (p : Bool) :
    (system S).gen (row S a j) p = (row S a (j + 1), p) := by
  unfold row
  rw [gen_map_vnode S a _ (fun h hm => lt_width_of_mem_row S hj hm) p,
    flatMap_range'_double (vnode S a), show 2 ^ (j + 1) = 2 * 2 ^ j from by
      rw [Nat.pow_succ, Nat.mul_comm]]

theorem map_getD_range' {α : Type} (d : α) (n : Nat) :
    ∀ (l : List α) (s : Nat), l.length ≤ n →
      (List.range' s n).map (fun i => l.getD (i - s) d) =
        l ++ List.replicate (n - l.length) d := by
  induction n with
  | zero =>
    intro l s h
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rfl
  | succ n ih =>
    intro l s h
    rw [List.range'_succ]
    cases l with
    | nil =>
      have := ih [] (s + 1) (by simp)
      simp at this
      simp [List.replicate_succ, this]
    | cons x l =>
      have hlen : l.length ≤ n := by simpa using h
      have := ih l (s + 1) hlen
      have hc : (List.range' (s + 1) n).map (fun i => (x :: l).getD (i - s) d) =
          (List.range' (s + 1) n).map (fun i => l.getD (i - (s + 1)) d) := by
        apply List.map_congr_left
        intro i hi
        have := (List.mem_range'_1.mp hi).1
        rw [show i - s = (i - (s + 1)) + 1 from by omega, List.getD_cons_succ]
      simp only [List.map_cons, Nat.sub_self, List.getD_cons_zero, hc, this, List.length_cons,
        Nat.succ_sub_succ, List.cons_append]

/-! ## Words of leaves -/

/-- Whether the leaf is a tag symbol; these are the symbols of odd width. -/
def Leaf.isTag : Leaf k → Bool
  | .tag _ => true
  | _ => false

theorem odd_enc (S : TwoTag (Fin k)) (l : Leaf k) : (system S).odd (enc S l) = l.isTag := by
  cases l <;> simp [enc, Leaf.isTag]

/-- What a leaf read at position `p` has become `j` generations later: row
    `j` of its tree for a tag symbol read at position 0, empty symbols
    otherwise. -/
def blk (S : TwoTag (Fin k)) (j : Nat) : Leaf k → Bool → List (Fin (size S))
  | .tag a, false => row S a j
  | _, _ => List.replicate (2 ^ j) (eps S)

/-- What a word of leaves read from position `p` has become `j` generations
    later. -/
def lvl (S : TwoTag (Fin k)) (j : Nat) : List (Leaf k) → Bool → List (Fin (size S))
  | [], _ => []
  | l :: L, p => blk S j l p ++ lvl S j L (p ^^ l.isTag)

/-- The position after a word of leaves read from position `p`. -/
def endPos : List (Leaf k) → Bool → Bool
  | [], p => p
  | l :: L, p => endPos L (p ^^ l.isTag)

/-- The leaves a leaf read at position `p` becomes: the padded leaves of its
    tree for a tag symbol read at position 0, empty leaves otherwise. -/
def passBlk (S : TwoTag (Fin k)) : Leaf k → Bool → List (Leaf k)
  | .tag a, false => leaves S a ++ List.replicate (width S - (leaves S a).length) .eps
  | _, _ => List.replicate (width S) .eps

/-- The word of leaves that a word of leaves read from position `p` becomes
    after `depth S` generations. -/
def passWord (S : TwoTag (Fin k)) : List (Leaf k) → Bool → List (Leaf k)
  | [], _ => []
  | l :: L, p => passBlk S l p ++ passWord S L (p ^^ l.isTag)

/-- `depth S` generations at once, on a word of leaves and a position. -/
def pass (S : TwoTag (Fin k)) (c : List (Leaf k) × Bool) : List (Leaf k) × Bool :=
  (passWord S c.1 c.2, endPos c.1 c.2)

/-- A word of leaves and a position as a configuration of the Genera Tag
    system. -/
def encC (S : TwoTag (Fin k)) (c : List (Leaf k) × Bool) : Genera.Config (size S) :=
  ⟨c.1.map (enc S), c.2⟩

theorem prod_enc (S : TwoTag (Fin k)) (l : Leaf k) (p : Bool) :
    [((system S).prod (enc S l) p).1, ((system S).prod (enc S l) p).2] = blk S 1 l p := by
  cases l <;> cases p <;> simp [enc, blk, row, List.range']

/-- The first generation from a word of leaves. -/
theorem gen_enc (S : TwoTag (Fin k)) (L : List (Leaf k)) (p : Bool) :
    (system S).gen (L.map (enc S)) p = (lvl S 1 L p, endPos L p) := by
  induction L generalizing p with
  | nil => rfl
  | cons l L ih =>
    have := prod_enc S l p
    simp only [List.map_cons, Genera.gen, odd_enc, ih, lvl, endPos]
    rw [← this]
    rfl

theorem gen_blk (S : TwoTag (Fin k)) {j : Nat} (hj : j < depth S) (l : Leaf k) (p p' : Bool) :
    (system S).gen (blk S j l p) p' = (blk S (j + 1) l p, p') := by
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  cases l <;> cases p <;> simp only [blk, gen_row S _ hj, gen_replicate_eps, hpow]

/-- A later generation, before the leaves. -/
theorem gen_lvl (S : TwoTag (Fin k)) {j : Nat} (hj : j < depth S) (L : List (Leaf k))
    (p p' : Bool) : (system S).gen (lvl S j L p) p' = (lvl S (j + 1) L p, p') := by
  induction L generalizing p with
  | nil => rfl
  | cons l L ih => simp only [lvl, gen_append, gen_blk S hj, ih]

theorem row_depth (S : TwoTag (Fin k)) (a : Fin k) :
    row S a (depth S) =
      (leaves S a ++ List.replicate (width S - (leaves S a).length) Leaf.eps).map (enc S) := by
  have h₁ : (List.range' (width S) (width S)).map (vnode S a) =
      ((List.range' (width S) (width S)).map
        (fun i => (leaves S a).getD (i - width S) Leaf.eps)).map (enc S) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have hge := (List.mem_range'_1.mp hi).1
    have := vnode_width_add S a (i - width S)
    rw [show width S + (i - width S) = i from by omega] at this
    rw [this]
    rfl
  show (List.range' (width S) (width S)).map (vnode S a) = _
  rw [h₁, map_getD_range' _ _ _ _ (length_leaves_le S a)]

theorem blk_depth (S : TwoTag (Fin k)) (l : Leaf k) (p : Bool) :
    blk S (depth S) l p = (passBlk S l p).map (enc S) := by
  have hrep : List.replicate (2 ^ depth S) (eps S) =
      (List.replicate (width S) (Leaf.eps : Leaf k)).map (enc S) := by
    rw [List.map_replicate]
    rfl
  cases l <;> cases p <;> simp only [blk, passBlk, row_depth, hrep]

/-- After `depth S` generations the word is a word of leaves again. -/
theorem lvl_depth (S : TwoTag (Fin k)) (L : List (Leaf k)) (p : Bool) :
    lvl S (depth S) L p = (passWord S L p).map (enc S) := by
  induction L generalizing p with
  | nil => rfl
  | cons l L ih => simp only [lvl, passWord, blk_depth, ih, List.map_append]

/-- No halt symbol among the nodes. -/
theorem halt_not_mem_lvl (S : TwoTag (Fin k)) {j : Nat} (hj : j < depth S) (L : List (Leaf k))
    (p : Bool) : haltSym S ∉ lvl S j L p := by
  have hrow : ∀ a : Fin k, haltSym S ∉ row S a j := by
    intro a hm
    obtain ⟨h, hh, he⟩ := List.mem_map.mp hm
    rw [vnode_of_lt S a (lt_width_of_mem_row S hj hh)] at he
    exact node_ne_halt S a h he
  have hrep : haltSym S ∉ List.replicate (2 ^ j) (eps S) := by
    intro hm
    exact eps_ne_halt S (List.mem_replicate.mp hm).2.symm
  induction L generalizing p with
  | nil => simp [lvl]
  | cons l L ih =>
    intro hm
    rw [lvl, List.mem_append] at hm
    cases hm with
    | inl hm =>
      cases l <;> cases p <;> simp only [blk] at hm
      all_goals first | exact hrow _ hm | exact hrep hm
    | inr hm => exact ih _ hm

/-! ## The run, generation by generation -/

/-- The generations `1, …, depth S` from a word of leaves. -/
theorem iter_lvl (S : TwoTag (Fin k)) (L : List (Leaf k)) (p : Bool) (j : Nat)
    (hj : j < depth S) :
    iter (system S).step (j + 1) ⟨L.map (enc S), p⟩ = ⟨lvl S (j + 1) L p, endPos L p⟩ := by
  induction j with
  | zero =>
    show (system S).step ⟨L.map (enc S), p⟩ = _
    simp only [Genera.step, gen_enc]
  | succ j ih =>
    rw [iter_succ', ih (by omega)]
    simp only [Genera.step, gen_lvl S hj]

/-- `depth S` generations are one step of `pass`. -/
theorem pass_step (S : TwoTag (Fin k)) (c : List (Leaf k) × Bool) :
    iter (system S).step (depth S) (encC S c) = encC S (pass S c) := by
  have h := iter_lvl S c.1 c.2 (depth S - 1) (by have := depth_pos S; omega)
  rw [show depth S - 1 + 1 = depth S from by have := depth_pos S; omega, lvl_depth] at h
  exact h

theorem iter_pass (S : TwoTag (Fin k)) (n : Nat) (c : List (Leaf k) × Bool) :
    iter (system S).step (depth S * n) (encC S c) = encC S (iter (pass S) n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [show depth S * (n + 1) = depth S + depth S * n from by rw [Nat.mul_succ, Nat.add_comm],
      iter_add, pass_step, ih]
    rfl

/-- The word of a generation that is not a multiple of `depth S`. -/
theorem iter_mid (S : TwoTag (Fin k)) (n : Nat) (c : List (Leaf k) × Bool) {j : Nat}
    (h0 : 0 < j) (hj : j < depth S) :
    (iter (system S).step (depth S * n + j) (encC S c)).word =
      lvl S j (iter (pass S) n c).1 (iter (pass S) n c).2 := by
  rw [iter_add, iter_pass]
  have h := iter_lvl S (iter (pass S) n c).1 (iter (pass S) n c).2 (j - 1) (by omega)
  rw [show j - 1 + 1 = j from by omega] at h
  show (iter (system S).step j ⟨(iter (pass S) n c).1.map (enc S), (iter (pass S) n c).2⟩).word = _
  rw [h]

/-- The start configuration of the Genera Tag system is the word of leaves
    of the tag word, at position 0. -/
theorem init_word (S : TwoTag (Fin k)) (w : List (Fin k)) :
    Genera.init (word S w) = encC S (w.map .tag, false) := by
  simp only [Genera.init, encC, word, List.map_map]
  rfl

/-- The start of the run of `pass` on a tag word. -/
def start (w : List (Fin k)) : List (Leaf k) × Bool := (w.map .tag, false)

theorem mem_enc_halt (S : TwoTag (Fin k)) (L : List (Leaf k)) :
    haltSym S ∈ L.map (enc S) ↔ Leaf.halt ∈ L := by
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := List.mem_map.mp h
    rw [enc_eq_halt] at he
    exact he ▸ hl
  · intro h
    exact List.mem_map.mpr ⟨.halt, h, rfl⟩

theorem count_enc_halt (S : TwoTag (Fin k)) (L : List (Leaf k)) :
    (L.map (enc S)).count (haltSym S) = L.count .halt := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    cases l with
    | tag a => simp [enc, tagSym_ne_halt, ih]
    | eps => simp [enc, eps_ne_halt, ih]
    | halt => simp [enc, ih]

/-- Generation `depth S * n` is the `n`-th word of the run of `pass`. -/
theorem word_boundary (S : TwoTag (Fin k)) (w : List (Fin k)) (n : Nat) :
    (iter (system S).step (depth S * n) (Genera.init (word S w))).word =
      (iter (pass S) n (start w)).1.map (enc S) := by
  rw [init_word, iter_pass]
  rfl

/-- The other generations have no halt symbol. -/
theorem halt_not_mem_mid (S : TwoTag (Fin k)) (w : List (Fin k)) (n : Nat) {j : Nat}
    (h0 : 0 < j) (hj : j < depth S) :
    haltSym S ∉ (iter (system S).step (depth S * n + j) (Genera.init (word S w))).word := by
  rw [init_word, iter_mid S n _ h0 hj]
  exact halt_not_mem_lvl S hj _ _

/-- A generation number as a number of passes and a level. -/
theorem split_gen (S : TwoTag (Fin k)) (g : Nat) :
    g = depth S * (g / depth S) + g % depth S ∧ g % depth S < depth S :=
  ⟨(Nat.div_add_mod g (depth S)).symm, Nat.mod_lt _ (depth_pos S)⟩

/-- The Genera Tag system halts on the word of `w` exactly when some word of
    the run of `pass` has a halt leaf. -/
theorem halts_iff_pass (S : TwoTag (Fin k)) (w : List (Fin k)) :
    (system S).Halts (word S w) ↔ ∃ n, Leaf.halt ∈ (iter (pass S) n (start w)).1 := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hsplit, hlt⟩ := split_gen S g
    rw [hsplit] at hg
    by_cases h0 : g % depth S = 0
    · rw [h0, Nat.add_zero, halt_system, word_boundary, mem_enc_halt] at hg
      exact ⟨_, hg⟩
    · exact absurd hg (halt_not_mem_mid S w _ (by omega) hlt)
  · rintro ⟨n, hn⟩
    refine ⟨depth S * n, ?_⟩
    rw [halt_system, word_boundary, mem_enc_halt]
    exact hn

/-- The second thing Genera Tag leaves undefined does not happen: when a
    generation has a halt symbol, a generation from the part of the word
    before it, at any position, has none. The symbols before the halt symbol
    are leaves, and what leaves yield is nodes, since `depth S ≥ 2`. -/
theorem halt_not_mem_gen_prefix (S : TwoTag (Fin k)) (w : List (Fin k)) (n : Nat)
    (pre post : List (Fin (size S)))
    (h : (iter (system S).step n (Genera.init (word S w))).word =
      pre ++ (system S).halt :: post) (p : Bool) :
    (system S).halt ∉ ((system S).gen pre p).1 := by
  obtain ⟨hsplit, hlt⟩ := split_gen S n
  have hmem : haltSym S ∈ (iter (system S).step n (Genera.init (word S w))).word := by
    rw [h]
    simp
  rw [hsplit] at h hmem
  by_cases h0 : n % depth S = 0
  · rw [h0, Nat.add_zero, word_boundary] at h
    obtain ⟨L₁, L₂, _, h₁, _⟩ := List.map_eq_append_iff.mp h
    rw [← h₁, gen_enc]
    exact halt_not_mem_lvl S (two_le_depth S) L₁ p
  · exact absurd hmem (halt_not_mem_mid S w _ (by omega) hlt)

end TagToGenera

end Utmost
