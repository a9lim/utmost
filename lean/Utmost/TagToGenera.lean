import Utmost.TagToGenera.Defs
import Utmost.TagToGenera.Levels
import Utmost.TagToGenera.Pass
import Utmost.TagToGenera.CockeMinsky

/-!
# From 2-tag systems to Genera Tag with productions of length two

The second link of the chain behind the two-state, fourteen-symbol machine
(`universality/2x14.md`): binary Turing machines, 2-tag systems, Genera Tag,
Grill Tag, the machine. The model translated into is `Utmost/GeneraTag.lean`:
positions modulo 2, every production exactly two symbols long, one halt
symbol. The only published account of this step is a few paragraphs of the
esolangs page (<https://esolangs.org/wiki/Genera_Tag>, "Computational class
and programming tips"); the construction here is that one with its repeated
halving written as a tree.

## The construction

A 2-tag system is a Genera Tag system in which every symbol has odd width
and yields its production at position 0 and nothing at position 1: the
position is the parity that a pass over the word carries into the next. Two
things have to change for the model.

*Productions of length two.* Let `D = depth S` be the least number, at least
two, with `2 ^ D` no less than the longest production. Each tag symbol `a`
has a binary tree of depth `D` whose leaves are its production, padded with
a symbol `ε` of even width that yields `ε ε`. Read at position 0, `a` yields
the two children of the root; a node, of even width, yields its two
children; read at position 1, `a` yields `ε ε`. Positions do not move while
the trees unfold, so after `D` generations the word is the next word of the
tag system's pass, with `ε` between its symbols, at the right position.

*Halting.* The leaves of a halting symbol are the halt symbol and padding,
so the halt symbol appears `D` generations after a halting symbol is read at
position 0, and at no other time. `D` is at least two so that what the
symbols of such a generation yield is nodes: the esolangs page leaves a
program undefined not only when a generation has two halt symbols but also
when the part of the word before the halt symbol would yield another, and
with `D = 1` a halting symbol before the halt symbol could do that.
`Genera.Normal` asks for the first only, which is all that Grill Tag needs
(`universality/grill/lean-tag-to-genera.md`, 2.6).

The alphabet has `size S = k + 2 ^ D * k + 2` symbols: the tag symbols, the
nodes, `ε`, the halt symbol.

## The class

A generation rewrites the whole word, the part after a halting symbol
included, which the tag system never reaches. `Genera.Normal` wants one halt
symbol and no more in the first generation that has any, so `Class` asks
that no word on the tag run has two halting symbols at even indices; those
are the symbols a pass reads, whatever is appended behind them. It also asks
that the run never gets shorter than two symbols, since a tag system halts
on a short word too, and nothing here makes a halt symbol for that.

The tag systems of Turing machines are in the class
(`class_cockeMinsky`): `Utmost/TagToGenera/CockeMinsky.lean` shows that a
word on their runs has at most one *leader* at even indices, and the halting
symbol is a leader. `class_of_leader` is the same criterion for any system.

## Results

- `system`, `word`, `size`: the translation, computable.
- `halts_iff`: on the class, the Genera Tag system halts on the word exactly
  when the tag system does.
- `normal`: on the class, the word is `Genera.Normal`.
- `class_cockeMinsky`: the Cocke–Minsky image is in the class;
  `halts_cockeMinsky` and `normal_cockeMinsky` are the two results above for
  the tag system of a Turing machine.
- `halt_not_mem_gen_prefix` (in `Levels.lean`, for every system and word): a
  generation from the part of a word before its halt symbol has no halt
  symbol. `Genera.Normal` does not ask for this; it is the second undefined
  behaviour of the esolangs page.

The proof has three layers, one file each: generations against passes over
words of leaves (`Levels.lean`), passes against the tag run (`Pass.lean`),
and the definitions (`Defs.lean`).
-/

namespace Utmost

namespace TagToGenera

variable {k : Nat} {S : TwoTag (Fin k)} {w : List (Fin k)}

/-- The tag systems and start words the translation is proved for: no word
    on the run is shorter than two symbols, and none has two halting symbols
    at even indices. -/
def Class : ∀ k : Nat, TwoTag (Fin k) → List (Fin k) → Prop := fun _ S w =>
  S.NeverShort w ∧ ∀ j, (evens (S.run j w)).countP (fun a => (S.prod a).isNone) ≤ 1

/-- On the class, the Genera Tag system halts on the word of `w` exactly when
    the tag system halts on `w`. -/
theorem halts_iff (h : Class k S w) : (system S).Halts (word S w) ↔ S.Halts w :=
  (halts_iff_pass S w).trans ⟨tag_halts_of_pass S w h.1, pass_halts_of_tag S w h.1⟩

/-- On the class, the word of `w` is in the form Grill Tag needs: not empty,
    no halt symbol, and exactly one halt symbol in the first generation that
    has any. -/
theorem normal (h : Class k S w) : (system S).Normal (word S w) where
  ne_nil := by
    have h2 : 2 ≤ w.length := h.1 0
    intro e
    have : w = [] := by simpa [word] using e
    subst this
    simp at h2
  start := by
    intro hm
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
    exact tagSym_ne_halt S a ha
  single n hn := by
    obtain ⟨q, r, rfl, hr⟩ : ∃ q r, n = depth S * q + r ∧ r < depth S :=
      ⟨n / depth S, n % depth S, (split_gen S n).1, (split_gen S n).2⟩
    simp only [halt_system] at hn ⊢
    by_cases h0 : r = 0
    · subst h0
      rw [Nat.add_zero, word_boundary, count_enc_halt]
      refine count_halt_iter S w h.1 h.2 q fun i hi => ?_
      have := hn (depth S * i) (by
        have h₁ : depth S * (i + 1) ≤ depth S * q := Nat.mul_le_mul_left _ hi
        have h₂ := depth_pos S
        rw [Nat.mul_succ] at h₁
        omega)
      rwa [word_boundary, mem_enc_halt] at this
    · have := halt_not_mem_mid S w q (j := r) (by omega) hr
      rw [List.count_eq_zero.mpr this]
      omega

/-- A criterion for the class: the run is never short, and there is a set of
    *leaders* that contains the halting symbols, with at most one leader at
    the even indices of the start word, such that a symbol that is not a
    leader produces none and a leader produces at most one at even and at
    most one at odd indices. -/
theorem class_of_leader (lead : Fin k → Bool) (hs : S.NeverShort w)
    (hH : ∀ a, S.prod a = none → lead a = true)
    (h₁ : ∀ a p, S.prod a = some p → lead a = false → ∀ b ∈ p, lead b = false)
    (h₂ : ∀ a p, S.prod a = some p → (evens p).countP lead ≤ 1 ∧ (odds p).countP lead ≤ 1)
    (hw : (evens w).countP lead ≤ 1) : Class k S w := by
  refine ⟨hs, fun j => Nat.le_trans (List.countP_mono_left ?_)
    (countP_evens_run S lead h₁ h₂ j w hw)⟩
  intro a _ ha
  exact hH a (by simpa using ha)

/-- The tag system of a binary Turing machine, on the start word of any
    configuration, is in the class. -/
theorem class_cockeMinsky {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2) :
    Class _ (CockeMinsky.tagSystem M) (CockeMinsky.tagWord M q t) :=
  ⟨(CockeMinsky.normal_tagSystem M q t).neverShort, halt_once_tagSystem M q t⟩

/-- The Genera Tag system of the tag system of a binary Turing machine halts
    on the word of a configuration exactly when the machine halts from it. -/
theorem halts_cockeMinsky {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2) :
    (system (CockeMinsky.tagSystem M)).Halts
        (word (CockeMinsky.tagSystem M) (CockeMinsky.tagWord M q t)) ↔
      HaltsFrom M q t :=
  (halts_iff (class_cockeMinsky M q t)).trans (CockeMinsky.halts_tagSystem_iff M q t)

/-- The word of a configuration of a binary Turing machine is in the form
    Grill Tag needs. -/
theorem normal_cockeMinsky {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2) :
    (system (CockeMinsky.tagSystem M)).Normal
      (word (CockeMinsky.tagSystem M) (CockeMinsky.tagWord M q t)) :=
  normal (class_cockeMinsky M q t)

/-! ## Example

The tag system `0 → 1 1 2`, `1 → 0`, with `2` halting, on the word `0 0 0`:
it halts after four steps, on `2 0 0`. The trees have depth 2, so the Genera
Tag system has 17 symbols, with `ε = 15` and the halt symbol `16`. The first
pass reads the first and the third `0`; the second starts at position 1 and
reads a `1`, a `1` and the `2`, so the halt symbol appears in generation 4,
once. For the two-state busy beaver the tag system has 90 symbols and the
Genera Tag system 452. -/

namespace Example

/-- `0 → 1 1 2`, `1 → 0`, `2` halting. -/
def toy : TwoTag (Fin 3) where
  prod a :=
    match a.val with
    | 0 => some [1, 1, 2]
    | 1 => some [0]
    | _ => none

example : depth toy = 2 ∧ size toy = 17 := by decide +kernel

example : toy.isHalted (toy.run 3 [0, 0, 0]) = false ∧
    toy.isHalted (toy.run 4 [0, 0, 0]) = true := by
  decide +kernel

example : (iter (system toy).step 2 (Genera.init (word toy [0, 0, 0]))).word.map (·.val) =
    [1, 1, 2, 15, 15, 15, 15, 15, 1, 1, 2, 15] := by
  decide +kernel

example :
    (iter (system toy).step 3 (Genera.init (word toy [0, 0, 0]))).word.count (haltSym toy) = 0 ∧
    (iter (system toy).step 4 (Genera.init (word toy [0, 0, 0]))).word.count (haltSym toy) = 1 := by
  decide +kernel

open CockeMinsky.Example in
example : depth (CockeMinsky.tagSystem bb2) = 2 ∧ size (CockeMinsky.tagSystem bb2) = 452 := by
  decide +kernel

end Example

end TagToGenera

end Utmost
