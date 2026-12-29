import Decidability.M4N2.Counters.NestedAT2Word

/-!
# AT2: a suffix abstraction of the frontier map

Gemini's proof of `∀ w, Stops w` (`decidability/targets/4x2-nested-counter.md`, "AT2 lane")
runs `F` and `G` on words whose far part is unknown: a *pattern* `p` stands for every word
that starts with `p` (nearest cell first; in tape order, every word that ends in `p`). The
abstraction `abm` computes, for a pattern, a set of patterns that covers every value of `F` (or
`G`) on the words it stands for, by the same recursion as `fg`, with the far part unknown:
- when the recursion runs out of known cells it uses the images of `F` and `G` (`BF0`, …, `BG2`,
  the words they can end with, proved here by induction: `base_all`);
- an output of `F` never starts with `1^k 0 1` or `1^k 0 0 0 1` (`F_not_bad`), so such patterns
  are dropped (`filt`);
- the nested call `F(F(y))` truncates the inner patterns to `|y| + 2` cells (Gemini's choice,
  which keeps the computation small).

Sets of patterns are binary tries closed under extension (`PT`), so taking the union and
dropping covered patterns cost nothing. The nested calls are memoized in a trie keyed by the
pattern (`MT`): the kernel evaluates the memo once, and without it the same calls repeat about
five times over. Soundness is the claim `FC` for every result and every memo entry
(`abm_sound`).

`closeM` is the closure check: from a set of patterns, apply the abstraction layer by layer
until every pattern is covered by a set `K` of patterns already known to stop. If it returns
`true`, every word covered by the start stops (`closeM_sound`).
-/

namespace Decidability.M4N2.Counters.NestedAT2

/-! ## Sets of patterns -/

/-- A set of patterns closed under extension: `all` covers every word, `none` none, and
    `node z o` the words whose first cell is `0` and rest is covered by `z`, or `1` and `o`. -/
inductive PT
  | none
  | all
  | node (z o : PT)
  deriving DecidableEq, Repr

/-- `S` covers `w`: some pattern of `S` is a prefix of `w`. -/
def PT.covers : PT → List Bool → Bool
  | .none, _ => false
  | .all, _ => true
  | .node _ _, [] => false
  | .node z _, false :: w => z.covers w
  | .node _ o, true :: w => o.covers w

def nd : PT → PT → PT
  | .none, .none => .none
  | z, o => .node z o

theorem covers_nd (z o : PT) (w : List Bool) : (nd z o).covers w = (PT.node z o).covers w := by
  cases z <;> cases o <;> try rfl
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

def PT.union : PT → PT → PT
  | .none, s => s
  | .all, _ => .all
  | .node z o, .none => .node z o
  | .node _ _, .all => .all
  | .node z o, .node z' o' => nd (z.union z') (o.union o')

theorem covers_union : ∀ (S S' : PT) (w : List Bool),
    (S.union S').covers w = (S.covers w || S'.covers w)
  | .none, s, w => by simp [PT.union, PT.covers]
  | .all, _, w => by simp [PT.union, PT.covers]
  | .node z o, .none, w => by simp [PT.union, PT.covers]
  | .node _ _, .all, w => by simp [PT.union, PT.covers]
  | .node z o, .node z' o', w => by
    rw [PT.union, covers_nd]
    match w with
    | [] => rfl
    | false :: w => exact covers_union z z' w
    | true :: w => exact covers_union o o' w

/-- Prepend a word to every pattern. -/
def pfx : List Bool → PT → PT
  | [], s => s
  | false :: q, s => nd (pfx q s) .none
  | true :: q, s => nd .none (pfx q s)

theorem covers_pfx : ∀ (q : List Bool) (S : PT) (c : List Bool), (pfx q S).covers (q ++ c) = S.covers c
  | [], _, _ => rfl
  | false :: q, S, c => by rw [pfx, covers_nd]; exact covers_pfx q S c
  | true :: q, S, c => by rw [pfx, covers_nd]; exact covers_pfx q S c

/-- Cut every pattern to its first `k` cells. -/
def trunc : Nat → PT → PT
  | _, .none => .none
  | 0, _ => .all
  | _ + 1, .all => .all
  | k + 1, .node z o => nd (trunc k z) (trunc k o)

theorem covers_trunc : ∀ (k : Nat) (S : PT) (c : List Bool), S.covers c = true →
    (trunc k S).covers c = true
  | _, .none, _, h => by simp [PT.covers] at h
  | 0, .all, _, _ => rfl
  | 0, .node _ _, _, _ => rfl
  | _ + 1, .all, _, _ => rfl
  | k + 1, .node z o, c, h => by
    rw [trunc, covers_nd]
    match c, h with
    | false :: c, h => exact covers_trunc k z c h
    | true :: c, h => exact covers_trunc k o c h

/-- A word an output of `F` never is: `1^k 0 1 …` or `1^k 0 0 0 1 …`. -/
def bad : List Bool → Bool
  | true :: x => bad x
  | false :: true :: _ => true
  | false :: false :: false :: true :: _ => true
  | _ => false

def f000 : PT → PT
  | .node z _ => nd z .none
  | s => s

def f00 : PT → PT
  | .node z o => nd (f000 z) o
  | s => s

def f0 : PT → PT
  | .node z _ => nd (f00 z) .none
  | s => s

/-- Drop the patterns that start with `1^k 0 1` or `1^k 0 0 0 1`. -/
def filt : PT → PT
  | .node z o => nd (f0 z) (filt o)
  | s => s

theorem covers_f0 (S : PT) (c : List Bool) (h : S.covers c = true) (hb : bad (false :: c) = false) :
    (f0 S).covers c = true := by
  match S, c, h with
  | .all, _, _ => rfl
  | .node z o, false :: c, h =>
    rw [f0, covers_nd]
    show (f00 z).covers c = true
    match z, c, h with
    | .all, _, _ => rfl
    | .node z1 o1, false :: c, h =>
      rw [f00, covers_nd]
      show (f000 z1).covers c = true
      match z1, c, h with
      | .all, _, _ => rfl
      | .node z2 o2, false :: c, h => rw [f000, covers_nd]; exact h
      | .node z2 o2, true :: c, h => simp [bad] at hb
    | .node z1 o1, true :: c, h => rw [f00, covers_nd]; exact h
  | .node z o, true :: c, h => simp [bad] at hb

theorem covers_filt : ∀ (S : PT) (c : List Bool), S.covers c = true → bad c = false →
    (filt S).covers c = true
  | .none, _, h, _ => h
  | .all, _, h, _ => h
  | .node z o, false :: c, h, hb => by
    rw [filt, covers_nd]
    exact covers_f0 z c h hb
  | .node z o, true :: c, h, hb => by
    rw [filt, covers_nd]
    exact covers_filt o c h hb

/-- The patterns of a set, as words. -/
def leaves : PT → List (List Bool)
  | .none => []
  | .all => [[]]
  | .node z o => (leaves z).map (false :: ·) ++ (leaves o).map (true :: ·)

theorem leaves_covers : ∀ (S : PT) (c : List Bool), S.covers c = true →
    ∃ q ∈ leaves S, q <+: c
  | .none, _, h => by simp [PT.covers] at h
  | .all, c, _ => ⟨[], by simp [leaves], List.nil_prefix⟩
  | .node z o, false :: c, h => by
    obtain ⟨q, hq, hp⟩ := leaves_covers z c h
    exact ⟨false :: q, by simp [leaves, hq], List.cons_prefix_cons.2 ⟨rfl, hp⟩⟩
  | .node z o, true :: c, h => by
    obtain ⟨q, hq, hp⟩ := leaves_covers o c h
    exact ⟨true :: q, by simp [leaves, hq], List.cons_prefix_cons.2 ⟨rfl, hp⟩⟩

/-- Every pattern of `S` is covered by `B`. -/
def subsumed : PT → PT → Bool
  | .none, _ => true
  | _, .all => true
  | .all, _ => false
  | .node _ _, .none => false
  | .node z o, .node z' o' => subsumed z z' && subsumed o o'

theorem covers_of_subsumed : ∀ (S B : PT) (c : List Bool), subsumed S B = true →
    S.covers c = true → B.covers c = true
  | .none, _, _, _, h => by simp [PT.covers] at h
  | _, .all, _, _, _ => rfl
  | .all, .none, _, h, _ => by simp [subsumed] at h
  | .all, .node _ _, _, h, _ => by simp [subsumed] at h
  | .node _ _, .none, _, h, _ => by simp [subsumed] at h
  | .node z o, .node z' o', false :: c, h, hc => by
    simp only [subsumed, Bool.and_eq_true] at h
    exact covers_of_subsumed z z' c h.1 hc
  | .node z o, .node z' o', true :: c, h, hc => by
    simp only [subsumed, Bool.and_eq_true] at h
    exact covers_of_subsumed o o' c h.2 hc

/-- The patterns of `S` not covered by `K` (keeping a pattern that `K` covers only in part). -/
def PT.diff : PT → PT → PT
  | .none, _ => .none
  | _, .all => .none
  | .all, .none => .all
  | .all, .node _ _ => .all
  | .node z o, .none => .node z o
  | .node z o, .node z' o' => nd (z.diff z') (o.diff o')

theorem covers_diff : ∀ (S K : PT) (w : List Bool), S.covers w = true → K.covers w = false →
    (S.diff K).covers w = true
  | .none, _, _, h, _ => h
  | .all, .all, _, _, hK => by simp [PT.covers] at hK
  | .node _ _, .all, _, _, hK => by simp [PT.covers] at hK
  | .all, .none, _, h, _ => h
  | .all, .node _ _, _, h, _ => h
  | .node z o, .none, _, h, _ => h
  | .node z o, .node z' o', false :: w, h, hK => by
    rw [PT.diff, covers_nd]; exact covers_diff z z' w h hK
  | .node z o, .node z' o', true :: w, h, hK => by
    rw [PT.diff, covers_nd]; exact covers_diff o o' w h hK

/-- A set from a list of patterns. -/
def ofList : List (List Bool) → PT
  | [] => .none
  | p :: ps => (pfx p .all).union (ofList ps)

theorem covers_pfx_all (q c : List Bool) : (pfx q .all).covers (q ++ c) = true := by
  rw [covers_pfx]; rfl

theorem covers_of_prefix {q w : List Bool} (h : q <+: w) : (pfx q .all).covers w = true := by
  obtain ⟨t, rfl⟩ := h
  exact covers_pfx_all q t

/-! ## What `F` never writes -/

theorem G_not_01 (w x : List Bool) : G w ≠ .word (false :: true :: x) := by
  match w with
  | [] => simp [G_nil]
  | [true] => simp [G_one]
  | [true, false] => simp [G_onezero]
  | false :: w => rw [G_zero]; cases G w <;> simp [Res.map]
  | true :: true :: w => simp
  | true :: false :: true :: w => simp
  | true :: false :: false :: y => rw [G_onezerozero]; cases F y <;> simp [Res.map]

theorem bad_zz (g : List Bool) (hg : ∀ x, g ≠ false :: true :: x) :
    bad (false :: false :: g) = false := by
  match g with
  | [] => rfl
  | [b] => cases b <;> rfl
  | false :: false :: _ => rfl
  | true :: _ => rfl
  | false :: true :: x => exact absurd rfl (hg x)

theorem F_not_bad_aux : ∀ (L : Nat) (w c : List Bool), w.length < L → F w = .word c → bad c = false
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | L + 1, w, c, hL, h => by
    match w with
    | [] => simp [F_nil] at h
    | [true] => simp [F_one] at h
    | [true, false] => simp [F_onezero] at h
    | false :: w =>
      rw [F_zero] at h
      cases hG : G w with
      | word g =>
        rw [hG] at h
        simp only [Res.map_word, Res.word.injEq] at h
        subst h
        exact bad_zz g (fun x e => G_not_01 w x (e ▸ hG))
      | stop => rw [hG] at h; simp at h
      | fuel => exact absurd hG (G_ne_fuel w)
    | true :: true :: w =>
      rw [F_oneone] at h
      cases hG : G w with
      | word g =>
        rw [hG] at h
        simp only [Res.map_word, Res.word.injEq] at h
        subst h
        show bad (false :: false :: g) = false
        exact bad_zz g (fun x e => G_not_01 w x (e ▸ hG))
      | stop => rw [hG] at h; simp at h
      | fuel => exact absurd hG (G_ne_fuel w)
    | true :: false :: true :: w => simp at h
    | true :: false :: false :: y =>
      rw [F_onezerozero] at h
      cases h1 : F y with
      | word c1 =>
        rw [h1] at h
        simp only [Res.bind_word] at h
        cases h2 : F c1 with
        | word c2 =>
          rw [h2] at h
          simp only [Res.map_word, Res.word.injEq] at h
          subst h
          have l1 := F_len h1
          simp only [List.length_cons] at hL
          exact F_not_bad_aux L c1 c2 (by omega) h2
        | stop => rw [h2] at h; simp at h
        | fuel => exact absurd h2 (F_ne_fuel c1)
      | stop => rw [h1] at h; simp at h
      | fuel => exact absurd h1 (F_ne_fuel y)

/-- `F` never writes `1^k 0 1 …` or `1^k 0 0 0 1 …` (Gemini's Lemmas 1 and 2). -/
theorem F_not_bad {w c : List Bool} (h : F w = .word c) : bad c = false :=
  F_not_bad_aux _ w c (Nat.lt_succ_self _) h

/-! ## Claims -/

/-- `F` (`true`) or `G` (`false`) as one map. -/
abbrev FG (b : Bool) (w : List Bool) : Res := fg (w.length + 1) b w

/-- The claim of an abstract result: on every word that starts with `p`, every value of the
    map is covered by `S`. -/
def FC (b : Bool) (p : List Bool) (S : PT) : Prop :=
  ∀ w c, p <+: w → FG b w = .word c → S.covers c = true

theorem fc_mono {b : Bool} {p : List Bool} {S S' : PT} (h : FC b p S)
    (hs : ∀ c, S.covers c = true → S'.covers c = true) : FC b p S' :=
  fun w c hp hw => hs c (h w c hp hw)

theorem fc_subsumed {b : Bool} {p : List Bool} {S B : PT} (h : FC b p S) (hs : subsumed S B = true) :
    FC b p B := fc_mono h (fun c => covers_of_subsumed S B c hs)

theorem fc_all (b : Bool) (p : List Bool) : FC b p .all := fun _ _ _ _ => rfl

theorem prefix_cons {a : Bool} {p w : List Bool} (h : a :: p <+: w) :
    ∃ w', w = a :: w' ∧ p <+: w' := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨p ++ t, rfl, List.prefix_append p t⟩

theorem fc_zeroF {p : List Bool} {S : PT} (h : FC false p S) :
    FC true (false :: p) (filt (pfx [false, false] S)) := by
  intro w c hp hw
  obtain ⟨w', rfl, hp'⟩ := prefix_cons hp
  have hF : F (false :: w') = .word c := hw
  rw [F_zero] at hF
  cases hG : G w' with
  | word g =>
    rw [hG] at hF
    simp only [Res.map_word, Res.word.injEq] at hF
    subst hF
    refine covers_filt _ _ ?_ (F_not_bad hw)
    exact (covers_pfx [false, false] S g).trans (h w' g hp' hG)
  | stop => rw [hG] at hF; simp at hF
  | fuel => exact absurd hG (G_ne_fuel w')

theorem fc_oneoneF {p : List Bool} {S : PT} (h : FC false p S) :
    FC true (true :: true :: p) (filt (pfx [true, false, false] S)) := by
  intro w c hp hw
  obtain ⟨w1, rfl, hp1⟩ := prefix_cons hp
  obtain ⟨w', rfl, hp'⟩ := prefix_cons hp1
  have hF : F (true :: true :: w') = .word c := hw
  rw [F_oneone] at hF
  cases hG : G w' with
  | word g =>
    rw [hG] at hF
    simp only [Res.map_word, Res.word.injEq] at hF
    subst hF
    refine covers_filt _ _ ?_ (F_not_bad hw)
    exact (covers_pfx [true, false, false] S g).trans (h w' g hp' hG)
  | stop => rw [hG] at hF; simp at hF
  | fuel => exact absurd hG (G_ne_fuel w')

theorem fc_halt (b : Bool) (p : List Bool) : FC b (true :: false :: true :: p) .none := by
  intro w c hp hw
  obtain ⟨w1, rfl, hp1⟩ := prefix_cons hp
  obtain ⟨w2, rfl, hp2⟩ := prefix_cons hp1
  obtain ⟨w', rfl, _⟩ := prefix_cons hp2
  cases b
  · have : G (true :: false :: true :: w') = .word c := hw
    simp at this
  · have : F (true :: false :: true :: w') = .word c := hw
    simp at this

/-- The nested rule: `F(y 0 0 1) = F(F(y)) 1`, with the inner patterns cut to `k` cells. -/
theorem fc_nestF {y : List Bool} {S1 U : PT} (k : Nat) (h1 : FC true y S1)
    (h2 : ∀ s ∈ leaves (trunc k S1), FC true s U) :
    FC true (true :: false :: false :: y) (filt (pfx [true] U)) := by
  intro w c hp hw
  obtain ⟨w1, rfl, hp1⟩ := prefix_cons hp
  obtain ⟨w2, rfl, hp2⟩ := prefix_cons hp1
  obtain ⟨w', rfl, hp'⟩ := prefix_cons hp2
  have hF : F (true :: false :: false :: w') = .word c := hw
  rw [F_onezerozero] at hF
  cases e1 : F w' with
  | word c1 =>
    rw [e1] at hF
    simp only [Res.bind_word] at hF
    cases e2 : F c1 with
    | word c2 =>
      rw [e2] at hF
      simp only [Res.map_word, Res.word.injEq] at hF
      subst hF
      refine covers_filt _ _ ?_ (F_not_bad hw)
      have hc1 := covers_trunc k S1 c1 (h1 w' c1 hp' e1)
      obtain ⟨s, hs, hsp⟩ := leaves_covers _ c1 hc1
      exact (covers_pfx [true] U c2).trans (h2 s hs c1 c2 hsp e2)
    | stop => rw [e2] at hF; simp at hF
    | fuel => exact absurd e2 (F_ne_fuel c1)
  | stop => rw [e1] at hF; simp at hF
  | fuel => exact absurd e1 (F_ne_fuel w')

theorem fc_zeroG {p : List Bool} {S : PT} (h : FC false p S) :
    FC false (false :: p) (pfx [true] S) := by
  intro w c hp hw
  obtain ⟨w', rfl, hp'⟩ := prefix_cons hp
  have hG' : G (false :: w') = .word c := hw
  rw [G_zero] at hG'
  cases hG : G w' with
  | word g =>
    rw [hG] at hG'
    simp only [Res.map_word, Res.word.injEq] at hG'
    subst hG'
    exact (covers_pfx [true] S g).trans (h w' g hp' hG)
  | stop => rw [hG] at hG'; simp at hG'
  | fuel => exact absurd hG (G_ne_fuel w')

theorem fc_oneoneG (p : List Bool) :
    FC false (true :: true :: p) (pfx (false :: false :: false :: p) .all) := by
  intro w c hp hw
  obtain ⟨w1, rfl, hp1⟩ := prefix_cons hp
  obtain ⟨w', rfl, hp'⟩ := prefix_cons hp1
  have hG' : G (true :: true :: w') = .word c := hw
  rw [G_oneone, Res.word.injEq] at hG'
  subst hG'
  exact covers_of_prefix (List.cons_prefix_cons.2 ⟨rfl, List.cons_prefix_cons.2 ⟨rfl,
    List.cons_prefix_cons.2 ⟨rfl, hp'⟩⟩⟩)

theorem fc_nestG {y : List Bool} {S1 : PT} (k : Nat) (h1 : FC true y S1) :
    FC false (true :: false :: false :: y) (pfx [false, false] (trunc k S1)) := by
  intro w c hp hw
  obtain ⟨w1, rfl, hp1⟩ := prefix_cons hp
  obtain ⟨w2, rfl, hp2⟩ := prefix_cons hp1
  obtain ⟨w', rfl, hp'⟩ := prefix_cons hp2
  have hG' : G (true :: false :: false :: w') = .word c := hw
  rw [G_onezerozero] at hG'
  cases e1 : F w' with
  | word c1 =>
    rw [e1] at hG'
    simp only [Res.map_word, Res.word.injEq] at hG'
    subst hG'
    exact (covers_pfx [false, false] _ c1).trans (covers_trunc k S1 c1 (h1 w' c1 hp' e1))
  | stop => rw [e1] at hG'; simp at hG'
  | fuel => exact absurd e1 (F_ne_fuel w')

/-! ## The images of `F` and `G`

Tape order: `G(w)` ends in `000`, `100`, `001` or `11`; `F(w)` in `0000`, `00100`, `1100` or
`1`; on a word ending in `1`, `F` ends in `000001`, `100001`, `1001` or `11`; and so on. Below
nearest cell first. -/

def BF0 : PT := ofList [[false, false, false, false], [false, false, true, false, false],
  [false, false, true, true], [true]]
def BF1 : PT := ofList [[true, false, false, false, false, false],
  [true, false, false, false, false, true], [true, false, false, true], [true, true]]
def BF2 : PT := ofList [[true, false, false, true, false, false], [true, false, false, true, true],
  [true, true]]
def BG0 : PT := ofList [[false, false, false], [false, false, true], [true, false, false],
  [true, true]]
def BG1 : PT := ofList [[false, false, false], [false, false, true]]
def BG2 : PT := ofList [[false, false, false, false], [false, false, true]]

theorem BF0_shape : ∀ c, BF0.covers c = true → (∃ c', c = true :: c') ∨ ∃ c', c = false :: false :: c'
  | true :: c, _ => Or.inl ⟨c, rfl⟩
  | false :: false :: c, _ => Or.inr ⟨c, rfl⟩
  | [], h => by simp [BF0, ofList, pfx, nd, PT.union, PT.covers] at h
  | [false], h => by simp [BF0, ofList, pfx, nd, PT.union, PT.covers] at h
  | false :: true :: _, h => by simp [BF0, ofList, pfx, nd, PT.union, PT.covers] at h

/-- The six images, for words shorter than `L`. -/
def BaseN (L : Nat) : Prop :=
  ∀ w c, w.length < L →
    (F w = .word c → BF0.covers c = true) ∧
    (true :: [] <+: w → F w = .word c → BF1.covers c = true) ∧
    (true :: false :: [] <+: w → F w = .word c → BF2.covers c = true) ∧
    (G w = .word c → BG0.covers c = true) ∧
    (true :: [] <+: w → G w = .word c → BG1.covers c = true) ∧
    (true :: false :: [] <+: w → G w = .word c → BG2.covers c = true)

theorem sub_pfx_BG0_BG0 : subsumed (pfx [true] BG0) BG0 = true := by decide
theorem sub_pfx_BF0_BG0 : subsumed (pfx [false, false] BF0) BG0 = true := by decide
theorem sub_pfx_BG0_BF0 : subsumed (pfx [false, false] BG0) BF0 = true := by decide
theorem sub_pfx_BF0_BG1 : subsumed (pfx [false, false] BF0) BG1 = true := by decide
theorem sub_pfx_BF0_BG2 : subsumed (pfx [false, false] BF0) BG2 = true := by decide
theorem sub_pfx_BG0_BF1 : subsumed (pfx [true, false, false] BG0) BF1 = true := by decide
theorem sub_pfx_BF1_BF1 : subsumed (pfx [true] BF1) BF1 = true := by decide
theorem sub_pfx_BG0_BF1' : subsumed (pfx [true, false, false, true] BG0) BF1 = true := by decide
theorem sub_pfx_BF1_BF2 : subsumed (pfx [true] BF1) BF2 = true := by decide
theorem sub_pfx_BG0_BF2 : subsumed (pfx [true, false, false, true] BG0) BF2 = true := by decide

theorem covers_BG0_000 (w : List Bool) : BG0.covers (false :: false :: false :: w) = true := rfl
theorem covers_BG1_000 (w : List Bool) : BG1.covers (false :: false :: false :: w) = true := rfl
theorem covers_BF0_1 (w : List Bool) : BF0.covers (true :: w) = true := rfl

theorem pre_of_cover {S B : PT} {q c : List Bool} (hs : subsumed (pfx q S) B = true)
    (h : S.covers c = true) : B.covers (q ++ c) = true :=
  covers_of_subsumed _ _ _ hs ((covers_pfx q S c).trans h)

theorem base_step (L : Nat) (ih : BaseN L) : BaseN (L + 1) := by
  intro w c hL
  -- the value of `F (1 0 0 y)` for the two shapes of `F y`
  have nest : ∀ y, y.length + 3 < L + 1 → F (true :: false :: false :: y) = .word c →
      BF1.covers c = true ∧ BF2.covers c = true := by
    intro y hy h
    rw [F_onezerozero] at h
    cases e1 : F y with
    | word c1 =>
      rw [e1] at h
      simp only [Res.bind_word] at h
      cases e2 : F c1 with
      | word c2 =>
        rw [e2] at h
        simp only [Res.map_word, Res.word.injEq] at h
        subst h
        have l1 := F_len e1
        have hc1 := (ih y c1 (by omega)).1 e1
        rcases BF0_shape c1 hc1 with ⟨c1', rfl⟩ | ⟨c1', rfl⟩
        · have hc2 := (ih _ c2 (by simp only [List.length_cons] at l1 ⊢; omega)).2.1
            (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩) e2
          exact ⟨pre_of_cover (q := [true]) sub_pfx_BF1_BF1 hc2,
            pre_of_cover (q := [true]) sub_pfx_BF1_BF2 hc2⟩
        · rw [F_zero, G_zero] at e2
          cases e3 : G c1' with
          | word g =>
            rw [e3] at e2
            simp only [Res.map_word, Res.word.injEq] at e2
            subst e2
            have hg := (ih c1' g (by simp only [List.length_cons] at l1 ⊢; omega)).2.2.2.1 e3
            exact ⟨pre_of_cover (q := [true, false, false, true]) sub_pfx_BG0_BF1' hg,
              pre_of_cover (q := [true, false, false, true]) sub_pfx_BG0_BF2 hg⟩
          | stop => rw [e3] at e2; simp at e2
          | fuel => exact absurd e3 (G_ne_fuel c1')
      | stop => rw [e2] at h; simp at h
      | fuel => exact absurd e2 (F_ne_fuel c1)
    | stop => rw [e1] at h; simp at h
    | fuel => exact absurd e1 (F_ne_fuel y)
  -- `G (1 0 0 y) = 0 0 F(y)`
  have nestG : ∀ y, y.length + 3 < L + 1 → G (true :: false :: false :: y) = .word c →
      BG0.covers c = true ∧ BG1.covers c = true ∧ BG2.covers c = true := by
    intro y hy h
    rw [G_onezerozero] at h
    cases e1 : F y with
    | word c1 =>
      rw [e1] at h
      simp only [Res.map_word, Res.word.injEq] at h
      subst h
      have hc1 := (ih y c1 (by omega)).1 e1
      exact ⟨pre_of_cover (q := [false, false]) sub_pfx_BF0_BG0 hc1,
        pre_of_cover (q := [false, false]) sub_pfx_BF0_BG1 hc1,
        pre_of_cover (q := [false, false]) sub_pfx_BF0_BG2 hc1⟩
    | stop => rw [e1] at h; simp at h
    | fuel => exact absurd e1 (F_ne_fuel y)
  -- `G (1 1 w) = 0 0 0 w`
  have oneG : ∀ w', G (true :: true :: w') = .word c → BG0.covers c = true ∧ BG1.covers c = true := by
    intro w' h
    rw [G_oneone, Res.word.injEq] at h
    subst h
    exact ⟨covers_BG0_000 _, covers_BG1_000 _⟩
  -- `F (1 1 w) = 1 0 0 G(w)`
  have oneF : ∀ w', w'.length + 2 < L + 1 → F (true :: true :: w') = .word c →
      BF1.covers c = true := by
    intro w' hw h
    rw [F_oneone] at h
    cases e1 : G w' with
    | word g =>
      rw [e1] at h
      simp only [Res.map_word, Res.word.injEq] at h
      subst h
      exact pre_of_cover (q := [true, false, false]) sub_pfx_BG0_BF1 ((ih w' g (by omega)).2.2.2.1 e1)
    | stop => rw [e1] at h; simp at h
    | fuel => exact absurd e1 (G_ne_fuel w')
  match w with
  | [] => exact ⟨fun h => by simp [F_nil] at h, fun _ h => by simp [F_nil] at h,
      fun _ h => by simp [F_nil] at h, fun h => by simp [G_nil] at h,
      fun _ h => by simp [G_nil] at h, fun _ h => by simp [G_nil] at h⟩
  | [true] => exact ⟨fun h => by simp [F_one] at h, fun _ h => by simp [F_one] at h,
      fun _ h => by simp [F_one] at h, fun h => by simp [G_one] at h,
      fun _ h => by simp [G_one] at h, fun _ h => by simp [G_one] at h⟩
  | [true, false] => exact ⟨fun h => by simp [F_onezero] at h, fun _ h => by simp [F_onezero] at h,
      fun _ h => by simp [F_onezero] at h, fun h => by simp [G_onezero] at h,
      fun _ h => by simp [G_onezero] at h, fun _ h => by simp [G_onezero] at h⟩
  | true :: false :: true :: w' => exact ⟨fun h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h⟩
  | false :: w' =>
    have nF : ¬ (true :: [] <+: false :: w') := fun h => by
      simp [List.cons_prefix_cons] at h
    have nF2 : ¬ (true :: false :: [] <+: false :: w') := fun h => by
      simp [List.cons_prefix_cons] at h
    refine ⟨fun h => ?_, fun hp => absurd hp nF, fun hp => absurd hp nF2, fun h => ?_,
      fun hp => absurd hp nF, fun hp => absurd hp nF2⟩
    · rw [F_zero] at h
      cases e1 : G w' with
      | word g =>
        rw [e1] at h
        simp only [Res.map_word, Res.word.injEq] at h
        subst h
        exact pre_of_cover (q := [false, false]) sub_pfx_BG0_BF0
          ((ih w' g (by simp only [List.length_cons] at hL; omega)).2.2.2.1 e1)
      | stop => rw [e1] at h; simp at h
      | fuel => exact absurd e1 (G_ne_fuel w')
    · rw [G_zero] at h
      cases e1 : G w' with
      | word g =>
        rw [e1] at h
        simp only [Res.map_word, Res.word.injEq] at h
        subst h
        exact pre_of_cover (q := [true]) sub_pfx_BG0_BG0
          ((ih w' g (by simp only [List.length_cons] at hL; omega)).2.2.2.1 e1)
      | stop => rw [e1] at h; simp at h
      | fuel => exact absurd e1 (G_ne_fuel w')
  | true :: true :: w' =>
    have nF2 : ¬ (true :: false :: [] <+: true :: true :: w') := fun h => by
      simp [List.cons_prefix_cons] at h
    have hl : w'.length + 2 < L + 1 := by simp only [List.length_cons] at hL; omega
    refine ⟨fun h => ?_, fun _ h => oneF w' hl h, fun hp => absurd hp nF2,
      fun h => (oneG w' h).1, fun _ h => (oneG w' h).2, fun hp => absurd hp nF2⟩
    rw [F_oneone] at h
    cases e1 : G w' with
    | word g => rw [e1] at h; simp only [Res.map_word, Res.word.injEq] at h; subst h; rfl
    | stop => rw [e1] at h; simp at h
    | fuel => exact absurd e1 (G_ne_fuel w')
  | true :: false :: false :: y =>
    have hl : y.length + 3 < L + 1 := by simp only [List.length_cons] at hL; omega
    refine ⟨fun h => ?_, fun _ h => (nest y hl h).1, fun _ h => (nest y hl h).2,
      fun h => (nestG y hl h).1, fun _ h => (nestG y hl h).2.1, fun _ h => (nestG y hl h).2.2⟩
    rw [F_onezerozero] at h
    cases e1 : F y with
    | word c1 =>
      rw [e1] at h
      simp only [Res.bind_word] at h
      cases e2 : F c1 with
      | word c2 => rw [e2] at h; simp only [Res.map_word, Res.word.injEq] at h; subst h; rfl
      | stop => rw [e2] at h; simp at h
      | fuel => exact absurd e2 (F_ne_fuel c1)
    | stop => rw [e1] at h; simp at h
    | fuel => exact absurd e1 (F_ne_fuel y)

theorem base_all : ∀ L, BaseN L
  | 0 => fun _ _ h => absurd h (Nat.not_lt_zero _)
  | L + 1 => base_step L (base_all L)

theorem fc_BF0 : FC true [] BF0 := fun w c _ h => (base_all _ w c (Nat.lt_succ_self _)).1 h
theorem fc_BF1 : FC true [true] BF1 := fun w c hp h =>
  (base_all _ w c (Nat.lt_succ_self _)).2.1 hp h
theorem fc_BF2 : FC true [true, false] BF2 := fun w c hp h =>
  (base_all _ w c (Nat.lt_succ_self _)).2.2.1 hp h
theorem fc_BG0 : FC false [] BG0 := fun w c _ h => (base_all _ w c (Nat.lt_succ_self _)).2.2.2.1 h
theorem fc_BG1 : FC false [true] BG1 := fun w c hp h =>
  (base_all _ w c (Nat.lt_succ_self _)).2.2.2.2.1 hp h
theorem fc_BG2 : FC false [true, false] BG2 := fun w c hp h =>
  (base_all _ w c (Nat.lt_succ_self _)).2.2.2.2.2 hp h

/-! ## The abstraction -/

/-- The union of `f` over a list of patterns. -/
def unionMap (f : List Bool → PT) : List (List Bool) → PT
  | [] => .none
  | s :: ss => (f s).union (unionMap f ss)

theorem covers_unionMap (f : List Bool → PT) :
    ∀ (ss : List (List Bool)) (s : List Bool), s ∈ ss → ∀ c, (f s).covers c = true →
      (unionMap f ss).covers c = true
  | [], _, h, _, _ => by simp at h
  | s' :: ss, s, h, c, hc => by
    rw [unionMap, covers_union]
    rcases List.mem_cons.1 h with rfl | h
    · rw [hc]; rfl
    · rw [covers_unionMap f ss s h c hc]; simp

/-- The abstraction of `F` (`true`) and `G` (`false`) on a pattern, with fuel. -/
def ab : Nat → Bool → List Bool → PT
  | 0, _, _ => .all
  | n + 1, true, false :: p => filt (pfx [false, false] (ab n false p))
  | n + 1, true, true :: true :: p => filt (pfx [true, false, false] (ab n false p))
  | _ + 1, _, true :: false :: true :: _ => .none
  | n + 1, true, true :: false :: false :: p =>
    filt (pfx [true] (unionMap (ab n true) (leaves (trunc (p.length + 2) (ab n true p)))))
  | n + 1, false, false :: p => pfx [true] (ab n false p)
  | _ + 1, false, true :: true :: p => pfx (false :: false :: false :: p) .all
  | n + 1, false, true :: false :: false :: p => pfx [false, false] (trunc (p.length + 2) (ab n true p))
  | _ + 1, true, [] => BF0
  | _ + 1, true, [true] => BF1
  | _ + 1, true, [true, false] => BF2
  | _ + 1, false, [] => BG0
  | _ + 1, false, [true] => BG1
  | _ + 1, false, [true, false] => BG2

theorem ab_sound : ∀ (n : Nat) (b : Bool) (p : List Bool), FC b p (ab n b p)
  | 0, b, p => fc_all b p
  | n + 1, true, false :: p => fc_zeroF (ab_sound n false p)
  | n + 1, true, true :: true :: p => fc_oneoneF (ab_sound n false p)
  | n + 1, true, true :: false :: true :: p => fc_halt true p
  | n + 1, false, true :: false :: true :: p => fc_halt false p
  | n + 1, true, true :: false :: false :: p =>
    fc_nestF (p.length + 2) (ab_sound n true p) (fun s hs w c hp hw =>
      covers_unionMap (ab n true) _ s hs c (ab_sound n true s w c hp hw))
  | n + 1, false, false :: p => fc_zeroG (ab_sound n false p)
  | n + 1, false, true :: true :: p => fc_oneoneG p
  | n + 1, false, true :: false :: false :: p => fc_nestG (p.length + 2) (ab_sound n true p)
  | n + 1, true, [] => fc_BF0
  | n + 1, true, [true] => fc_BF1
  | n + 1, true, [true, false] => fc_BF2
  | n + 1, false, [] => fc_BG0
  | n + 1, false, [true] => fc_BG1
  | n + 1, false, [true, false] => fc_BG2

/-- The abstraction of `F` (`true`) or `G` (`false`) on a set. -/
def setA (b : Bool) (S : PT) : PT := unionMap (fun s => ab (s.length + 1) b s) (leaves S)

/-- The claim of an abstract result on a set: on every word covered by `S`, every value of the
    map is covered by `S'`. -/
def SC (b : Bool) (S S' : PT) : Prop :=
  ∀ w c, S.covers w = true → FG b w = .word c → S'.covers c = true

theorem setA_sound (b : Bool) (S : PT) : SC b S (setA b S) := by
  intro w c hw hc
  obtain ⟨s, hs, hsp⟩ := leaves_covers S w hw
  exact covers_unionMap _ _ s hs c (ab_sound _ b s w c hsp hc)

/-! ## Closure -/

/-- Every word covered stops. -/
def AllStop (K : PT) : Prop := ∀ w, K.covers w = true → Stops w

theorem allStop_union {K K' : PT} (h : AllStop K) (h' : AllStop K') : AllStop (K.union K') := by
  intro w hw
  rw [covers_union] at hw
  cases hk : K.covers w
  · rw [hk] at hw; exact h' w (by simpa using hw)
  · exact h w hk

theorem allStop_mono {K K' : PT} (h : AllStop K) (hs : subsumed K' K = true) : AllStop K' :=
  fun w hw => h w (covers_of_subsumed K' K w hs hw)

/-- Apply the abstraction of `F` to the patterns of `cur` not yet covered by `K`, cutting the
    results to `T` cells, at most `k` times, until none is left. -/
def closeT (T : Nat) : Nat → PT → PT → Bool
  | k, cur, K =>
    match cur.diff K with
    | .none => true
    | c' =>
      match k with
      | 0 => false
      | k + 1 => closeT T k (trunc T (setA true c')) K

theorem closeT_zero {T : Nat} {cur K : PT} (h : closeT T 0 cur K = true) : cur.diff K = .none := by
  unfold closeT at h
  revert h
  cases cur.diff K <;> intro h
  · rfl
  · exact absurd h Bool.false_ne_true
  · exact absurd h Bool.false_ne_true

theorem closeT_succ {T k : Nat} {cur K : PT} (h : closeT T (k + 1) cur K = true)
    (hne : cur.diff K ≠ .none) : closeT T k (trunc T (setA true (cur.diff K))) K = true := by
  unfold closeT at h
  revert h hne
  cases cur.diff K <;> intro hne h
  · exact absurd rfl hne
  · exact h
  · exact h

/-- If `closeT` succeeds, every word covered by the start stops, given that every word covered by
    `K` does. -/
theorem closeT_sound (T : Nat) (K : PT) (hK : AllStop K) :
    ∀ (k : Nat) (cur : PT), closeT T k cur K = true → AllStop cur
  | k, cur, h => by
    intro w hw
    cases hkw : K.covers w
    · have hd := covers_diff cur K w hw hkw
      have hne : cur.diff K ≠ .none := fun e => by rw [e] at hd; simp [PT.covers] at hd
      cases k with
      | zero => exact absurd (closeT_zero h) hne
      | succ k =>
        have h' := closeT_succ h hne
        apply stops_of_F
        cases hF : F w with
        | word c =>
          exact closeT_sound T K hK k _ h' c (covers_trunc T _ c (setA_sound true _ w c hd hF))
        | stop => trivial
        | fuel => exact absurd hF (F_ne_fuel w)
    · exact hK w hkw

theorem pfx_all_covers : ∀ (q w : List Bool), (pfx q .all).covers w = true → ∃ u, w = q ++ u
  | [], w, _ => ⟨w, rfl⟩
  | false :: q, w, hw => by
    have hw' : (nd (pfx q .all) .none).covers w = true := hw
    rw [covers_nd] at hw'
    match w, hw' with
    | false :: w, hw' => obtain ⟨u, rfl⟩ := pfx_all_covers q w hw'; exact ⟨u, rfl⟩
    | [], hw' => simp [PT.covers] at hw'
    | true :: w, hw' => simp [PT.covers] at hw'
  | true :: q, w, hw => by
    have hw' : (nd .none (pfx q .all)).covers w = true := hw
    rw [covers_nd] at hw'
    match w, hw' with
    | true :: w, hw' => obtain ⟨u, rfl⟩ := pfx_all_covers q w hw'; exact ⟨u, rfl⟩
    | [], hw' => simp [PT.covers] at hw'
    | false :: w, hw' => simp [PT.covers] at hw'

theorem allStop_cf0 : AllStop (pfx cf0 .all) := by
  intro w hw
  obtain ⟨u, rfl⟩ := pfx_all_covers cf0 w hw
  exact stops_of_pf (pf_core (by decide) u)

end Decidability.M4N2.Counters.NestedAT2
