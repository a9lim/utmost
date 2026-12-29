import Decidability.M4N2.Counters.NestedAT2Abs
import Decidability.M4N2.Counters.NestedAT2Big

/-!
# AT2: excursions of the 0-ending half, abstractly

The 0-ending half is proved by induction on `|U|` (`NestedAT2O2`): the orbit of `U 0^t` stops if,
following big steps (`stops_big`), it reaches a 1-ending word, a halt, or a 0-ending word
`U' 0^t'` with `|U'| < |U|`. Gemini's proof bounds the height of such an excursion by hand; here a
check in the kernel follows it on patterns of `U`.

An abstract state is a class `c`, a height `h` and a set `S` of patterns: it stands for every
`U 0^t` with `cls t = c`, `U` covered by `S`, and `|U| = |U_0| + h`, where `U_0` is where the
excursion started. `exc` follows a list of states layer by layer: the patterns of `X` come from
the suffix abstraction (`absX`), those of the class's word from them (`absT`), and a pattern of
that word with `a` zeros in front gives the next state `(cls a, h', ·)`, or ends the path if it is
1-ending or comes down below `|U_0|`. `exc_sound` turns a `true` into "every word of the states
stops", given that every shorter `U` does.
-/

namespace Decidability.M4N2.Counters.NestedAT2

/-! ## Patterns of `X` and of the class's word -/

/-- Patterns of `X` on the words that start with `p`; `none` if `p` is too short to tell. -/
def absX : List Bool → Option PT
  | true :: true :: pv => some (pfx (false :: pv) .all)
  | true :: false :: true :: _ => some .none
  | true :: false :: false :: py => some (ab (py.length + 1) true py)
  | _ => none

theorem absX_sound {p : List Bool} {S : PT} (h : absX p = some S) :
    ∀ u x, p <+: u → Xr u = .word x → S.covers x = true := by
  intro u x hp hx
  match p, h with
  | true :: true :: pv, h =>
    simp only [absX, Option.some.injEq] at h
    subst h
    obtain ⟨u1, rfl, hp1⟩ := prefix_cons hp
    obtain ⟨v, rfl, hpv⟩ := prefix_cons hp1
    simp only [Xr, Res.word.injEq] at hx
    subst hx
    exact covers_of_prefix (List.cons_prefix_cons.2 ⟨rfl, hpv⟩)
  | true :: false :: true :: _, h =>
    obtain ⟨u1, rfl, hp1⟩ := prefix_cons hp
    obtain ⟨u2, rfl, hp2⟩ := prefix_cons hp1
    obtain ⟨u3, rfl, _⟩ := prefix_cons hp2
    simp [Xr] at hx
  | true :: false :: false :: py, h =>
    simp only [absX, Option.some.injEq] at h
    subst h
    obtain ⟨u1, rfl, hp1⟩ := prefix_cons hp
    obtain ⟨u2, rfl, hp2⟩ := prefix_cons hp1
    obtain ⟨y, rfl, hpy⟩ := prefix_cons hp2
    exact ab_sound _ true py y x hpy hx

/-- Patterns of the class's word on the words that start with `p`. -/
def absT (c : Nat) (p : List Bool) : Option PT :=
  match absX p with
  | none => none
  | some S => some (pfx (zs (kK c)) (if kF c then setA true S else S))

theorem absT_sound {c : Nat} {p : List Bool} {Q : PT} (h : absT c p = some Q) :
    ∀ u y, p <+: u → (Xr u).bind (tgt c) = .word y → Q.covers y = true := by
  intro u y hp hy
  unfold absT at h
  cases hX : absX p with
  | none => rw [hX] at h; simp at h
  | some S =>
    rw [hX] at h
    simp only [Option.some.injEq] at h
    subst h
    cases hx : Xr u with
    | word x =>
      rw [hx, Res.bind_word] at hy
      have hS := absX_sound hX u x hp hx
      unfold tgt at hy
      cases hk : kF c with
      | false =>
        rw [hk] at hy
        simp only [Bool.false_eq_true, ↓reduceIte, Res.word.injEq] at hy
        subst hy
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [covers_pfx]; exact hS
      | true =>
        rw [hk] at hy
        simp only [↓reduceIte] at hy ⊢
        cases hF : F x with
        | word f =>
          rw [hF] at hy
          simp only [Res.map_word, Res.word.injEq] at hy
          subst hy
          rw [covers_pfx]
          exact setA_sound true S x f hS hF
        | stop => rw [hF] at hy; simp at hy
        | fuel => exact absurd hF (F_ne_fuel x)
    | stop => rw [hx] at hy; simp at hy
    | fuel => rw [hx] at hy; simp [Res.bind] at hy

/-! ## Zeros in front -/

/-- The number of zeros in front. -/
def nz : List Bool → Nat
  | false :: q => nz q + 1
  | _ => 0

/-- The word without its zeros in front. -/
def dropZ : List Bool → List Bool
  | false :: q => dropZ q
  | q => q

theorem zs_nz : ∀ q : List Bool, zs (nz q) ++ dropZ q = q
  | [] => rfl
  | true :: _ => rfl
  | false :: q => by
    show false :: (zs (nz q) ++ dropZ q) = false :: q
    rw [zs_nz q]

theorem valid_dropZ : ∀ q : List Bool, Valid (dropZ q)
  | [] => trivial
  | true :: _ => rfl
  | false :: q => valid_dropZ q

theorem dropZ_len_le : ∀ q : List Bool, (dropZ q).length ≤ q.length
  | [] => Nat.le_refl _
  | true :: _ => Nat.le_refl _
  | false :: q => by
    show (dropZ q).length ≤ q.length + 1
    have := dropZ_len_le q; omega

theorem dropZ_zs : ∀ (a : Nat) (r : List Bool), (dropZ (zs a ++ r)).length + a ≤ (zs a ++ r).length
  | 0, r => by simpa using dropZ_len_le r
  | a + 1, r => by
    show (dropZ (zs a ++ r)).length + (a + 1) ≤ (zs a ++ r).length + 1
    have := dropZ_zs a r; omega

theorem nz_true (r : List Bool) : nz (true :: r) = 0 := rfl

theorem nz_zs_true : ∀ (a : Nat) (r x : List Bool), nz (zs a ++ true :: r ++ x) = a
  | 0, _, _ => rfl
  | a + 1, r, x => by
    show nz (zs a ++ true :: r ++ x) + 1 = a + 1
    rw [nz_zs_true a r x]

/-! ## Excursions -/

/-- An abstract state: class, height, patterns. -/
abbrev St := Nat × Nat × PT

/-- The next states from one pattern of the class's word (`q`), at class `c` and height `h`;
    `none` if the pattern cannot be placed. -/
def leafStep (c h : Nat) (q : List Bool) : Option (List St) :=
  match dropZ q with
  | [] => if h + kK c + (if kF c then 2 else 0) < q.length + 1 then some [] else none
  | r =>
    if nz q = 0 then some []
    else if h + kK c + (if kF c then 2 else 0) < nz q + 1 then some []
    else some [(cls (nz q), h + kK c + (if kF c then 2 else 0) - nz q - 1, pfx r .all)]

def qStep (c h : Nat) : List (List Bool) → Option (List St)
  | [] => some []
  | q :: qs =>
    match leafStep c h q, qStep c h qs with
    | some e, some es => some (e ++ es)
    | _, _ => none

def pStep (c h : Nat) : List (List Bool) → Option (List St)
  | [] => some []
  | p :: ps =>
    match absT c p with
    | none => none
    | some Q =>
      match qStep c h (leaves Q), pStep c h ps with
      | some e, some es => some (e ++ es)
      | _, _ => none

def layStep : List St → Option (List St)
  | [] => some []
  | (c, h, S) :: L =>
    match pStep c h (leaves S), layStep L with
    | some e, some es => some (e ++ es)
    | _, _ => none

/-- Put a state into a layer, joining it to the state of the same class and height. -/
def ins (c h : Nat) (S : PT) : List St → List St
  | [] => [(c, h, S)]
  | (c', h', S') :: L =>
    if c = c' ∧ h = h' then (c, h, S.union S') :: L else (c', h', S') :: ins c h S L

def norm : List St → List St
  | [] => []
  | (c, h, S) :: L => ins c h S (norm L)

/-- Follow the states, at most `k` layers, until none is left. -/
def exc : Nat → List St → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k + 1, L =>
    match layStep L with
    | none => false
    | some L' => exc k (norm L')

/-! ## Soundness -/

/-- Every word whose `U` is shorter than `n0` stops. -/
def Below (n0 : Nat) : Prop := ∀ (u : List Bool) (t : Nat), u.length < n0 → Valid u → Stops (zs (t + 1) ++ u)

/-- Every word of the states stops, for an excursion that started at length `n0`. -/
def LOK (n0 : Nat) (L : List St) : Prop :=
  ∀ c h S, (c, h, S) ∈ L → ∀ (u : List Bool) (t : Nat), cls (t + 1) = c → S.covers u = true →
    u.length = n0 + h → Valid u → Stops (zs (t + 1) ++ u)

theorem stops_nil_zs (t : Nat) : Stops (zs (t + 1)) := by
  have := stops_big t [] trivial (by simp [Xr, StopsR])
  simpa using this

/-- The 1-ending half (`stops_one`, proved in `NestedAT2O1`), as a hypothesis here. -/
abbrev One : Prop := ∀ x, Stops (true :: x)

theorem stops_one' (one : One) {y : List Bool} (hy : Valid y) : Stops y := by
  match y, hy with
  | [], _ => exact stops_of_F_stop F_nil
  | true :: x, _ => exact one x

/-- A word stops if it is 1-ending, or its `U` is shorter than `n0`. -/
theorem stops_word (one : One) {n0 : Nat} (ih : Below n0) (y : List Bool)
    (h : nz y = 0 ∨ (dropZ y).length < n0) : Stops y := by
  have e := zs_nz y
  cases hn : nz y with
  | zero =>
    rw [hn] at e
    rw [← e]
    exact stops_one' one (valid_dropZ y)
  | succ a =>
    rw [hn] at e h
    rw [← e]
    exact ih _ a (by simpa using h) (valid_dropZ y)

theorem mem_qStep {c hh : Nat} : ∀ {qs : List (List Bool)} {es : List St}, qStep c hh qs = some es →
    ∀ q ∈ qs, ∃ e, leafStep c hh q = some e ∧ ∀ x ∈ e, x ∈ es
  | [], _, _, q, hq => by simp at hq
  | q' :: qs, es, h, q, hq => by
    unfold qStep at h
    cases h1 : leafStep c hh q' with
    | none => rw [h1] at h; simp at h
    | some e =>
      cases h2 : qStep c hh qs with
      | none => rw [h1, h2] at h; simp at h
      | some es' =>
        rw [h1, h2] at h
        simp only [Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨e, h1, fun x hx => List.mem_append_left _ hx⟩
        · obtain ⟨e', h3, h4⟩ := mem_qStep h2 q hq
          exact ⟨e', h3, fun x hx => List.mem_append_right _ (h4 x hx)⟩

theorem mem_pStep {c hh : Nat} : ∀ {ps : List (List Bool)} {es : List St}, pStep c hh ps = some es →
    ∀ p ∈ ps, ∃ Q e, absT c p = some Q ∧ qStep c hh (leaves Q) = some e ∧ ∀ x ∈ e, x ∈ es
  | [], _, _, p, hp => by simp at hp
  | p' :: ps, es, h, p, hp => by
    unfold pStep at h
    cases h0 : absT c p' with
    | none => rw [h0] at h; simp at h
    | some Q =>
      rw [h0] at h
      simp only at h
      cases h1 : qStep c hh (leaves Q) with
      | none => rw [h1] at h; simp at h
      | some e =>
        cases h2 : pStep c hh ps with
        | none => rw [h1, h2] at h; simp at h
        | some es' =>
          rw [h1, h2] at h
          simp only [Option.some.injEq] at h
          subst h
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨Q, e, h0, h1, fun x hx => List.mem_append_left _ hx⟩
          · obtain ⟨Q', e', h3, h4, h5⟩ := mem_pStep h2 p hp
            exact ⟨Q', e', h3, h4, fun x hx => List.mem_append_right _ (h5 x hx)⟩

theorem mem_layStep : ∀ {L : List St} {es : List St}, layStep L = some es →
    ∀ c h S, (c, h, S) ∈ L → ∃ e, pStep c h (leaves S) = some e ∧ ∀ x ∈ e, x ∈ es
  | [], _, _, c, h, S, hm => by simp at hm
  | (c', h', S') :: L, es, hl, c, h, S, hm => by
    unfold layStep at hl
    cases h1 : pStep c' h' (leaves S') with
    | none => rw [h1] at hl; simp at hl
    | some e =>
      cases h2 : layStep L with
      | none => rw [h1, h2] at hl; simp at hl
      | some es' =>
        rw [h1, h2] at hl
        simp only [Option.some.injEq] at hl
        subst hl
        rcases List.mem_cons.1 hm with he | hm
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact ⟨e, h1, fun x hx => List.mem_append_left _ hx⟩
        · obtain ⟨e', h3, h4⟩ := mem_layStep h2 c h S hm
          exact ⟨e', h3, fun x hx => List.mem_append_right _ (h4 x hx)⟩

/-- Every word of a state of `L` is a word of a state of `L'` with the same class and height. -/
def Cov (L L' : List St) : Prop :=
  ∀ c h S, (c, h, S) ∈ L → ∀ u, S.covers u = true → ∃ S', (c, h, S') ∈ L' ∧ S'.covers u = true

theorem cov_ins (c h : Nat) (S : PT) : ∀ L : List St, Cov ((c, h, S) :: L) (ins c h S L)
  | [] => fun c' h' S' hm u hu => ⟨S', hm, hu⟩
  | (c1, h1, S1) :: L => by
    intro c' h' S' hm u hu
    unfold ins
    by_cases hk : c = c1 ∧ h = h1
    · rw [if_pos hk]
      obtain ⟨e1, e2⟩ := hk
      subst e1 e2
      rcases List.mem_cons.1 hm with he | hm
      · simp only [Prod.mk.injEq] at he
        obtain ⟨e1, e2, e3⟩ := he
        subst e1 e2 e3
        exact ⟨_, List.mem_cons_self, by rw [covers_union, hu]; rfl⟩
      rcases List.mem_cons.1 hm with he | hm
      · simp only [Prod.mk.injEq] at he
        obtain ⟨e1, e2, e3⟩ := he
        subst e1 e2 e3
        exact ⟨_, List.mem_cons_self, by rw [covers_union, hu]; simp⟩
      · exact ⟨S', List.mem_cons_of_mem _ hm, hu⟩
    · rw [if_neg hk]
      rcases List.mem_cons.1 hm with he | hm
      · obtain ⟨S'', h1, h2⟩ := cov_ins c h S L c' h' S' (by rw [he]; exact List.mem_cons_self) u hu
        exact ⟨S'', List.mem_cons_of_mem _ h1, h2⟩
      rcases List.mem_cons.1 hm with he | hm
      · exact ⟨S', by rw [he]; exact List.mem_cons_self, hu⟩
      · obtain ⟨S'', h1, h2⟩ := cov_ins c h S L c' h' S' (List.mem_cons_of_mem _ hm) u hu
        exact ⟨S'', List.mem_cons_of_mem _ h1, h2⟩

theorem cov_norm : ∀ L : List St, Cov L (norm L)
  | [] => fun _ _ _ hm => by simp at hm
  | (c, h, S) :: L => by
    intro c' h' S' hm u hu
    rcases List.mem_cons.1 hm with he | hm
    · exact cov_ins c h S (norm L) c' h' S' (by rw [he]; exact List.mem_cons_self) u hu
    · obtain ⟨S'', h1, h2⟩ := cov_norm L c' h' S' hm u hu
      exact cov_ins c h S (norm L) c' h' S'' (List.mem_cons_of_mem _ h1) u h2

theorem lok_of_cov {n0 : Nat} {L L' : List St} (hc : Cov L L') (h : LOK n0 L') : LOK n0 L := by
  intro c hh S hm u t hcl hu hl hv
  obtain ⟨S', h1, h2⟩ := hc c hh S hm u hu
  exact h c hh S' h1 u t hcl h2 hl hv

theorem bind_tgt_ne_fuel (u : List Bool) (c : Nat) : (Xr u).bind (tgt c) ≠ .fuel := by
  cases hx : Xr u with
  | word x =>
    simp only [Res.bind_word, tgt]
    cases kF c
    · simp
    · simp only [↓reduceIte]
      cases hF : F x with
      | fuel => exact absurd hF (F_ne_fuel x)
      | word _ => simp [Res.map]
      | stop => simp [Res.map]
  | stop => simp [Res.bind]
  | fuel =>
    match u, hx with
    | true :: false :: false :: y, hx => exact absurd hx (F_ne_fuel y)
    | [], hx | [true], hx | [true, false], hx | true :: false :: true :: _, hx
    | true :: true :: _, hx | false :: _, hx => simp [Xr] at hx

/-- One pattern of the class's word, placed. -/
theorem leaf_sound (one : One) {n0 : Nat} (ih : Below n0) {L' : List St} (hL' : LOK n0 L')
    {c h : Nat} {q : List Bool} {e : List St} (hq : leafStep c h q = some e)
    (he : ∀ x ∈ e, x ∈ L') {y : List Bool} (hy : q <+: y)
    (hlen : y.length + 1 = n0 + (h + kK c + (if kF c then 2 else 0))) : Stops y := by
  obtain ⟨r', rfl⟩ := hy
  have eq := zs_nz q
  have hv := valid_dropZ q
  unfold leafStep at hq
  generalize hpos : h + kK c + (if kF c then 2 else 0) = pos at hq hlen
  generalize ha : nz q = a at hq eq
  generalize hr : dropZ q = r at hq eq hv
  subst eq
  have hza : (zs a).length = a := List.length_replicate
  cases r with
  | nil =>
    simp only at hq
    split at hq
    · rename_i hp
      apply stops_word one ih
      right
      rw [List.append_nil]
      have := dropZ_zs a r'
      simp only [List.append_nil, List.length_append] at hlen hp this
      omega
    · simp at hq
  | cons b r =>
    have hb : b = true := hv
    subst hb
    simp only at hq
    split at hq
    · rename_i h0
      apply stops_word one ih
      left
      rw [h0, List.append_assoc]
      rfl
    · rename_i h0
      split at hq
      · rename_i hp
        apply stops_word one ih
        right
        have := dropZ_zs a (true :: (r ++ r'))
        rw [List.append_assoc, List.cons_append]
        simp only [List.length_append, List.length_cons] at hlen this
        omega
      · rename_i hp
        simp only [Option.some.injEq] at hq
        subst hq
        have hm := he _ List.mem_cons_self
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [List.append_assoc, List.cons_append]
        refine hL' _ _ _ hm (true :: (r ++ r')) a' rfl ?_ ?_ rfl
        · rw [← List.cons_append]; exact covers_pfx_all (true :: r) r'
        · simp only [List.length_append, List.length_cons] at hlen ⊢
          omega

theorem exc_sound (one : One) {n0 : Nat} (ih : Below n0) : ∀ (k : Nat) (L : List St), exc k L = true → LOK n0 L
  | _, [], _ => fun _ _ _ hm => by simp at hm
  | 0, _ :: _, h => by simp [exc] at h
  | k + 1, st :: L, h => by
    unfold exc at h
    cases hs : layStep (st :: L) with
    | none => rw [hs] at h; simp at h
    | some L' =>
      rw [hs] at h
      simp only at h
      have hL' : LOK n0 L' := lok_of_cov (cov_norm L') (exc_sound one ih k _ h)
      intro c hh S hm u t hcl hu hl hv
      apply stops_big t u hv
      rw [hcl]
      cases hb : (Xr u).bind (tgt c) with
      | stop => trivial
      | fuel => exact absurd hb (bind_tgt_ne_fuel u c)
      | word y =>
        show Stops y
        obtain ⟨e1, he1, he1'⟩ := mem_layStep hs c hh S hm
        obtain ⟨p, hp, hpu⟩ := leaves_covers S u hu
        obtain ⟨Q, e2, hQ, he2, he2'⟩ := mem_pStep he1 p hp
        obtain ⟨q, hq, hqy⟩ := leaves_covers Q y (absT_sound hQ u y hpu hb)
        obtain ⟨e3, he3, he3'⟩ := mem_qStep he2 q hq
        refine leaf_sound one ih hL' he3 (fun x hx => he1' x (he2' x (he3' x hx))) hqy ?_
        -- lengths
        cases hx : Xr u with
        | word x =>
          rw [hx, Res.bind_word] at hb
          have l1 := Xr_len hx
          have l2 := tgt_len hb
          show y.length + 1 = n0 + (hh + kK c + (if kF c then 2 else 0))
          omega
        | stop => rw [hx] at hb; simp at hb
        | fuel => rw [hx] at hb; simp [Res.bind] at hb

/-! ## Splitting the patterns of `U` -/

theorem covers_ext : ∀ (S : PT) (p r : List Bool), S.covers p = true → S.covers (p ++ r) = true
  | .none, _, _, h => by simp [PT.covers] at h
  | .all, _, _, _ => rfl
  | .node _ _, [], _, h => by simp [PT.covers] at h
  | .node z _, false :: p, r, h => covers_ext z p r h
  | .node _ o, true :: p, r, h => covers_ext o p r h

/-- Every word that starts with `p` is covered by `S` or is one of `I`, splitting `p` at its far
    end at most `k` times. -/
def cov (S : PT) (I : List (List Bool)) : Nat → List Bool → Bool
  | 0, p => S.covers p
  | k + 1, p => S.covers p || (I.contains p && cov S I k (p ++ [false]) && cov S I k (p ++ [true]))

theorem cov_sound (S : PT) (I : List (List Bool)) : ∀ (k : Nat) (p : List Bool), cov S I k p = true →
    ∀ u, p <+: u → S.covers u = true ∨ u ∈ I
  | 0, p, h, u, ⟨r, hr⟩ => Or.inl (hr ▸ covers_ext S p r h)
  | k + 1, p, h, u, ⟨r, hr⟩ => by
    simp only [cov, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨hI, h0⟩, h1⟩
    · exact Or.inl (hr ▸ covers_ext S p r h)
    · match r, hr with
      | [], hr =>
        right; rw [← hr, List.append_nil]; exact List.elem_iff.1 hI
      | false :: r, hr =>
        exact cov_sound S I k _ h0 u ⟨r, by rw [← hr, List.append_assoc]; rfl⟩
      | true :: r, hr =>
        exact cov_sound S I k _ h1 u ⟨r, by rw [← hr, List.append_assoc]; rfl⟩

/-- The word of a class stops at once. -/
def isStop : Res → Bool
  | .stop => true
  | _ => false

theorem isStop_eq {r : Res} (h : isStop r = true) : r = .stop := by
  cases r <;> simp_all [isStop]

end Decidability.M4N2.Counters.NestedAT2
