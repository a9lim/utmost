import Utmost.Typed

/-!
# Check 2 with growth, potential and strata

`decidability/targets/4x2-trail.md`, sections 4 and 5; the prototype is
`decidability/docket4x2/trailgrow.py`. A second form of the second check of
`Utmost/Typed.lean`, for the same tables and the same first check, with three
more columns and two numbers.

Typed's `cond` lets a visit without a nest come only before every visit that
is not level, since its argument for such a visit is induction on the length
of the word, and a visit that is not level may lengthen it. Here each visit
has a bound on how many cells it adds (`grow`, up to a cap `C`; above it, no
bound), a potential (`rank`) and a `stratum`. A visit without a nest made in
a run may be in a lower stratum, after any growth: the visits of a lower
stratum end on words of every length, by induction on the stratum first.
Inside a stratum the measure of a visit to a word of at most `L` cells is
`c * L` plus its potential, `c` the scale. The run of a visit to `ℓ + 1`
cells makes its visits to the rest, of `ℓ` cells, grown by what the visits
before added, `S`; such a visit, of potential `p`, is lower in the measure
when `c * S + p < c + R`, `R` the potential of the visit whose run makes it.
With `c` above every potential that is `S = 0` with any potential, or
`S = 1` with a smaller one: induction on the length, then on a rank. A
smaller `c` also admits `S ≥ 2` where every cycle of visits inside the
stratum shortens the word; `trailgrow.py` solves for the potential. Strata
are what let a group of visits that recurse down the word call, on the way
back, visits that end by themselves, whatever the growth before.

## The check, `Grows` (boolean `growB`)

`anchor` and `depth` are Typed's. `cond`: in a run the table says ends, a
visit without a nest is in a lower stratum, or in the same one after a
growth `S ≤ C` that lowers the measure (`condOK`). `grow`: the runs of a
visit with growth `g ≤ C` that comes back make visits with growth at most
`C`, adding up to at most `g`, or for a blank word (a blank cell before a
rest of type `0`) to at most `g - 1`, unless they add nothing and leave a
blank on the cell.

`grow_len`: a visit with growth `g ≤ C` to a word of at most `ℓ` cells that
comes back leaves one of at most `ℓ + g`, by induction on the steps.
`ends_of_len`: a visit ends where the table says it does, by induction on
the stratum, then on the measure. `lemma2g`: with both checks a visit to a
typed word ends unless the table says `never`, as `Typed.lemma2`. `EndsAll`
is that conclusion, which is all `Utmost/Trail.lean` needs of a check 2.

Nothing in `Typed.lean` changes; `ends_of_nest` and the case of the empty
word are restated here for `Grows`.
-/

namespace Utmost

namespace Grow

open Margin Typed

variable {m n : Nat} [NeZero n]

/-! ## The walks of the check -/

/-- Follow the run on the first cell for up to `k` instructions, `S` the
    number of cells the visits so far have added to the rest (by the `grow`
    column `gr`), and ask `ok S t r` of every visit to the rest. `false` also
    if the run does not end within `k` instructions, lacks an entry, or makes
    a visit whose answer is `never`. -/
def cwalk (M : TM m n) (tb : Table m n) (gr : Nat → Fin m → Nat) (ok : Nat → Nat → Fin m → Bool) :
    Nat → Nat → Fin n → Fin m → Nat → Bool
  | 0, _, _, _, _ => false
  | k + 1, S, c, s, t =>
    match M.trans s c with
    | .halt => true
    | .step w d r =>
      match d with
      | .L => true
      | .R =>
        tb.entAt t r && ok S t r &&
          match tb.ansAt t r with
          | .halts => true
          | .never => false
          | .returns s2 t2 => cwalk M tb gr ok k (S + gr t r) w s2 t2

omit [NeZero n] in
theorem cwalk_R {M : TM m n} {tb : Table m n} {gr : Nat → Fin m → Nat}
    {ok : Nat → Nat → Fin m → Bool} {k S : Nat} {c w : Fin n} {s r : Fin m} {t : Nat}
    (h : M.trans s c = .step w .R r) :
    cwalk M tb gr ok (k + 1) S c s t =
      (tb.entAt t r && ok S t r &&
        match tb.ansAt t r with
        | .halts => true
        | .never => false
        | .returns s2 t2 => cwalk M tb gr ok k (S + gr t r) w s2 t2) := by
  simp only [cwalk, h]

/-- How a run that comes back, having added `S` cells to the rest and
    written `w` on the cell, stays within a growth of `G`: `S ≤ G`, and if
    the word was blank (`z`), `S + 1 ≤ G` unless `S = 0` and `w` is blank. -/
def endOK (G : Nat) (z : Bool) (S : Nat) (w : Fin n) : Bool :=
  match z with
  | true => (decide (S = 0) && decide (w = blank n)) || decide (S + 1 ≤ G)
  | false => decide (S ≤ G)

/-- Follow the run on the first cell for up to `k` instructions: every visit
    to the rest has a growth bound (at most the cap `C`), and where the run
    comes back, `endOK G z` holds of it. -/
def gwalk (M : TM m n) (tb : Table m n) (gr : Nat → Fin m → Nat) (C G : Nat) (z : Bool) :
    Nat → Nat → Fin n → Fin m → Nat → Bool
  | 0, _, _, _, _ => false
  | k + 1, S, c, s, t =>
    match M.trans s c with
    | .halt => true
    | .step w d r =>
      match d with
      | .L => endOK G z S w
      | .R =>
        tb.entAt t r && decide (gr t r ≤ C) &&
          match tb.ansAt t r with
          | .halts => true
          | .never => true
          | .returns s2 t2 => gwalk M tb gr C G z k (S + gr t r) w s2 t2

theorem gwalk_L {M : TM m n} {tb : Table m n} {gr : Nat → Fin m → Nat} {C G : Nat} {z : Bool}
    {k S : Nat} {c w : Fin n} {s r : Fin m} {t : Nat} (h : M.trans s c = .step w .L r) :
    gwalk M tb gr C G z (k + 1) S c s t = endOK G z S w := by
  simp only [gwalk, h]

theorem gwalk_R {M : TM m n} {tb : Table m n} {gr : Nat → Fin m → Nat} {C G : Nat} {z : Bool}
    {k S : Nat} {c w : Fin n} {s r : Fin m} {t : Nat} (h : M.trans s c = .step w .R r) :
    gwalk M tb gr C G z (k + 1) S c s t =
      (tb.entAt t r && decide (gr t r ≤ C) &&
        match tb.ansAt t r with
        | .halts => true
        | .never => true
        | .returns s2 t2 => gwalk M tb gr C G z k (S + gr t r) w s2 t2) := by
  simp only [gwalk, h]

/-- The condition on the visits of a run of a visit of potential `R` in
    stratum `σ`, with the cap `C` and the scale `c`: a visit without a nest
    is in a lower stratum, or in the same one after a growth `S ≤ C` with
    `c * S` plus its potential below `c` plus `R`. The measure of a visit to
    a word of at most `ℓ` cells is `c * ℓ` plus its potential: the run of a
    visit to `ℓ + 1` cells makes visits to the rest, of `ℓ` cells, grown by
    `S`, so this is the measure falling. -/
def condOK (tb : Table m n) (rk st : Nat → Fin m → Nat) (C c R σ : Nat) (S : Nat) (t : Nat)
    (r : Fin m) : Bool :=
  (tb.nestAt t r).isSome || decide (st t r < σ) ||
    (decide (st t r = σ) && decide (S ≤ C) && decide (c * S + rk t r < c + R))

/-- Check 2 with growth, potential and stratum, under the cap `C` and the
    scale `c`. `anchor` and `depth` are those of `Typed.Grounded`. -/
structure Grows (M : TM m n) (tb : Table m n) (gr rk st : Nat → Fin m → Nat) (C c F K : Nat) :
    Prop where
  anchor : ∀ q, tb.entAt 0 q = true → tb.ansAt 0 q ≠ .never →
    (vrun M K q (start ([] : List (Fin n))) = .halt ∨
      ∃ r w, vrun M K q (start ([] : List (Fin n))) = .back r w)
  depth : ∀ (t0 : Nat) (x : Fin n) (t : Nat) (q : Fin m) (d : Nat), tb.stepAt t0 x = some t →
    tb.entAt t q = true → tb.ansAt t q ≠ .never → tb.nestAt t q = some d →
    walk M tb (fun _ t' r =>
      match tb.nestAt t' r with
      | some d' => decide (d' < d)
      | none => false) F false x q t0 = true
  cond : ∀ (t0 : Nat) (x : Fin n) (t : Nat) (q : Fin m), tb.stepAt t0 x = some t →
    tb.entAt t q = true → tb.ansAt t q ≠ .never →
    cwalk M tb gr (condOK tb rk st C c (rk t q) (st t q)) F 0 x q t0 = true
  grow : ∀ (t0 : Nat) (x : Fin n) (t : Nat) (q : Fin m), tb.stepAt t0 x = some t →
    tb.entAt t q = true → gr t q ≤ C → (∃ r t', tb.ansAt t q = .returns r t') →
    gwalk M tb gr C (gr t q) (decide (x = blank n) && decide (t0 = 0)) F 0 x q t0 = true

/-! ## Following a run with a count of cells added -/

theorem len_mono {w : List (Fin n)} {a b : Nat} (h : Len w a) (hab : a ≤ b) : Len w b :=
  fun i hi => h i (Nat.le_trans hab hi)

theorem endOK_le {G : Nat} {z : Bool} {S : Nat} {w : Fin n} (h : endOK G z S w = true) :
    S ≤ G := by
  cases z with
  | false => exact of_decide_eq_true h
  | true =>
    have h' : ((decide (S = 0) && decide (w = blank n)) || decide (S + 1 ≤ G)) = true := h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with ⟨h0, _⟩ | h1
    · rw [of_decide_eq_true h0]
      exact Nat.zero_le _
    · have := of_decide_eq_true h1
      omega

/-- `Typed.follow` with a count in place of a flag: if every visit to the
    rest that the run on the first cell makes ends, the run ends. `P S u` is
    what is known of the rest `u` after visits that added `S` cells. -/
theorem cfollow {M : TM m n} {tb : Table m n} (hL : ∀ N, L M tb N) (gr : Nat → Fin m → Nat)
    (ok : Nat → Nat → Fin m → Bool) (P : Nat → List (Fin n) → Prop)
    (hcall : ∀ S u t' r, P S u → typeOf tb u = some t' → tb.entAt t' r = true →
      ok S t' r = true → tb.ansAt t' r ≠ .never → Ends M r (start u))
    (hpres : ∀ S u t' r N s2 u', P S u → typeOf tb u = some t' → tb.entAt t' r = true →
      ok S t' r = true → vrun M N r (start u) = .back s2 u' → P (S + gr t' r) u') :
    ∀ (k S : Nat) (c : Fin n) (s : Fin m) (t0 : Nat) (v : List (Fin n)),
      cwalk M tb gr ok k S c s t0 = true → typeOf tb v = some t0 → P S v →
      Ends M s ⟨[], c, v⟩
  | 0, _, _, _, _, _, h, _, _ => nomatch h
  | k + 1, S, c, s, t0, v, hwalk, hv, hP => by
    cases hM : M.trans s c with
    | halt =>
      have hvs : vstep M s ⟨[], c, v⟩ = .halt := vstep_halt hM
      exact ⟨1, Or.inl (vrun_succ_halt hvs)⟩
    | step w d r =>
      cases d with
      | L =>
        have hvs : vstep M s ⟨[], c, v⟩ = .back r (w :: v) := vstep_L_nil hM rfl
        exact ⟨1, Or.inr ⟨r, w :: v, vrun_succ_back hvs⟩⟩
      | R =>
        have hvs : vstep M s ⟨[], c, v⟩ = .more r (under w (start v)) := vstep_R hM
        rw [cwalk_R hM, Bool.and_eq_true, Bool.and_eq_true] at hwalk
        obtain ⟨⟨hent, hok⟩, hrest⟩ := hwalk
        have hLN := fun N => hL N v t0 r hv hent
        cases ha : tb.ansAt t0 r with
        | never =>
          rw [ha] at hrest
          exact Bool.noConfusion hrest
        | halts =>
          obtain ⟨N1, hN1⟩ := hcall S v t0 r hP hv hent hok (by rw [ha]; exact fun h => nomatch h)
          rcases hN1 with hh | ⟨r2, v', hb⟩
          · have hu := vrun_under_halt w N1 r (start v) hh
            exact ⟨N1 + 1, Or.inl (by rw [vrun_succ_more hvs]; exact hu)⟩
          · obtain ⟨t', _, ha'⟩ := (hLN N1).2 r2 v' hb
            rw [ha] at ha'
            exact nomatch ha'
        | returns s2 t2 =>
          rw [ha] at hrest
          obtain ⟨N1, hN1⟩ := hcall S v t0 r hP hv hent hok (by rw [ha]; exact fun h => nomatch h)
          rcases hN1 with hh | ⟨r2, v', hb⟩
          · have := (hLN N1).1 hh
            rw [ha] at this
            exact nomatch this
          · obtain ⟨t', hv', ha'⟩ := (hLN N1).2 r2 v' hb
            rw [ha] at ha'
            injection ha' with e1 e2
            subst e1
            subst e2
            have hP' := hpres S v t0 r N1 s2 v' hP hv hent hok hb
            obtain ⟨N2, hN2⟩ := cfollow hL gr ok P hcall hpres k _ w s2 t2 v' hrest hv' hP'
            obtain ⟨j, _, hu⟩ := vrun_under_back w N1 r (start v) s2 v' hb
            have e1 : vrun M (((j + 1) + N2) + 1) s ⟨[], c, v⟩ =
                vrun M ((j + 1) + N2) r (under w (start v)) := vrun_succ_more hvs
            have e2 : vrun M (((j + 1) + N2) + 1) s ⟨[], c, v⟩ = vrun M N2 s2 ⟨[], w, v'⟩ := by
              rw [e1, vrun_add_more hu]
            refine ⟨((j + 1) + N2) + 1, ?_⟩
            rw [e2]
            exact hN2

/-! ## Growth -/

/-- Following a run on the first cell that comes back, when its visits have
    growth at most `1`: the rest grows by what they add. -/
theorem grow_track {M : TM m n} {tb : Table m n} (hL : ∀ N, L M tb N) (gr : Nat → Fin m → Nat)
    (C G : Nat) (z : Bool) (ℓ : Nat) :
    ∀ N, (∀ N', N' < N → ∀ (u : List (Fin n)) (t' : Nat) (r r2 : Fin m) (u' : List (Fin n))
        (ℓ' : Nat), typeOf tb u = some t' → tb.entAt t' r = true → gr t' r ≤ C →
        vrun M N' r (start u) = .back r2 u' → Len u ℓ' → Len u' (ℓ' + gr t' r)) →
      ∀ (k S : Nat) (c : Fin n) (s : Fin m) (t0 : Nat) (v : List (Fin n)) (r : Fin m)
        (w' : List (Fin n)), gwalk M tb gr C G z k S c s t0 = true → typeOf tb v = some t0 →
        Len v (ℓ + S) → vrun M N s ⟨[], c, v⟩ = .back r w' →
        ∃ cf vf S', w' = cf :: vf ∧ Len vf (ℓ + S') ∧ endOK G z S' cf = true := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro hgr k S c s t0 v r w' hk hv hlen hrun
    cases N with
    | zero => exact nomatch (show Out.more s ⟨[], c, v⟩ = Out.back r w' from hrun)
    | succ N1 =>
      cases k with
      | zero => exact Bool.noConfusion hk
      | succ k1 =>
        cases hM : M.trans s c with
        | halt =>
          have hvs : vstep M s ⟨[], c, v⟩ = .halt := vstep_halt hM
          rw [vrun_succ_halt hvs] at hrun
          exact nomatch hrun
        | step w d r0 =>
          cases d with
          | L =>
            have hvs : vstep M s ⟨[], c, v⟩ = .back r0 (w :: v) := vstep_L_nil hM rfl
            rw [vrun_succ_back hvs] at hrun
            injection hrun with _ e2
            rw [gwalk_L hM] at hk
            exact ⟨w, v, S, e2.symm, hlen, hk⟩
          | R =>
            have hvs : vstep M s ⟨[], c, v⟩ = .more r0 (under w (start v)) := vstep_R hM
            rw [vrun_succ_more hvs] at hrun
            rw [gwalk_R hM, Bool.and_eq_true, Bool.and_eq_true] at hk
            obtain ⟨⟨hent, hg1⟩, hrest⟩ := hk
            cases hsub : vrun M N1 r0 (start v) with
            | more q2 t2 =>
              rw [vrun_under_more w N1 r0 (start v) q2 t2 hsub] at hrun
              exact nomatch hrun
            | halt =>
              rw [vrun_under_halt w N1 r0 (start v) hsub] at hrun
              exact nomatch hrun
            | back r2 v' =>
              obtain ⟨j, hj, hu⟩ := vrun_under_back w N1 r0 (start v) r2 v' hsub
              have hadd : vrun M ((j + 1) + (N1 - (j + 1))) r0 (under w (start v)) =
                  vrun M (N1 - (j + 1)) r2 ⟨[], w, v'⟩ := vrun_add_more hu _
              have e : (j + 1) + (N1 - (j + 1)) = N1 := by omega
              rw [e] at hadd
              rw [hadd] at hrun
              obtain ⟨t2, hv2, ha⟩ := (hL N1 v t0 r0 hv hent).2 r2 v' hsub
              rw [ha] at hrest
              have hlen' := hgr N1 (Nat.lt_succ_self _) v t0 r0 r2 v' (ℓ + S) hv hent
                (of_decide_eq_true hg1) hsub hlen
              rw [Nat.add_assoc] at hlen'
              exact ih (N1 - (j + 1)) (by omega) (fun N' hN' => hgr N' (by omega))
                k1 _ w r2 t2 v' r w' hrest hv2 hlen' hrun

/-- A visit with growth `g ≤ C` that comes back adds at most `g` cells to the
    word: one of at most `ℓ` cells becomes one of at most `ℓ + g`. -/
theorem grow_len {M : TM m n} {tb : Table m n} {gr rk st : Nat → Fin m → Nat} {C c F K : Nat}
    (hC : Consistent M tb F) (hG : Grows M tb gr rk st C c F K) :
    ∀ (N : Nat) (w : List (Fin n)) (t : Nat) (q r : Fin m) (w' : List (Fin n)) (ℓ : Nat),
      typeOf tb w = some t → tb.entAt t q = true → gr t q ≤ C →
      vrun M N q (start w) = .back r w' → Len w ℓ → Len w' (ℓ + gr t q) := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro w t q r w' ℓ hw hent hg hrun hlen
    obtain ⟨x, v, t0, hv, hst, hsw, hget⟩ := decomp hC.zero hw
    have hans : ∃ r t', tb.ansAt t q = .returns r t' := by
      obtain ⟨t', _, ha⟩ := (lemma1 hC N w t q hw hent).2 r w' hrun
      exact ⟨r, t', ha⟩
    have hgw := hG.grow t0 x t q hst hent hg hans
    rw [hsw] at hrun
    have hlen' : Len (x :: v) ℓ := fun i hi => by
      rw [← hget i]
      exact hlen i hi
    have hih : ∀ N', N' < N → ∀ (u : List (Fin n)) (t' : Nat) (r r2 : Fin m)
        (u' : List (Fin n)) (ℓ' : Nat), typeOf tb u = some t' → tb.entAt t' r = true →
        gr t' r ≤ C → vrun M N' r (start u) = .back r2 u' → Len u ℓ' → Len u' (ℓ' + gr t' r) :=
      fun N' hN' u t' r r2 u' ℓ' => ih N' hN' u t' r r2 u' ℓ'
    cases ℓ with
    | zero =>
      have hx : x = blank n := hlen' 0 (Nat.le_refl 0)
      have hv0 : Len v 0 := fun i _ => hlen' (i + 1) (Nat.zero_le _)
      have ht0 : t0 = 0 := type_of_blank hC.zero v t0 hv0 hv
      have hz : (decide (x = blank n) && decide (t0 = 0)) = true := by
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true hx, decide_eq_true ht0⟩
      rw [hz] at hgw
      obtain ⟨cf, vf, S', e, hvf, hend⟩ := grow_track (lemma1 hC) gr C (gr t q) true 0 N hih
        F 0 x q t0 v r w' hgw hv hv0 hrun
      rw [e]
      have hend' : ((decide (S' = 0) && decide (cf = blank n)) || decide (S' + 1 ≤ gr t q)) =
          true := hend
      rw [Bool.or_eq_true, Bool.and_eq_true] at hend'
      rcases hend' with ⟨h0, h1⟩ | h2
      · rw [of_decide_eq_true h0] at hvf
        rw [of_decide_eq_true h1]
        exact len_mono (len_cons_zero hvf) (Nat.zero_le _)
      · have := of_decide_eq_true h2
        exact len_mono (len_cons_succ hvf) (by omega)
    | succ ℓ1 =>
      have hv1 : Len v (ℓ1 + 0) := fun i hi => hlen' (i + 1) (by omega)
      obtain ⟨cf, vf, S', e, hvf, hend⟩ := grow_track (lemma1 hC) gr C (gr t q) _ ℓ1 N hih
        F 0 x q t0 v r w' hgw hv hv1 hrun
      rw [e]
      have := endOK_le hend
      exact len_mono (len_cons_succ hvf) (by omega)

/-! ## Visits end -/

/-- `Typed.ends_of_nest` for `Grows`: a visit with a nest ends, where the
    table says it does. -/
theorem ends_of_nest {M : TM m n} {tb : Table m n} {gr rk st : Nat → Fin m → Nat} {C c F K : Nat}
    (hC : Consistent M tb F) (hG : Grows M tb gr rk st C c F K) :
    ∀ (d : Nat) (w : List (Fin n)) (t : Nat) (q : Fin m), typeOf tb w = some t →
      tb.entAt t q = true → tb.ansAt t q ≠ .never → tb.nestAt t q = some d →
      Ends M q (start w) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro w t q hw hent hans hnest
    obtain ⟨x, v, t0, hv, hst, hsw, _⟩ := decomp hC.zero hw
    rw [hsw]
    refine follow (lemma1 hC) _ (fun _ _ => True) ?_ ?_ F false x q t0 v
      (hG.depth t0 x t q d hst hent hans hnest) hv trivial
    · intro g u t' r _ hu hent' hok hans'
      have hok' : (match tb.nestAt t' r with
        | some d' => decide (d' < d)
        | none => false) = true := hok
      cases hn : tb.nestAt t' r with
      | none =>
        rw [hn] at hok'
        exact Bool.noConfusion hok'
      | some d' =>
        rw [hn] at hok'
        exact ih d' (of_decide_eq_true hok') u t' r hu hent' hans' hn
    · intros
      trivial

/-- The visits of the empty word (and so of any blank word) that the table
    says end do end: the anchor, as in `Typed.ends_of_len`. -/
theorem ends_of_blank {M : TM m n} {tb : Table m n} {gr rk st : Nat → Fin m → Nat} {C c F K : Nat}
    (hC : Consistent M tb F) (hG : Grows M tb gr rk st C c F K) (w : List (Fin n)) (t : Nat) (q : Fin m)
    (hw : typeOf tb w = some t) (hent : tb.entAt t q = true) (hans : tb.ansAt t q ≠ .never)
    (hlen : Len w 0) : Ends M q (start w) := by
  have ht : t = 0 := type_of_blank hC.zero w t hlen hw
  rw [ht] at hent hans
  have hanchor := hG.anchor q hent hans
  let c : PConf m n := ⟨q, 0, fun _ => blank n⟩
  have hrepE : Rep 0 c q (start ([] : List (Fin n))) := by
    refine ⟨rfl, ?_, rfl, ?_, ?_⟩
    · show (0 : Int) = 0 + ((0 : Nat) : Int)
      omega
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i
      rfl
  have hrepW : Rep 0 c q (start w) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · show (0 : Int) = 0 + ((0 : Nat) : Int)
      omega
    · show blank n = w.headD (blank n)
      rw [headD_eq_getD]
      exact (hlen 0 (Nat.le_refl 0)).symm
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i
      show blank n = w.tail.getD i (blank n)
      rw [getD_tail]
      exact (hlen (i + 1) (Nat.zero_le _)).symm
  refine ⟨K, ?_⟩
  cases hvw : vrun M K q (start w) with
  | halt => exact Or.inl rfl
  | back r w' => exact Or.inr ⟨r, w', rfl⟩
  | more q' t' =>
    exfalso
    obtain ⟨hnh, _⟩ := run_more K c q (start w) hrepW q' t' hvw
    rcases hanchor with hh | ⟨r, w0, hb⟩
    · obtain ⟨j, hj, hhalt⟩ := run_halt K c q (start ([] : List (Fin n))) hrepE hh
      exact hnh j hj hhalt
    · obtain ⟨j, hj, _, _, hp, _, _⟩ := run_back K c q (start ([] : List (Fin n))) hrepE r w0 hb
      have e : (j + 1) + (K - (j + 1)) = K := by omega
      cases hvj : vrun M (j + 1) q (start w) with
      | more q2 t2 =>
        have hp2 := (run_more (j + 1) c q (start w) hrepW q2 t2 hvj).2.p
        omega
      | halt =>
        have h1 := vrun_add_halt hvj (K - (j + 1))
        rw [e, hvw] at h1
        exact nomatch h1
      | back r2 w2 =>
        have h1 := vrun_add_back hvj (K - (j + 1))
        rw [e, hvw] at h1
        exact nomatch h1

/-- A visit in stratum `σ` to a typed word of at most `L` cells ends, where
    the table says it does. By induction on `σ`, then on `c * L` plus the
    potential of the visit. -/
theorem ends_of_len {M : TM m n} {tb : Table m n} {gr rk st : Nat → Fin m → Nat} {C c F K : Nat}
    (hC : Consistent M tb F) (hG : Grows M tb gr rk st C c F K) :
    ∀ (σ N L : Nat) (w : List (Fin n)) (t : Nat) (q : Fin m), st t q = σ → c * L + rk t q = N →
      typeOf tb w = some t → tb.entAt t q = true → tb.ansAt t q ≠ .never → Len w L →
      Ends M q (start w) := by
  intro σ
  induction σ using Nat.strongRecOn with
  | _ σ ihσ =>
  intro N
  induction N using Nat.strongRecOn with
  | _ N ihN =>
  intro L w t q hσ hN hw hent hans hlen
  cases L with
  | zero => exact ends_of_blank hC hG w t q hw hent hans hlen
  | succ ℓ =>
    obtain ⟨x, v, t0, hv, hst, hsw, hget⟩ := decomp hC.zero hw
    have hv1 : Len v ℓ := fun i hi => by
      have h1 := hlen (i + 1) (by omega)
      rw [hget (i + 1)] at h1
      exact h1
    rw [hsw]
    refine cfollow (lemma1 hC) gr _ (fun S u => S ≤ C → Len u (ℓ + S)) ?_ ?_ F 0 x q t0 v
      (hG.cond t0 x t q hst hent hans) hv (fun _ => hv1)
    · intro S u t' r hP hu hent' hok hans'
      have hok' : ((tb.nestAt t' r).isSome || decide (st t' r < st t q) ||
          (decide (st t' r = st t q) && decide (S ≤ C) &&
            decide (c * S + rk t' r < c + rk t q))) = true := hok
      cases hn : tb.nestAt t' r with
      | some d => exact ends_of_nest hC hG d u t' r hu hent' hans' hn
      | none =>
        rw [hn] at hok'
        simp only [Option.isSome_none, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hok'
        rw [hσ] at hok'
        rcases hok' with hlt | ⟨⟨heq, hSC⟩, hμ⟩
        · exact ihσ _ hlt _ u.length u t' r rfl rfl hu hent' hans'
            fun _ hi => getD_of_length_le _ _ _ hi
        · refine ihN (c * (ℓ + S) + rk t' r) ?_ (ℓ + S) u t' r heq rfl hu hent' hans' (hP hSC)
          rw [← hN, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
    · intro S u t' r N' s2 u' hP hu hent' _ hb hS
      have h1 : S ≤ C := by omega
      have h2 : gr t' r ≤ C := by omega
      have := grow_len hC hG N' u t' r s2 u' (ℓ + S) hu hent' h2 hb (hP h1)
      rw [Nat.add_assoc] at this
      exact this

/-- Every visit to a typed word, in a state that may enter its type, ends
    unless the table says `never`: what `Typed.lemma2` and `lemma2g` say. -/
def EndsAll (M : TM m n) (tb : Table m n) : Prop :=
  ∀ (w : List (Fin n)) (t : Nat) (q : Fin m), typeOf tb w = some t → tb.entAt t q = true →
    tb.ansAt t q ≠ .never → Ends M q (start w)

/-- Lemma 2 with growth, potential and strata. -/
theorem lemma2g {M : TM m n} {tb : Table m n} {gr rk st : Nat → Fin m → Nat} {C c F K : Nat}
    (hC : Consistent M tb F) (hG : Grows M tb gr rk st C c F K) : EndsAll M tb :=
  fun w t q hw hent hans =>
    ends_of_len hC hG (st t q) _ w.length w t q rfl rfl hw hent hans fun _ hi =>
      getD_of_length_le _ _ _ hi

theorem endsAll_of_grounded {M : TM m n} {tb : Table m n} {F K : Nat}
    (hC : Consistent M tb F) (hG : Grounded M tb F K) : EndsAll M tb :=
  fun _ _ _ hw hent hans => Typed.lemma2 hC hG hw hent hans

/-! ## The check as a boolean -/

/-- The columns as lists indexed by type, as a certificate gives them: a
    missing growth is `2` (no bound under the cap `1`), a missing potential
    or stratum `0`. -/
def growAt (gr : List (List Nat)) (t : Nat) (q : Fin m) : Nat := (gr.getD t []).getD q.val 2

def rankAt (rk : List (List Nat)) (t : Nat) (q : Fin m) : Nat := (rk.getD t []).getD q.val 0

/-- Check 2 with growth, potential and strata, as a boolean. -/
def growB (M : TM m n) (tb : Table m n) (gr rk st : Nat → Fin m → Nat) (C c F K : Nat) : Bool :=
  ((List.finRange m).all fun q => !tb.entAt 0 q || (tb.ansAt 0 q).isNever ||
      match vrun M K q (start ([] : List (Fin n))) with
      | .halt => true
      | .back _ _ => true
      | .more _ _ => false) &&
  (forAll tb fun t0 x t q => (tb.ansAt t q).isNever ||
      ((match tb.nestAt t q with
        | none => true
        | some d => walk M tb (fun _ t' r =>
            match tb.nestAt t' r with
            | some d' => decide (d' < d)
            | none => false) F false x q t0) &&
        cwalk M tb gr (condOK tb rk st C c (rk t q) (st t q)) F 0 x q t0)) &&
  (forAll tb fun t0 x t q => !decide (gr t q ≤ C) || !(tb.ansAt t q).isReturns ||
      gwalk M tb gr C (gr t q) (decide (x = blank n) && decide (t0 = 0)) F 0 x q t0)

theorem grows_of_growB {M : TM m n} {tb : Table m n} {gr rk st : Nat → Fin m → Nat} {C c F K : Nat}
    (h : growB M tb gr rk st C c F K = true) : Grows M tb gr rk st C c F K := by
  unfold growB at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hA, hD⟩, hV⟩ := h
  have hnn : ∀ {a : Ans m}, a ≠ .never → a.isNever = false := by
    intro a ha
    cases a with
    | never => exact absurd rfl ha
    | halts => rfl
    | returns r t => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q he ha
    have h1 := List.all_eq_true.1 hA q (List.mem_finRange q)
    rw [he, hnn ha] at h1
    cases hv : vrun M K q (start ([] : List (Fin n))) with
    | halt => exact Or.inl rfl
    | back r w => exact Or.inr ⟨r, w, rfl⟩
    | more q' t' =>
      rw [hv] at h1
      exact Bool.noConfusion h1
  · intro t0 x t q d hs he ha hn
    have h1 := forAll_spec hD hs he
    rw [hnn ha, Bool.false_or, Bool.and_eq_true] at h1
    have h2 := h1.1
    rw [hn] at h2
    exact h2
  · intro t0 x t q hs he ha
    have h1 := forAll_spec hD hs he
    rw [hnn ha, Bool.false_or, Bool.and_eq_true] at h1
    exact h1.2
  · intro t0 x t q hs he hg hr
    have h1 := forAll_spec hV hs he
    obtain ⟨r, t', hr⟩ := hr
    rw [decide_eq_true hg, hr] at h1
    exact h1

end Grow

end Utmost
