import Universality.R110

/-!
# `R110D63`: Rule 110, halting when a `D` reaches the wall

`D63.machine`, the table

`0LD1RA2RB_2RA2RA2RC_2LE2RA1RC_0RA1LD2LD_---1RE2RF_1LD0LE2LF`

(`R110D63`, `universality/rule110-engine.md` §3), is `R110F`'s pass (`A`,
`B`, `C`) and walk home (`D`) with a different right end. The row starts
with one `1` (a `0` cell) to its left, the *pad*, with the head on it in `A`;
the pad never changes (`next (false :: x) = false :: next x`).

- A pass that ends after `0 1` turns one cell later than `R110F`'s
  (`B0 = 2RA`, `A0 = 0LD`): `round_b`.
- A pass that ends after `1 1 1` leaves a `1` past the new wall
  (`C0 = 2LE`, `E1 = 1RE`, `E2 = 2RF`, `F0 = 1LD`): `round_c1`. The next
  pass reads it as a `0` cell, ends in `A` and turns at once: `round_p`.
- A pass that ends after `0 1 1` sends `F` left over the run of `1`s that
  ends the new row (`C0 = 2LE`, `E2 = 2RF`, `F2 = 2LF`). `F1 = 0LE` blanks
  the first `0` and `E` reads the cell past it: a `0`, or the blank past the
  left end, halts (`E1 = 1RE` back onto the blank, `E0 = ---`); a `1` sends
  `F` back to restore the cell (`E2 = 2RF`, `F0 = 1LD`) and `D` home
  (`walk`, `round_c0`).

So the machine halts in the round that starts on a row `x` iff `eventD x`:
`x` ends `0 1 1`, and the run of `1`s ending `next x` has `0 0` in front of
it, counting cells off the row as `0` (`halts_iff`). In the ether's
period-7 wall every row ending `0 1 1` is followed by one ending `0 1 1 0 1 1 1`;
a `D` glider reaching that wall makes it `0 0 0 0 1 1 1` and the like, and
`A` gliders never make the event (`universality/rule110-engine.md` §3 has
the tests). `witness` turns `Universal eventD` into a `UniformUTMWitness`
at `(6, 3)`.
-/

namespace Utmost

namespace R110

/-- The row ends `0 1 1`. -/
def ends011 (x : List Bool) : Bool :=
  match x.reverse with
  | true :: true :: false :: _ => true
  | _ => false

theorem ends011_wall (y : List Bool) (a b : Bool) :
    ends011 (y ++ [a, b, true]) = (!a && b) := by
  cases a <;> cases b <;> simp [ends011]

/-- On a row given right to left: past the run of `1`s it starts with and
    the `0` after it, is the next cell a `0` or off the list? -/
def front00 : List Bool → Bool
  | true :: r => front00 r
  | false :: true :: _ => false
  | false :: _ => true
  | [] => false

/-- The halting event of `D63.machine`: the row ends `0 1 1`, and the run of
    `1`s that ends the next row has `0 0` in front of it (cells off the row
    are `0`). -/
def eventD (x : List Bool) : Bool :=
  ends011 x && front00 ((next x).reverse ++ [false])

/-- A `0` cell left of a row stays there. -/
theorem next_pad (x : List Bool) : next (false :: x) = false :: next x := rfl

end R110

/-! ## `R110D63` -/

namespace R110.D63

open R110

/-- Standard-format TM (6, 3):
    `0LD1RA2RB_2RA2RA2RC_2LE2RA1RC_0RA1LD2LD_---1RE2RF_1LD0LE2LF` -/
def machine : TM 6 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 1, 2 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨2, by omega⟩ .L ⟨4, by omega⟩
  | 2, 1 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 2, 2 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 2 => .step ⟨2, by omega⟩ .L ⟨3, by omega⟩
  | 4, 0 => .halt
  | 4, 1 => .step ⟨1, by omega⟩ .R ⟨4, by omega⟩
  | 4, 2 => .step ⟨2, by omega⟩ .R ⟨5, by omega⟩
  | 5, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 5, 1 => .step ⟨0, by omega⟩ .L ⟨4, by omega⟩
  | 5, 2 => .step ⟨2, by omega⟩ .L ⟨5, by omega⟩
  | _, _ => .halt

def q : PS → Fin 6
  | .a => 0
  | .b => 1
  | .c => 2

abbrev qD : Fin 6 := 3
abbrev qE : Fin 6 := 4
abbrev qF : Fin 6 := 5

theorem hpass (s : PS) (r : Bool) :
    machine.trans (q s) (sym r) = .step (sym (s.out r)) .R (q (s.next r)) := by
  cases s <;> cases r <;> rfl

theorem hD (r : Bool) : machine.trans qD (sym r) = .step (sym r) .L qD := by
  cases r <;> rfl

theorem hDb : machine.trans qD (blank 3) = .step (blank 3) .R (q .a) := rfl

theorem sym_ne_blank (b : Bool) : sym b ≠ blank 3 := by
  cases b <;> decide

/-- `E` on a blank halts. -/
theorem haltE (L R : List (Fin 3)) (h : L = [] ∨ L = [blank 3]) :
    Halts machine (.running qE (Tape.atL L R)) := by
  refine ⟨1, ?_⟩
  rcases h with rfl | rfl <;> rfl

theorem haltE' (P R : List (Fin 3)) : Halts machine (.running qE (Tape.atR P (blank 3 :: R))) :=
  ⟨1, rfl⟩

/-- The pass, from a tape with nothing or one stored blank past the row. -/
theorem pass_u (w : List Bool) (L R : List (Fin 3)) (hR : R = [] ∨ R = [blank 3]) :
    Reaches machine (.running (q .a) (Tape.atR L (w.map sym ++ R)))
      (.running (q (fin .a w)) (Tape.atR ((outs .a w).reverse.map sym ++ L) [])) := by
  rcases hR with rfl | rfl
  · simpa using pass machine sym q hpass w .a L []
  · exact pass machine sym q hpass w .a L [blank 3]

/-- `F` walking left from the end of the new row over `l` (the row's cells,
    nearest first; `R` the cells it has passed): if `front00 l` it halts;
    otherwise `D` takes over on the first `1` past the first `0`, with the
    tape as it was. -/
theorem walk (l : List Bool) (L R : List (Fin 3)) (hL : L = [] ∨ L = [blank 3])
    (hl : false ∈ l) :
    (front00 l = true → Halts machine (.running qF (Tape.atL (l.map sym ++ L) R))) ∧
    (front00 l = false → ∃ u v, l = u ++ v ∧
      Reaches machine (.running qF (Tape.atL (l.map sym ++ L) R))
        (.running qD (Tape.atL (v.map sym ++ L) (u.reverse.map sym ++ R)))) := by
  induction l generalizing R with
  | nil => simp at hl
  | cons r rs ih =>
    cases r with
    | true =>
      have hrs : false ∈ rs := by simpa using hl
      have s1 : Reaches machine (.running qF (Tape.atL ((true :: rs).map sym ++ L) R))
          (.running qF (Tape.atL (rs.map sym ++ L) (sym true :: R))) :=
        Reaches.atL_left machine (q := qF) (q' := qF) (a := sym true) (w := sym true) rfl _ _
      obtain ⟨ih1, ih2⟩ := ih (sym true :: R) hrs
      refine ⟨fun h => s1.halts_of (ih1 (by simpa [front00] using h)), fun h => ?_⟩
      obtain ⟨u, v, rfl, hr⟩ := ih2 (by simpa [front00] using h)
      exact ⟨true :: u, v, rfl, s1.trans (by simpa using hr)⟩
    | false =>
      have s1 : ∀ (t : List (Fin 3)),
          Reaches machine (.running qF (Tape.atL (sym false :: t) R))
            (.running qE (Tape.atL t (blank 3 :: R))) := fun t =>
        Reaches.atL_left machine (q := qF) (q' := qE) (a := sym false) (w := blank 3) rfl _ _
      cases rs with
      | nil =>
        refine ⟨fun _ => ?_, fun h => absurd h (by simp [front00])⟩
        exact (s1 L).halts_of (haltE L _ hL)
      | cons r2 rs2 =>
        cases r2 with
        | true =>
          refine ⟨fun h => absurd h (by simp [front00]), fun _ => ⟨[false], true :: rs2, rfl, ?_⟩⟩
          have s2 := Reaches.atL_right machine (q := qE) (q' := qF) (a := sym true)
            (w := sym true) rfl (rs2.map sym ++ L) (blank 3 :: R)
          have s3 := Reaches.atR_left machine (q := qF) (q' := qD) (a := blank 3)
            (w := sym false) rfl (sym true :: (rs2.map sym ++ L)) R
          simpa using (s1 _).trans (s2.trans s3)
        | false =>
          refine ⟨fun _ => ?_, fun h => absurd h (by simp [front00])⟩
          have s2 := Reaches.atL_right machine (q := qE) (q' := qE) (a := sym false)
            (w := sym false) rfl (rs2.map sym ++ L) (blank 3 :: R)
          exact ((s1 _).trans s2).halts_of (haltE' _ _)

/-- A round on a row whose pass ends in `B` (the row ends `0 1`). -/
theorem round_b (w : List Bool) (hf : fin .a w = .b) (L R : List (Fin 3))
    (hL : L = [] ∨ L = [blank 3]) (hR : R = [] ∨ R = [blank 3]) :
    Reaches machine (.running (q .a) (Tape.atR L (w.map sym ++ R)))
      (.running (q .a) (Tape.atR [blank 3] ((outs .a w ++ [true]).map sym ++ [blank 3]))) := by
  refine (pass_u w L R hR).trans ?_
  rw [hf]
  have e : Tape.atR ((outs .a w).reverse.map sym ++ L) ([] : List (Fin 3)) =
      Tape.atR ((outs .a w).reverse.map sym ++ L) [blank 3] := rfl
  rw [e]
  refine (Reaches.atR_right machine (q := q .b) (q' := q .a) (a := blank 3) (w := sym true)
    rfl _ _).trans ?_
  refine (Reaches.atR_nil_left machine (q := q .a) (q' := qD) (w := blank 3) rfl _).trans ?_
  have h3 := home machine sym qD (q .a) hD hDb (outs .a w ++ [true]) L [blank 3] hL
  simpa using h3

/-- A round on a row ending `1 1 1`: the pass ends in `C`, `E` reads the `0`
    it wrote before the new wall, and `F` leaves a pad past it. -/
theorem round_c1 (w : List Bool) (hf : fin .a w = .c) (P : List Bool)
    (ho : (outs .a w).reverse = false :: P) (L R : List (Fin 3))
    (hL : L = [] ∨ L = [blank 3]) (hR : R = [] ∨ R = [blank 3]) :
    Reaches machine (.running (q .a) (Tape.atR L (w.map sym ++ R)))
      (.running (q .a) (Tape.atR [blank 3] ((outs .a w ++ [true]).map sym ++ [sym false]))) := by
  refine (pass_u w L R hR).trans ?_
  rw [hf, ho]
  simp only [List.map_cons, List.cons_append]
  refine (Reaches.atR_nil_left machine (q := q .c) (q' := qE) (w := sym true) rfl _).trans ?_
  refine (Reaches.atL_right machine (q := qE) (q' := qE) (a := sym false) (w := sym false)
    rfl _ _).trans ?_
  refine (Reaches.atR_right machine (q := qE) (q' := qF) (a := sym true) (w := sym true)
    rfl _ _).trans ?_
  refine (Reaches.atR_nil_left machine (q := qF) (q' := qD) (w := sym false) rfl _).trans ?_
  have h3 := home machine sym qD (q .a) hD hDb (outs .a w ++ [true]) L [sym false] hL
  have hw : outs .a w = (false :: P).reverse := by rw [← ho, List.reverse_reverse]
  rw [hw] at h3 ⊢
  simpa using h3

/-- A round on a row ending `0 1 1`: halts if `front00` of the new row (all
    but its wall, nearest first), and otherwise ends as in `R110F`. -/
theorem round_c0 (w : List Bool) (hf : fin .a w = .c) (P : List Bool)
    (ho : (outs .a w).reverse = true :: P) (hP : false ∈ P) (L R : List (Fin 3))
    (hL : L = [] ∨ L = [blank 3]) (hR : R = [] ∨ R = [blank 3]) :
    (front00 (true :: P) = true →
      Halts machine (.running (q .a) (Tape.atR L (w.map sym ++ R)))) ∧
    (front00 (true :: P) = false →
      Reaches machine (.running (q .a) (Tape.atR L (w.map sym ++ R)))
        (.running (q .a) (Tape.atR [blank 3] ((outs .a w ++ [true]).map sym)))) := by
  have h1 : Reaches machine (.running (q .a) (Tape.atR L (w.map sym ++ R)))
      (.running qF (Tape.atL ((true :: P).map sym ++ L) [sym true])) := by
    refine (pass_u w L R hR).trans ?_
    rw [hf, ho]
    simp only [List.map_cons, List.cons_append]
    refine (Reaches.atR_nil_left machine (q := q .c) (q' := qE) (w := sym true) rfl _).trans ?_
    refine (Reaches.atL_right machine (q := qE) (q' := qF) (a := sym true) (w := sym true)
      rfl _ _).trans ?_
    exact Reaches.atR_left machine (q := qF) (q' := qF) (a := sym true) (w := sym true) rfl _ _
  obtain ⟨w1, w2⟩ := walk (true :: P) L [sym true] hL (by simp [hP])
  refine ⟨fun h => h1.halts_of (w1 h), fun h => ?_⟩
  obtain ⟨u, v, huv, hr⟩ := w2 h
  have h3 := home machine sym qD (q .a) hD hDb v.reverse L (u.reverse.map sym ++ [sym true]) hL
  have hw : outs .a w = v.reverse ++ u.reverse := by
    rw [← List.reverse_append, ← huv, ← ho, List.reverse_reverse]
  rw [hw]
  refine h1.trans (hr.trans ?_)
  simpa using h3

/-- A round with a pad past the wall: the pass reads it as a `0` cell, ends
    in `A` and turns. -/
theorem round_p (w : List Bool) (L : List (Fin 3)) (hL : L = [] ∨ L = [blank 3]) :
    Reaches machine (.running (q .a) (Tape.atR L (w.map sym ++ [sym false])))
      (.running (q .a) (Tape.atR [blank 3] ((next w).map sym ++ [blank 3]))) := by
  have h1 := pass machine sym q hpass (w ++ [false]) .a L []
  have hf : fin .a (w ++ [false]) = .a := by rw [fin_append]; simp [fin]
  rw [hf] at h1
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_nil] at h1
  refine h1.trans ?_
  refine (Reaches.atR_nil_left machine (q := q .a) (q' := qD) (w := blank 3) rfl _).trans ?_
  have h3 := home machine sym qD (q .a) hD hDb (outs .a (w ++ [false])) L [blank 3] hL
  have hn : outs .a (w ++ [false]) = next w := by
    rw [next_eq, outs_append]; simp [outs]
  rw [hn] at h3
  simpa [hn] using h3

/-- How the machine stands at the start of a round on row `x`: `A` on the
    pad, nothing or one blank stored to the left; past the wall nothing, one
    stored blank, or a pad when `x` ends `0 1`. -/
def Rel (x : List Bool) (c : Config 6 3) : Prop :=
  Valid x ∧ ∃ L R, (L = [] ∨ L = [blank 3]) ∧
    ((R = [] ∨ R = [blank 3]) ∨ (R = [sym false] ∧ ∃ y, x = y ++ [false, true])) ∧
    c = .running (q .a) (Tape.atR L ((false :: x).map sym ++ R))

/-- A round changes the configuration: the cells past the pad differ. -/
theorem ne_round (x : List Bool) (L L' R R' : List (Fin 3))
    (h : R.length ≠ R'.length + 1 ∨ (blank 3 ∈ R ∧ blank 3 ∉ R')) :
    (Config.running (q .a) (Tape.atR L ((false :: x).map sym ++ R)) : Config 6 3) ≠
      .running (q .a) (Tape.atR L' ((false :: next x).map sym ++ R')) := by
  intro he
  injection he with _ ht
  have hr := congrArg Tape.right ht
  simp only [Tape.atR, List.map_cons, List.cons_append, List.tail_cons] at hr
  rcases h with h | ⟨h1, h2⟩
  · have := congrArg List.length hr
    simp [length_next] at this
    omega
  · have hm : blank 3 ∈ x.map sym ++ R := List.mem_append_right _ h1
    rw [hr] at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨b, -, hb⟩ := List.mem_map.mp hm
      exact sym_ne_blank b hb
    · exact h2 hm

/-- The pieces of a row with a wall, behind the pad. -/
theorem parts (y : List Bool) (a b : Bool) :
    fin .a (false :: (y ++ [a, b, true])) =
      (((fin .a (false :: y)).next a).next b).next true ∧
    (outs .a (false :: (y ++ [a, b, true]))).reverse =
      (((fin .a (false :: y)).next a).next b).out true ::
        ((fin .a (false :: y)).next a).out b :: (fin .a (false :: y)).out a ::
          (outs .a (false :: y)).reverse ∧
    next (false :: (y ++ [a, b, true])) = outs .a (false :: (y ++ [a, b, true])) ++ [true] := by
  have e : false :: (y ++ [a, b, true]) = (false :: y) ++ [a, b, true] := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e, fin_append]; rfl
  · rw [e, outs_append]; simp [outs, fin]
  · rw [e, next_eq, fin_wall]

theorem false_mem_outs (x : List Bool) : false ∈ (outs .a (false :: x)).reverse := by
  simp [outs]

/-- What `eventD` reads, as `F` sees it: the new row's cells but its wall,
    nearest first, with the pad. -/
theorem front_eq (y : List Bool) (a b : Bool) :
    front00 ((next (y ++ [a, b, true])).reverse ++ [false]) =
      front00 (outs .a (false :: (y ++ [a, b, true]))).reverse := by
  have h := (parts y a b).2.2
  rw [next_pad] at h
  have h2 : (next (y ++ [a, b, true])).reverse ++ [false] =
      (false :: next (y ++ [a, b, true])).reverse := by simp
  rw [h2, h]
  simp [front00]

/-- A row ending `1 1 1` is followed by one ending `0 1`. -/
theorem next_111 (y : List Bool) :
    next (y ++ [true, true, true]) =
      (outs .a y ++ [(fin .a y).out true, ((fin .a y).next true).out true]) ++ [false, true] := by
  rw [next_eq, fin_wall, outs_append]
  simp [outs]

/-- On a row with a wall, started with a pad: the machine halts iff some row
    satisfies `eventD`. -/
theorem halts_iff (x : List Bool) (hx : Valid x) :
    HaltsFrom machine (q .a) (Tape.ofList ((false :: x).map sym)) ↔
      ∃ k, eventD (iter R110.next k x) = true := by
  unfold HaltsFrom
  rw [halts_iff_iter, tape_ofList]
  refine halts_iff_of_simulation R110.next (step machine) eventD Config.isHalted Rel
    (isHalted_step machine) ?_ ?_ ?_ ⟨hx, [], [], .inl rfl, .inl (.inl rfl), by simp⟩
  · -- the event halts the round
    rintro x c ⟨⟨y, a, b, rfl⟩, L, R, hL, hR, rfl⟩ he
    have he' : ends011 (y ++ [a, b, true]) = true ∧
        front00 (outs .a (false :: (y ++ [a, b, true]))).reverse = true := by
      simpa [eventD, front_eq] using he
    obtain ⟨h011, hfr⟩ := he'
    rw [ends011_wall] at h011
    have ha : a = false := by cases a <;> simp_all
    have hb : b = true := by cases b <;> simp_all
    subst ha hb
    rcases hR with hR | ⟨-, z, hz⟩
    · obtain ⟨hf, ho, -⟩ := parts y false true
      generalize fin .a (false :: y) = s at hf ho
      simp only [PS.next_false, PS.a_next_true, PS.b_next_true, PS.b_out] at hf ho
      have hP : false ∈ (PS.a.out true :: s.out false :: (outs .a (false :: y)).reverse) := by
        have := false_mem_outs (y ++ [false, true, true])
        rw [ho] at this
        simpa using this
      obtain ⟨c1, -⟩ := round_c0 _ hf _ ho hP L R hL hR
      exact (halts_iff_iter machine _).mp (c1 (by rw [← ho]; exact hfr))
    · have := congrArg List.reverse hz
      simp at this
  · rintro x c ⟨-, L, R, -, -, rfl⟩ hc
    exact absurd hc (by simp [Config.isHalted])
  · -- a round without the event
    rintro x c ⟨hx, L, R, hL, hR, rfl⟩ he
    obtain ⟨y, a, b, rfl⟩ := hx
    have hv : Valid (next (y ++ [a, b, true])) := Valid.next ⟨y, a, b, rfl⟩
    rcases hR with hR | ⟨rfl, z, hz⟩
    · obtain ⟨hf, ho, hn⟩ := parts y a b
      rw [next_pad] at hn
      cases b with
      | false =>
        have hf' : fin .a (false :: (y ++ [a, false, true])) = .b := by rw [hf]; simp
        have r := round_b _ hf' L R hL hR
        rw [← hn] at r
        have hne := ne_round (y ++ [a, false, true]) L [blank 3] R [blank 3]
          (by rcases hR with rfl | rfl <;> simp)
        obtain ⟨k, hk, hit⟩ := Reaches.iter_pos_of_ne r hne
        exact ⟨k, hk, by rw [hit]; exact ⟨hv, [blank 3], [blank 3], .inr rfl, .inl (.inr rfl), rfl⟩⟩
      | true =>
        have hf' : fin .a (false :: (y ++ [a, true, true])) = .c := by
          rw [hf]; cases fin .a (false :: y) <;> cases a <;> rfl
        cases a with
        | true =>
          generalize fin .a (false :: y) = s at ho
          simp only [PS.next_true_true, PS.c_out, Bool.not_true] at ho
          have r := round_c1 _ hf' _ ho L R hL hR
          rw [← hn] at r
          have hne := ne_round (y ++ [true, true, true]) L [blank 3] R [sym false]
            (by rcases hR with rfl | rfl <;> simp)
          obtain ⟨k, hk, hit⟩ := Reaches.iter_pos_of_ne r hne
          exact ⟨k, hk, by
            rw [hit]
            exact ⟨hv, [blank 3], [sym false], .inr rfl, .inr ⟨rfl, _, next_111 y⟩, rfl⟩⟩
        | false =>
          have hfr : front00 (outs .a (false :: (y ++ [false, true, true]))).reverse = false := by
            simpa [eventD, front_eq, ends011_wall] using he
          generalize fin .a (false :: y) = s at ho
          simp only [PS.next_false, PS.a_next_true, PS.b_out] at ho
          have hP : false ∈ (PS.a.out true :: s.out false :: (outs .a (false :: y)).reverse) := by
            have := false_mem_outs (y ++ [false, true, true])
            rw [ho] at this
            simpa using this
          obtain ⟨-, c2⟩ := round_c0 _ hf' _ ho hP L R hL hR
          have r := c2 (by rw [← ho]; exact hfr)
          rw [← hn] at r
          have hne := ne_round (y ++ [false, true, true]) L [blank 3] R []
            (by rcases hR with rfl | rfl <;> simp)
          rw [List.append_nil] at hne
          obtain ⟨k, hk, hit⟩ := Reaches.iter_pos_of_ne r hne
          exact ⟨k, hk, by
            rw [hit]; exact ⟨hv, [blank 3], [], .inr rfl, .inl (.inl rfl), by simp⟩⟩
    · have r := round_p (false :: (y ++ [a, b, true])) L hL
      rw [next_pad] at r
      have hne := ne_round (y ++ [a, b, true]) L [blank 3] [sym false] [blank 3] (by simp)
      obtain ⟨k, hk, hit⟩ := Reaches.iter_pos_of_ne r hne
      exact ⟨k, hk, by rw [hit]; exact ⟨hv, [blank 3], [blank 3], .inr rfl, .inl (.inr rfl), rfl⟩⟩

/-- `R110D63` is a uniform standard UTM at `(6, 3)` if Rule 110 is universal
    from finite configurations with the halting event `eventD`. -/
def witness (h : Universal eventD) : UniformUTMWitness machine where
  startState := q .a
  encodeTape M q t := Tape.ofList ((false :: h.encode M q t).map sym)
  correct M q t := (halts_iff _ (h.valid M q t)).trans (h.correct M q t)

end R110.D63

end Utmost
