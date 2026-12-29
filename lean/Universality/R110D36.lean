import Universality.R110D63

/-!
# `R110D36`: Rule 110 at `(3, 6)`, halting when a `D` reaches the wall

`D36.machine`, the table

`0RA3RA4RB1LA2LA0LB_2LA4RA4RC5LB4RC---_4LC4RA3RC3RA5RA3RB`

(`R110D36`, `universality/rule110-engine.md` §4 and
`universality/rule110-detectors.md` §1), halts on the same event as
`R110D63`, `R110.eventD`, from the same tape: the row with one `0` cell, the
*pad*, to its left (`halts_iff` is `D63.halts_iff` word for word). So one
`Universal eventD` makes both `(6, 3)` and `(3, 6)` standard universal.

Symbols: blank, `1` and `2` a cell at rest (`0`, `1`), `3` and `4` a cell the
pass has written (`0`, `1`), `5` a marked `0`. Three states are enough
because `A` is both the first state of `R110F`'s pass, on cells at rest, and
the walk home, on written cells, which it puts back at rest.

- The pass (`A B C` on `1`, `2`) writes `3`, `4`: `pass`. The walk home
  (`A3 = 1LA`, `A4 = 2LA`, `A0 = 0RA`): `home`.
- A pass that ends after `0 1` writes the new wall at rest and walks home
  (`B0 = 2LA`): `round_b`.
- A pass that ends after `1 1` writes the new wall as `4` (`C0 = 4LC`) and
  reads the cell before it. A `0` (the row ended `1 1 1`): `C3 = 3RA`,
  `A4 = 2LA`, home (`round_c1`). A `1` (the row ended `0 1 1`): `C4 = 5RA`,
  `A4 = 2LA`, `A5 = 0LB` leave that cell blank, a *hole*, with `B` left of
  it (`round_c0`).
- The hole walks left over the run of `1`s (`B4 = 4RC`, `C0 = 4LC`,
  `C4 = 5RA`, `A4 = 2LA`, `A5 = 0LB`); at the first `0`, `B3 = 5LB` marks
  `0`s going left. At a `1`, `C5 = 3RB` restores the nearest mark and `B`
  reads the next cell: a second mark halts (`B5`), the hole fills
  (`B0 = 2LA`) and `A` walks home (`walk`, `marks2`). Past the left end of
  the row, `B0 = 2LA`, `A0 = 0RA` and `A2 = 4RB` bring `B` back onto the
  last mark, and it halts (`halt_end`).

So the round on `x` halts iff `x` ends `0 1 1` and the run of `1`s that ends
`next x` has `0 0` in front of it, counting cells off the row as `0`: that
is `eventD`. The pad is what makes a run that reaches the left end see a
`0` first; without it, a row whose next row is all `1`s would leave a stray
`1` on the left (`universality/rule110-detectors.md` §1).
-/

namespace Utmost

namespace R110.D36

open R110

/-- Standard-format TM (3, 6):
    `0RA3RA4RB1LA2LA0LB_2LA4RA4RC5LB4RC---_4LC4RA3RC3RA5RA3RB` -/
def machine : TM 3 6 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 0, 1 => .step ⟨3, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨4, by omega⟩ .R ⟨1, by omega⟩
  | 0, 3 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 4 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 0, 5 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨4, by omega⟩ .R ⟨0, by omega⟩
  | 1, 2 => .step ⟨4, by omega⟩ .R ⟨2, by omega⟩
  | 1, 3 => .step ⟨5, by omega⟩ .L ⟨1, by omega⟩
  | 1, 4 => .step ⟨4, by omega⟩ .R ⟨2, by omega⟩
  | 1, 5 => .halt
  | 2, 0 => .step ⟨4, by omega⟩ .L ⟨2, by omega⟩
  | 2, 1 => .step ⟨4, by omega⟩ .R ⟨0, by omega⟩
  | 2, 2 => .step ⟨3, by omega⟩ .R ⟨2, by omega⟩
  | 2, 3 => .step ⟨3, by omega⟩ .R ⟨0, by omega⟩
  | 2, 4 => .step ⟨5, by omega⟩ .R ⟨0, by omega⟩
  | 2, 5 => .step ⟨3, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-- A cell at rest: `1` for a `0`, `2` for a `1`. -/
def rest : Bool → Fin 6
  | false => ⟨1, by omega⟩
  | true => ⟨2, by omega⟩

/-- A cell the pass has written: `3` for a `0`, `4` for a `1`. -/
def pas : Bool → Fin 6
  | false => ⟨3, by omega⟩
  | true => ⟨4, by omega⟩

/-- A marked `0`. -/
abbrev mark : Fin 6 := 5

def q : PS → Fin 3
  | .a => 0
  | .b => 1
  | .c => 2

abbrev qA : Fin 3 := 0
abbrev qB : Fin 3 := 1
abbrev qC : Fin 3 := 2

theorem hpass (s : PS) (r : Bool) :
    machine.trans (q s) (rest r) = .step (pas (s.out r)) .R (q (s.next r)) := by
  cases s <;> cases r <;> rfl

theorem hhome (r : Bool) : machine.trans qA (pas r) = .step (rest r) .L qA := by
  cases r <;> rfl

/-- The pass, reading cells at rest and leaving them written. -/
theorem pass (x : List Bool) : ∀ (s : PS) (L R : List (Fin 6)),
    Reaches machine (.running (q s) (Tape.atR L (x.map rest ++ R)))
      (.running (q (fin s x)) (Tape.atR ((outs s x).reverse.map pas ++ L) R)) := by
  induction x with
  | nil => intro s L R; exact Reaches.refl _ _
  | cons r rs ih =>
    intro s L R
    refine (Reaches.atR_right machine (hpass s r) L _).trans ?_
    have := ih (s.next r) (pas (s.out r) :: L) R
    simpa [outs, fin, List.map_append] using this

/-- The walk home over written cells, putting them back at rest, and the
    turn at the left end, from a tape with nothing or one blank stored to the
    left. -/
theorem home (xs : List Bool) (L R : List (Fin 6)) (hL : L = [] ∨ L = [blank 6]) :
    Reaches machine (.running qA (Tape.atL (xs.reverse.map pas ++ L) R))
      (.running qA (Tape.atR [blank 6] (xs.map rest ++ R))) := by
  have hloop : (xs.reverse.map pas).all (machine.loops .L qA) = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    simp [TM.loops, hhome r]
  have hw : ∀ r, machine.write qA (pas r) = rest r := fun r => by simp [TM.write, hhome r]
  refine (Reaches.sweepL machine qA _ hloop L R).trans ?_
  have hend : Tape.atL L (xs.map rest ++ R) = Tape.atR [] (blank 6 :: (xs.map rest ++ R)) := by
    rcases hL with rfl | rfl <;> rfl
  have hmap : (xs.reverse.map pas).reverse.map (machine.write qA) = xs.map rest := by
    simp [List.map_reverse, Function.comp_def, hw]
  rw [hmap, hend]
  exact Reaches.atR_right machine (q := qA) (q' := qA) (a := blank 6) (w := blank 6) rfl [] _

/-- `B` past the left end of the row, with a mark right of it, halts:
    `B0 = 2LA`, `A0 = 0RA`, `A2 = 4RB`, and `B` reads the mark. -/
theorem halt_end (L R : List (Fin 6)) (hL : L = [] ∨ L = [blank 6]) :
    Halts machine (.running qB (Tape.atL L (mark :: R))) := by
  rcases hL with rfl | rfl <;> exact ⟨4, rfl⟩

/-- `B` marking `0`s with two marks behind it halts: at a `1` it steps back,
    restores one mark and reads the other; past the end, `halt_end`. -/
theorem marks2 (l : List Bool) (L R : List (Fin 6)) (hL : L = [] ∨ L = [blank 6]) :
    Halts machine (.running qB (Tape.atL (l.map pas ++ L) (mark :: mark :: R))) := by
  induction l generalizing R with
  | nil => exact halt_end L _ hL
  | cons r rs ih =>
    cases r with
    | false =>
      have s1 := Reaches.atL_left machine (q := qB) (q' := qB) (a := pas false) (w := mark)
        rfl (rs.map pas ++ L) (mark :: mark :: R)
      exact s1.halts_of (ih (mark :: R))
    | true =>
      have s1 := Reaches.atL_right machine (q := qB) (q' := qC) (a := pas true) (w := pas true)
        rfl (rs.map pas ++ L) (mark :: mark :: R)
      have s2 := Reaches.atR_right machine (q := qC) (q' := qB) (a := mark) (w := pas false)
        rfl (pas true :: (rs.map pas ++ L)) (mark :: R)
      exact (s1.trans s2).halts_of ⟨1, rfl⟩

/-- The hole, with `B` left of it, over `l` (the row's cells left of the
    hole, nearest first, the hole's own cell a `1`; `R` the cells right of
    it): if `front00 l` it halts; otherwise the hole has crossed the run of
    `1`s `u` and filled at its end, and `A` starts home on the rest `v`. -/
theorem walk (l : List Bool) (L R : List (Fin 6)) (hL : L = [] ∨ L = [blank 6])
    (hl : false ∈ l) :
    (front00 l = true → Halts machine (.running qB (Tape.atL (l.map pas ++ L) (blank 6 :: R)))) ∧
    (front00 l = false → ∃ u v, l = u ++ v ∧
      Reaches machine (.running qB (Tape.atL (l.map pas ++ L) (blank 6 :: R)))
        (.running qA (Tape.atL (v.map pas ++ L) ((u.reverse ++ [true]).map rest ++ R)))) := by
  induction l generalizing R with
  | nil => simp at hl
  | cons r rs ih =>
    cases r with
    | true =>
      have hrs : false ∈ rs := by simpa using hl
      -- the hole moves one cell left: `B4 C0 C4 A4 A5`
      have s1 : Reaches machine
          (.running qB (Tape.atL ((true :: rs).map pas ++ L) (blank 6 :: R)))
          (.running qB (Tape.atL (rs.map pas ++ L) (blank 6 :: rest true :: R))) := by
        have t1 := Reaches.atL_right machine (q := qB) (q' := qC) (a := pas true) (w := pas true)
          rfl (rs.map pas ++ L) (blank 6 :: R)
        have t2 := Reaches.atR_left machine (q := qC) (q' := qC) (a := blank 6) (w := pas true)
          rfl (pas true :: (rs.map pas ++ L)) R
        have t3 := Reaches.atL_right machine (q := qC) (q' := qA) (a := pas true) (w := mark)
          rfl (rs.map pas ++ L) (pas true :: R)
        have t4 := Reaches.atR_left machine (q := qA) (q' := qA) (a := pas true) (w := rest true)
          rfl (mark :: (rs.map pas ++ L)) R
        have t5 := Reaches.atL_left machine (q := qA) (q' := qB) (a := mark) (w := blank 6)
          rfl (rs.map pas ++ L) (rest true :: R)
        exact t1.trans (t2.trans (t3.trans (t4.trans t5)))
      obtain ⟨ih1, ih2⟩ := ih (rest true :: R) hrs
      refine ⟨fun h => s1.halts_of (ih1 (by simpa [front00] using h)), fun h => ?_⟩
      obtain ⟨u, v, rfl, hr⟩ := ih2 (by simpa [front00] using h)
      exact ⟨true :: u, v, rfl, s1.trans (by simpa using hr)⟩
    | false =>
      -- `B3`: mark the `0`
      have s1 := Reaches.atL_left machine (q := qB) (q' := qB) (a := pas false) (w := mark)
        rfl (rs.map pas ++ L) (blank 6 :: R)
      cases rs with
      | nil =>
        refine ⟨fun _ => s1.halts_of (halt_end L _ hL), fun h => absurd h (by simp [front00])⟩
      | cons r2 rs2 =>
        cases r2 with
        | true =>
          refine ⟨fun h => absurd h (by simp [front00]), fun _ => ⟨[], false :: true :: rs2, rfl, ?_⟩⟩
          -- `B4 C5 B0`: one `0` in front, restored; the hole fills
          have s2 := Reaches.atL_right machine (q := qB) (q' := qC) (a := pas true)
            (w := pas true) rfl (rs2.map pas ++ L) (mark :: blank 6 :: R)
          have s3 := Reaches.atR_right machine (q := qC) (q' := qB) (a := mark)
            (w := pas false) rfl (pas true :: (rs2.map pas ++ L)) (blank 6 :: R)
          have s4 := Reaches.atR_left machine (q := qB) (q' := qA) (a := blank 6)
            (w := rest true) rfl (pas false :: pas true :: (rs2.map pas ++ L)) R
          simpa using s1.trans (s2.trans (s3.trans s4))
        | false =>
          refine ⟨fun _ => ?_, fun h => absurd h (by simp [front00])⟩
          have s2 := Reaches.atL_left machine (q := qB) (q' := qB) (a := pas false)
            (w := mark) rfl (rs2.map pas ++ L) (mark :: blank 6 :: R)
          exact (s1.trans s2).halts_of (marks2 rs2 L _ hL)

/-- A round on a row whose pass ends in `B` (the row ends `0 1`). -/
theorem round_b (w : List Bool) (hf : fin .a w = .b) (L : List (Fin 6))
    (hL : L = [] ∨ L = [blank 6]) :
    Reaches machine (.running qA (Tape.atR L (w.map rest)))
      (.running qA (Tape.atR [blank 6] ((outs .a w ++ [true]).map rest))) := by
  have h1 := pass w .a L []
  rw [List.append_nil, hf] at h1
  refine h1.trans ?_
  refine (Reaches.atR_nil_left machine (q := q .b) (q' := qA) (w := rest true) rfl _).trans ?_
  simpa using home (outs .a w) L [rest true] hL

/-- A round on a row ending `1 1 1`: the pass ends in `C`, which reads the
    `0` before the new wall and goes home. -/
theorem round_c1 (w : List Bool) (hf : fin .a w = .c) (P : List Bool)
    (ho : (outs .a w).reverse = false :: P) (L : List (Fin 6)) (hL : L = [] ∨ L = [blank 6]) :
    Reaches machine (.running qA (Tape.atR L (w.map rest)))
      (.running qA (Tape.atR [blank 6] ((outs .a w ++ [true]).map rest))) := by
  have h1 := pass w .a L []
  rw [List.append_nil, hf, ho] at h1
  simp only [List.map_cons, List.cons_append] at h1
  refine h1.trans ?_
  refine (Reaches.atR_nil_left machine (q := q .c) (q' := qC) (w := pas true) rfl _).trans ?_
  refine (Reaches.atL_right machine (q := qC) (q' := qA) (a := pas false) (w := pas false)
    rfl _ _).trans ?_
  refine (Reaches.atR_left machine (q := qA) (q' := qA) (a := pas true) (w := rest true)
    rfl _ _).trans ?_
  have h3 := home (outs .a w) L [rest true] hL
  rw [ho] at h3
  simpa using h3

/-- A round on a row ending `0 1 1`: the hole's walk halts if `front00` of
    the new row (all but its wall, nearest first), and otherwise ends as in
    `R110F`. -/
theorem round_c0 (w : List Bool) (hf : fin .a w = .c) (P : List Bool)
    (ho : (outs .a w).reverse = true :: P) (hP : false ∈ P) (L : List (Fin 6))
    (hL : L = [] ∨ L = [blank 6]) :
    (front00 (true :: P) = true → Halts machine (.running qA (Tape.atR L (w.map rest)))) ∧
    (front00 (true :: P) = false →
      Reaches machine (.running qA (Tape.atR L (w.map rest)))
        (.running qA (Tape.atR [blank 6] ((outs .a w ++ [true]).map rest)))) := by
  have h1 : Reaches machine (.running qA (Tape.atR L (w.map rest)))
      (.running qB (Tape.atL (P.map pas ++ L) [blank 6, rest true])) := by
    have h := pass w .a L []
    rw [List.append_nil, hf, ho] at h
    simp only [List.map_cons, List.cons_append] at h
    refine h.trans ?_
    refine (Reaches.atR_nil_left machine (q := q .c) (q' := qC) (w := pas true) rfl _).trans ?_
    refine (Reaches.atL_right machine (q := qC) (q' := qA) (a := pas true) (w := mark)
      rfl _ _).trans ?_
    refine (Reaches.atR_left machine (q := qA) (q' := qA) (a := pas true) (w := rest true)
      rfl _ _).trans ?_
    exact Reaches.atL_left machine (q := qA) (q' := qB) (a := mark) (w := blank 6) rfl _ _
  obtain ⟨w1, w2⟩ := walk P L [rest true] hL hP
  refine ⟨fun h => h1.halts_of (w1 (by simpa [front00] using h)), fun h => ?_⟩
  obtain ⟨u, v, huv, hr⟩ := w2 (by simpa [front00] using h)
  have h3 := home v.reverse L ((u.reverse ++ [true]).map rest ++ [rest true]) hL
  rw [List.reverse_reverse] at h3
  have hw : outs .a w = v.reverse ++ u.reverse ++ [true] := by
    rw [← List.reverse_reverse (outs .a w), ho, huv]
    simp
  refine h1.trans (hr.trans ?_)
  rw [hw]
  simpa using h3

/-- How the machine stands at the start of a round on row `x`: `A` on the
    pad, nothing or one blank stored to the left, nothing past the wall. -/
def Rel (x : List Bool) (c : Config 3 6) : Prop :=
  Valid x ∧ ∃ L, (L = [] ∨ L = [blank 6]) ∧ c = .running qA (Tape.atR L ((false :: x).map rest))

/-- A round from row `x` to row `next x`, as the simulation needs it. -/
theorem step_round (x : List Bool) (hx : Valid x) (L : List (Fin 6))
    (h : Reaches machine (.running qA (Tape.atR L ((false :: x).map rest)))
      (.running qA (Tape.atR [blank 6] ((outs .a (false :: x) ++ [true]).map rest)))) :
    ∃ k, 0 < k ∧ Rel (next x) (iter (step machine) k
      (.running qA (Tape.atR L ((false :: x).map rest)))) := by
  obtain ⟨y, a, b, rfl⟩ := hx
  have hn := (D63.parts y a b).2.2
  rw [next_pad] at hn
  rw [← hn] at h
  obtain ⟨k, hk, hit⟩ := round_iter h (by simp) (by simp [length_next])
  exact ⟨k, hk, by rw [hit]; exact ⟨Valid.next ⟨y, a, b, rfl⟩, [blank 6], .inr rfl, rfl⟩⟩

/-- On a row with a wall, started with a pad: the machine halts iff some row
    satisfies `eventD`. -/
theorem halts_iff (x : List Bool) (hx : Valid x) :
    HaltsFrom machine qA (Tape.ofList ((false :: x).map rest)) ↔
      ∃ k, eventD (iter R110.next k x) = true := by
  unfold HaltsFrom
  rw [halts_iff_iter, tape_ofList]
  refine halts_iff_of_simulation R110.next (step machine) eventD Config.isHalted Rel
    (isHalted_step machine) ?_ ?_ ?_ ⟨hx, [], .inl rfl, rfl⟩
  · -- the event halts the round
    rintro x c ⟨⟨y, a, b, rfl⟩, L, hL, rfl⟩ he
    have he' : ends011 (y ++ [a, b, true]) = true ∧
        front00 (outs .a (false :: (y ++ [a, b, true]))).reverse = true := by
      simpa [eventD, D63.front_eq] using he
    obtain ⟨h011, hfr⟩ := he'
    rw [ends011_wall] at h011
    have ha : a = false := by cases a <;> simp_all
    have hb : b = true := by cases b <;> simp_all
    subst ha hb
    obtain ⟨hf, ho, -⟩ := D63.parts y false true
    generalize fin .a (false :: y) = s at hf ho
    simp only [PS.next_false, PS.a_next_true, PS.b_next_true, PS.b_out] at hf ho
    have hP : false ∈ (PS.a.out true :: s.out false :: (outs .a (false :: y)).reverse) := by
      have := D63.false_mem_outs (y ++ [false, true, true])
      rw [ho] at this
      simpa using this
    obtain ⟨c1, -⟩ := round_c0 _ hf _ ho hP L hL
    exact (halts_iff_iter machine _).mp (c1 (by rw [← ho]; exact hfr))
  · rintro x c ⟨-, L, -, rfl⟩ hc
    exact absurd hc (by simp [Config.isHalted])
  · -- a round without the event
    rintro x c ⟨hx, L, hL, rfl⟩ he
    refine step_round x hx L ?_
    obtain ⟨y, a, b, rfl⟩ := hx
    obtain ⟨hf, ho, -⟩ := D63.parts y a b
    cases b with
    | false =>
      have hf' : fin .a (false :: (y ++ [a, false, true])) = .b := by rw [hf]; simp
      exact round_b _ hf' L hL
    | true =>
      have hf' : fin .a (false :: (y ++ [a, true, true])) = .c := by
        rw [hf]; cases fin .a (false :: y) <;> cases a <;> rfl
      cases a with
      | true =>
        generalize fin .a (false :: y) = s at ho
        simp only [PS.next_true_true, PS.c_out, Bool.not_true] at ho
        exact round_c1 _ hf' _ ho L hL
      | false =>
        have hfr : front00 (outs .a (false :: (y ++ [false, true, true]))).reverse = false := by
          simpa [eventD, D63.front_eq, ends011_wall] using he
        generalize fin .a (false :: y) = s at ho
        simp only [PS.next_false, PS.a_next_true, PS.b_out] at ho
        have hP : false ∈ (PS.a.out true :: s.out false :: (outs .a (false :: y)).reverse) := by
          have := D63.false_mem_outs (y ++ [false, true, true])
          rw [ho] at this
          simpa using this
        exact (round_c0 _ hf' _ ho hP L hL).2 (by rw [← ho]; exact hfr)

/-- `R110D36` is a uniform standard UTM at `(3, 6)` if Rule 110 is universal
    from finite configurations with the halting event `eventD`. -/
def witness (h : Universal eventD) : UniformUTMWitness machine where
  startState := qA
  encodeTape M q t := Tape.ofList ((false :: h.encode M q t).map rest)
  correct M q t := (halts_iff _ (h.valid M q t)).trans (h.correct M q t)

end R110.D36

end Utmost
