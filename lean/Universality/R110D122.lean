import Universality.R110D63

/-!
# `R110D122`: Rule 110 at `(12, 2)`, halting when a `D` reaches the wall

`D122.machine`, the table

`1LK1RB_0RA1RE_1RA1RG_1RA0RF_1RA1RC_1RA1RD_1RH1RD_1LI1LJ_0LH1LI_---1LK_0LL1LK_0RB1LK`

(`R110D122`, `universality/rule110-ends.md` §1), halts on `R110D63`'s event
`R110.eventD`, so `Universal eventD` makes `(12, 2)` standard universal too.
With two symbols a cell is two tape cells, a marker `1` and then its value
(`code`). The row has the pad cell (`0`) on its left as in `R110D63`, and the
head starts on the pad's marker in `A`. Every marker is `1`, so `0 0` occurs
only left of the row.

- `B C D` are `R110F`'s pass on the values (`V`) and `A E F G` its states on
  the markers (`Mk`). `G` is `R110F`'s `C` entered from `B`, so it knows that
  the last three cells were `0 1 1`: `pass`.
- A pass that ends in `A`, `E` or `F` writes the new wall `1 1` past the end
  (`E0 = F0 = 1RA`, `A0 = 1LK`) and `K L` walk home over ones and single
  zeros, turning at `0 0` (`walk`, `home`): `round_n`.
- A pass that ends in `G` (the row ended `0 1 1`) writes the same new wall
  (`G0 = 1RH`, `H0 = 1LI`) and `I` walks left over the run of `1`s that ends
  the new row. At the first `0`, which is a value, `H1` skips its marker and
  `J` reads the value before it: a `0`, or the blank past the pad, halts; a
  `1` walks home (`walkI`, `round_c`).

So the machine halts in the round that starts on `x` iff `eventD x`
(`halts_iff`), and `witness` turns `Universal eventD` into a
`UniformUTMWitness` at `(12, 2)`.
-/

namespace Utmost

namespace R110.D122

open R110

/-- Standard-format TM (12, 2):
    `1LK1RB_0RA1RE_1RA1RG_1RA0RF_1RA1RC_1RA1RD_1RH1RD_1LI1LJ_0LH1LI_---1LK_0LL1LK_0RB1LK` -/
def machine : TM 12 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨10, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨4, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨6, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨5, by omega⟩
  | 4, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 4, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 5, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 5, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 6, 0 => .step ⟨1, by omega⟩ .R ⟨7, by omega⟩
  | 6, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 7, 0 => .step ⟨1, by omega⟩ .L ⟨8, by omega⟩
  | 7, 1 => .step ⟨1, by omega⟩ .L ⟨9, by omega⟩
  | 8, 0 => .step ⟨0, by omega⟩ .L ⟨7, by omega⟩
  | 8, 1 => .step ⟨1, by omega⟩ .L ⟨8, by omega⟩
  | 9, 0 => .halt
  | 9, 1 => .step ⟨1, by omega⟩ .L ⟨10, by omega⟩
  | 10, 0 => .step ⟨0, by omega⟩ .L ⟨11, by omega⟩
  | 10, 1 => .step ⟨1, by omega⟩ .L ⟨10, by omega⟩
  | 11, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 11, 1 => .step ⟨1, by omega⟩ .L ⟨10, by omega⟩
  | _, _ => .halt

/-! ## The code -/

/-- A cell value as a tape symbol. -/
def bit : Bool → Fin 2
  | false => ⟨0, by omega⟩
  | true => ⟨1, by omega⟩

/-- The marker. -/
abbrev one : Fin 2 := ⟨1, by omega⟩

@[simp] theorem bit_true : bit true = one := rfl

/-- A row on the tape: each cell is its marker `1`, then its value. -/
def code : List Bool → List (Fin 2)
  | [] => []
  | b :: w => one :: bit b :: code w

/-- The same cells read right to left: value, then marker. -/
def codeR : List Bool → List (Fin 2)
  | [] => []
  | b :: l => bit b :: one :: codeR l

theorem codeR_append (u v : List Bool) : codeR (u ++ v) = codeR u ++ codeR v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [codeR, ih]

theorem code_reverse (w : List Bool) : (code w).reverse = codeR w.reverse := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [code, ih, codeR_append, codeR]

theorem codeR_reverse (l : List Bool) : (codeR l).reverse = code l.reverse := by
  have h := code_reverse l.reverse
  rw [List.reverse_reverse] at h
  rw [← h, List.reverse_reverse]

theorem code_append (u v : List Bool) : code (u ++ v) = code u ++ code v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [code, ih]

theorem length_code (w : List Bool) : (code w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [code, ih]; omega

/-! ## The states -/

abbrev qA : Fin 12 := 0
abbrev qH : Fin 12 := 7
abbrev qI : Fin 12 := 8
abbrev qJ : Fin 12 := 9
abbrev qK : Fin 12 := 10
abbrev qL : Fin 12 := 11

/-- The pass's states on values: `V s` reads a value with `R110F`'s state `s`. -/
def V : PS → Fin 12
  | .a => 1
  | .b => 2
  | .c => 3

/-- The pass's states on markers, after `V s` has read `r`: `A` after a `0`,
    `E` after `0 1`, `G` after `0 1 1`, `F` after `1 1 1`. -/
def Mk : PS → Bool → Fin 12
  | _, false => 0
  | .a, true => 4
  | .b, true => 6
  | .c, true => 5

theorem hV (s : PS) (r : Bool) :
    machine.trans (V s) (bit r) = .step (bit (s.out r)) .R (Mk s r) := by
  cases s <;> cases r <;> rfl

theorem hM (s : PS) (r : Bool) :
    machine.trans (Mk s r) one = .step one .R (V (s.next r)) := by
  cases s <;> cases r <;> rfl

/-- The pair (state, last value) after a list: `Mk` of it is the pass's
    state on the next marker. -/
def pfin : PS × Bool → List Bool → PS × Bool
  | p, [] => p
  | (s, r), r' :: rs => pfin (s.next r, r') rs

theorem pfin_last (w : List Bool) (r' : Bool) : ∀ (s : PS) (r : Bool),
    pfin (s, r) (w ++ [r']) = (fin (s.next r) w, r') := by
  induction w with
  | nil => intro s r; rfl
  | cons b w ih => intro s r; simp [pfin, fin, ih]

/-! ## The phases -/

/-- The pass over the cells of `w`, from a marker. -/
theorem pass (w : List Bool) : ∀ (s : PS) (r : Bool) (L R : List (Fin 2)),
    Reaches machine (.running (Mk s r) (Tape.atR L (code w ++ R)))
      (.running (Mk (pfin (s, r) w).1 (pfin (s, r) w).2)
        (Tape.atR ((code (outs (s.next r) w)).reverse ++ L) R)) := by
  induction w with
  | nil => intro s r L R; exact Reaches.refl _ _
  | cons r' rs ih =>
    intro s r L R
    have s1 := Reaches.atR_right machine (hM s r) L (bit r' :: (code rs ++ R))
    have s2 := Reaches.atR_right machine (hV (s.next r) r') (one :: L) (code rs ++ R)
    have s3 := ih (s.next r) r' (bit ((s.next r).out r') :: one :: L) R
    refine (s1.trans (s2.trans s3)).trans (Reaches.of_eq ?_)
    simp [pfin, outs, code]

/-- The walk home over the cells of `v` (right to left), in `K`. -/
theorem walk (v : List Bool) : ∀ (L R : List (Fin 2)),
    Reaches machine (.running qK (Tape.atL (codeR v ++ L) R))
      (.running qK (Tape.atL L ((codeR v).reverse ++ R))) := by
  induction v with
  | nil => intro L R; exact Reaches.refl _ _
  | cons b v ih =>
    intro L R
    have s2 : Reaches machine (.running qK (Tape.atL (bit b :: one :: (codeR v ++ L)) R))
        (.running qK (Tape.atL (codeR v ++ L) (one :: bit b :: R))) := by
      cases b
      · exact (Reaches.atL_left machine (q' := qL) (w := bit false) rfl _ _).trans
          (Reaches.atL_left machine (q := qL) (q' := qK) (w := one) rfl _ _)
      · exact (Reaches.atL_left machine (q' := qK) (w := bit true) rfl _ _).trans
          (Reaches.atL_left machine (q := qK) (q' := qK) (w := one) rfl _ _)
    refine (s2.trans (ih L (one :: bit b :: R))).trans (Reaches.of_eq ?_)
    simp [codeR]

/-- The turn at the left end: `K` meets `0 0` and the next pass starts on the
    pad's marker in `A`, with two blanks stored to the left. -/
theorem home (L R : List (Fin 2)) (hL : L = [] ∨ L = [blank 2, blank 2]) :
    Reaches machine (.running qK (Tape.atL L R))
      (.running qA (Tape.atR [blank 2, blank 2] R)) := by
  rcases hL with rfl | rfl
  · have e : Tape.atL ([] : List (Fin 2)) R = Tape.atL [blank 2] R := rfl
    rw [e]
    refine (Reaches.atL_left machine (q' := qL) (w := blank 2) rfl _ _).trans ?_
    have e2 : Tape.atL ([] : List (Fin 2)) (blank 2 :: R) = Tape.atL [blank 2] (blank 2 :: R) := rfl
    rw [e2]
    refine (Reaches.atL_right machine (q := qL) (q' := V .a) (w := blank 2) rfl _ _).trans ?_
    exact Reaches.atR_right machine (q := V .a) (q' := qA) (w := blank 2) rfl _ _
  · refine (Reaches.atL_left machine (q' := qL) (w := blank 2) rfl _ _).trans ?_
    refine (Reaches.atL_right machine (q := qL) (q' := V .a) (w := blank 2) rfl _ _).trans ?_
    exact Reaches.atR_right machine (q := V .a) (q' := qA) (w := blank 2) rfl _ _

/-- `J` on a `0`, or on the blank past the stored cells, halts. -/
theorem haltJ (L R : List (Fin 2)) (hL : L = [] ∨ ∃ L', L = blank 2 :: L') :
    Halts machine (.running qJ (Tape.atL L R)) := by
  rcases hL with rfl | ⟨L', rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨1, rfl⟩

/-- `I` walking left over the values `l` (nearest first) of the new row: if
    `front00 l` it halts; otherwise it hands over to `K` past the `1` after
    the first `0`, with the tape as it was. -/
theorem walkI (l : List Bool) (L R : List (Fin 2)) (hL : L = [] ∨ L = [blank 2, blank 2])
    (hl : false ∈ l) :
    (front00 l = true → Halts machine (.running qI (Tape.atL (codeR l ++ L) R))) ∧
    (front00 l = false → ∃ u v, l = u ++ v ∧
      Reaches machine (.running qI (Tape.atL (codeR l ++ L) R))
        (.running qK (Tape.atL (codeR v ++ L) ((codeR u).reverse ++ R)))) := by
  induction l generalizing R with
  | nil => simp at hl
  | cons r rs ih =>
    cases r with
    | true =>
      have hrs : false ∈ rs := by simpa using hl
      have s1 : Reaches machine (.running qI (Tape.atL (codeR (true :: rs) ++ L) R))
          (.running qI (Tape.atL (codeR rs ++ L) (one :: one :: R))) :=
        (Reaches.atL_left machine (q := qI) (q' := qI) (w := one) rfl _ _).trans
          (Reaches.atL_left machine (q := qI) (q' := qI) (w := one) rfl _ _)
      obtain ⟨ih1, ih2⟩ := ih (one :: one :: R) hrs
      refine ⟨fun h => s1.halts_of (ih1 (by simpa [front00] using h)), fun h => ?_⟩
      obtain ⟨u, v, rfl, hr⟩ := ih2 (by simpa [front00] using h)
      exact ⟨true :: u, v, rfl, s1.trans (by simpa [codeR, bit] using hr)⟩
    | false =>
      have s1 : ∀ t : List (Fin 2),
          Reaches machine (.running qI (Tape.atL (bit false :: one :: t) R))
            (.running qJ (Tape.atL t (one :: bit false :: R))) := fun t =>
        (Reaches.atL_left machine (q := qI) (q' := qH) (w := bit false) rfl _ _).trans
          (Reaches.atL_left machine (q := qH) (q' := qJ) (w := one) rfl _ _)
      cases rs with
      | nil =>
        refine ⟨fun _ => (s1 L).halts_of (haltJ L _ ?_), fun h => absurd h (by simp [front00])⟩
        rcases hL with rfl | rfl
        · exact .inl rfl
        · exact .inr ⟨_, rfl⟩
      | cons r2 rs2 =>
        cases r2 with
        | false =>
          refine ⟨fun _ => (s1 _).halts_of (haltJ _ _ (.inr ⟨_, rfl⟩)),
            fun h => absurd h (by simp [front00])⟩
        | true =>
          refine ⟨fun h => absurd h (by simp [front00]), fun _ => ⟨[false, true], rs2, rfl, ?_⟩⟩
          have s2 := (Reaches.atL_left machine (q := qJ) (q' := qK) (a := one) (w := one) rfl
            (one :: (codeR rs2 ++ L)) (one :: bit false :: R)).trans
            (Reaches.atL_left machine (q := qK) (q' := qK) (a := one) (w := one) rfl
              (codeR rs2 ++ L) (one :: one :: bit false :: R))
          simpa [codeR, bit] using (s1 _).trans s2

/-! ## Rounds -/

/-- The pass over a padded row with a wall, and where it ends. -/
theorem pass_row (y : List Bool) (a b : Bool) (L : List (Fin 2)) :
    Reaches machine (.running qA (Tape.atR L (code (false :: (y ++ [a, b, true])))))
      (.running (Mk (fin .a (false :: (y ++ [a, b]))) true)
        (Tape.atR ((code (outs .a (false :: (y ++ [a, b, true])))).reverse ++ L) [])) := by
  have h := pass (false :: (y ++ [a, b, true])) .a false L []
  have hp : pfin (PS.a, false) (false :: (y ++ [a, b, true])) =
      (fin .a (false :: (y ++ [a, b])), true) := by
    have e : false :: (y ++ [a, b, true]) = (false :: (y ++ [a, b])) ++ [true] := by simp
    rw [e, pfin_last]
    rfl
  rw [hp] at h
  simpa [Mk] using h

/-- After the new wall is written: `K` on its marker walks home, and the next
    pass starts on the new row. -/
theorem finish (z : List Bool) (L : List (Fin 2)) (hL : L = [] ∨ L = [blank 2, blank 2]) :
    Reaches machine (.running qK (Tape.atL (one :: ((code z).reverse ++ L)) [one]))
      (.running qA (Tape.atR [blank 2, blank 2] (code (z ++ [true])))) := by
  refine (Reaches.atL_left machine (q := qK) (q' := qK) (w := one) rfl _ _).trans ?_
  rw [code_reverse]
  refine (walk z.reverse L [one, one]).trans ?_
  rw [codeR_reverse, List.reverse_reverse]
  have e : code z ++ [one, one] = code (z ++ [true]) := by rw [code_append]; rfl
  rw [e]
  exact home _ _ hL

/-- What a pass that ends in `A`, `E` or `F` does at the right end. -/
theorem turn_n (s : PS) (hs : s ≠ .b) (Lw : List (Fin 2)) :
    Reaches machine (.running (Mk s true) (Tape.atR Lw []))
      (.running qK (Tape.atL (one :: Lw) [one])) := by
  have e : Tape.atR Lw ([] : List (Fin 2)) = Tape.atR Lw [blank 2] := rfl
  rw [e]
  have h1 : machine.trans (Mk s true) (blank 2) = .step one .R qA := by
    cases s
    · rfl
    · exact absurd rfl hs
    · rfl
  refine (Reaches.atR_right machine h1 _ _).trans ?_
  exact Reaches.atR_nil_left machine (q := qA) (q' := qK) (w := one) rfl _

/-- What a pass that ends in `G` does at the right end. -/
theorem turn_c (Lw : List (Fin 2)) :
    Reaches machine (.running (Mk .b true) (Tape.atR Lw []))
      (.running qI (Tape.atL Lw [one, one])) := by
  have e : Tape.atR Lw ([] : List (Fin 2)) = Tape.atR Lw [blank 2] := rfl
  rw [e]
  refine (Reaches.atR_right machine (q := Mk .b true) (q' := qH) (w := one) rfl _ _).trans ?_
  refine (Reaches.atR_nil_left machine (q := qH) (q' := qI) (w := one) rfl _).trans ?_
  exact Reaches.atL_left machine (q := qI) (q' := qI) (w := one) rfl _ _

theorem false_mem_outs (x : List Bool) : false ∈ (outs .a (false :: x)).reverse := by
  simp [outs]

/-- What `eventD` reads, as `I` sees it: the new row's values but its wall,
    nearest first, ending with the pad. -/
theorem front_eq (x : List Bool) (hx : Valid x) :
    front00 ((next x).reverse ++ [false]) = front00 (outs .a (false :: x)).reverse := by
  obtain ⟨y, a, b, rfl⟩ := hx
  have h : next (false :: (y ++ [a, b, true])) = outs .a (false :: (y ++ [a, b, true])) ++ [true] := by
    rw [next_eq]
    have e : false :: (y ++ [a, b, true]) = (false :: y) ++ [a, b, true] := rfl
    rw [e, fin_wall]
  rw [next_pad] at h
  have h2 : (next (y ++ [a, b, true])).reverse ++ [false] =
      (false :: next (y ++ [a, b, true])).reverse := by simp
  rw [h2, h]
  simp [front00]

theorem next_padded (x : List Bool) (hx : Valid x) :
    outs .a (false :: x) ++ [true] = false :: next x := by
  obtain ⟨y, a, b, rfl⟩ := hx
  rw [← next_pad, next_eq]
  have e : false :: (y ++ [a, b, true]) = (false :: y) ++ [a, b, true] := rfl
  rw [e, fin_wall]

/-- How the machine stands at the start of a round on row `x`: `A` on the
    pad's marker, nothing or two blanks stored to the left, nothing to the
    right of the row. -/
def Rel (x : List Bool) (c : Config 12 2) : Prop :=
  Valid x ∧ ∃ L, (L = [] ∨ L = [blank 2, blank 2]) ∧
    c = .running qA (Tape.atR L (code (false :: x)))

/-- A round lengthens the tape by one cell pair, so it is at least one step. -/
theorem round_pos (x : List Bool) (L L' : List (Fin 2))
    (h : Reaches machine (.running qA (Tape.atR L (code (false :: x))))
      (.running qA (Tape.atR L' (code (false :: next x))))) :
    ∃ k, 0 < k ∧ iter (step machine) k (.running qA (Tape.atR L (code (false :: x)))) =
      .running qA (Tape.atR L' (code (false :: next x))) := by
  refine Reaches.iter_pos_of_ne h ?_
  intro he
  injection he with _ ht
  have hr := congrArg (fun t => t.right.length) ht
  simp [Tape.atR, code, length_code, length_next] at hr
  omega

/-- The round on `x` when the event does not hold: it ends on `next x`. -/
theorem round (x : List Bool) (hx : Valid x) (he : eventD x = false) (L : List (Fin 2))
    (hL : L = [] ∨ L = [blank 2, blank 2]) :
    Reaches machine (.running qA (Tape.atR L (code (false :: x))))
      (.running qA (Tape.atR [blank 2, blank 2] (code (false :: next x)))) := by
  have hn := next_padded x hx
  obtain ⟨y, a, b, rfl⟩ := hx
  have hp := pass_row y a b L
  rw [← hn]
  by_cases hab : a = false ∧ b = true
  · obtain ⟨rfl, rfl⟩ := hab
    have hs : fin .a (false :: (y ++ [false, true])) = .b := by
      have e : false :: (y ++ [false, true]) = (false :: y) ++ [false, true] := rfl
      rw [e, fin_append]; rfl
    rw [hs] at hp
    have hfr : front00 (outs .a (false :: (y ++ [false, true, true]))).reverse = false := by
      have := he
      simp only [eventD, ends011_wall, Bool.not_false, Bool.true_and] at this
      rwa [front_eq _ ⟨y, false, true, rfl⟩] at this
    refine (hp.trans (turn_c _)).trans ?_
    rw [code_reverse]
    obtain ⟨-, w2⟩ := walkI _ L [one, one] hL (false_mem_outs _)
    obtain ⟨u, v, huv, hr⟩ := w2 hfr
    refine hr.trans ((walk v L _).trans ?_)
    have e : (codeR v).reverse ++ ((codeR u).reverse ++ [one, one]) =
        code (outs .a (false :: (y ++ [false, true, true])) ++ [true]) := by
      rw [← List.append_assoc, ← List.reverse_append, ← codeR_append, ← huv, codeR_reverse,
        List.reverse_reverse, code_append]
      rfl
    rw [e]
    exact home _ _ hL
  · have hs : fin .a (false :: (y ++ [a, b])) ≠ .b := by
      have e : false :: (y ++ [a, b]) = (false :: y) ++ [a, b] := rfl
      rw [e, fin_append]
      generalize fin .a (false :: y) = t
      cases a <;> cases b <;> cases t <;> simp_all [fin]
    refine (hp.trans (turn_n _ hs _)).trans ?_
    exact finish _ L hL

/-- The round on `x` when the event holds: it halts. -/
theorem round_halt (x : List Bool) (hx : Valid x) (he : eventD x = true) (L : List (Fin 2))
    (hL : L = [] ∨ L = [blank 2, blank 2]) :
    Halts machine (.running qA (Tape.atR L (code (false :: x)))) := by
  have hfr' := he
  simp only [eventD, Bool.and_eq_true] at hfr'
  obtain ⟨h011, hfr⟩ := hfr'
  rw [front_eq x hx] at hfr
  obtain ⟨y, a, b, rfl⟩ := hx
  rw [ends011_wall] at h011
  have ha : a = false := by cases a <;> simp_all
  have hb : b = true := by cases b <;> simp_all
  subst ha hb
  have hp := pass_row y false true L
  have hs : fin .a (false :: (y ++ [false, true])) = .b := by
    have e : false :: (y ++ [false, true]) = (false :: y) ++ [false, true] := rfl
    rw [e, fin_append]; rfl
  rw [hs] at hp
  refine (hp.trans (turn_c _)).halts_of ?_
  rw [code_reverse]
  exact (walkI _ L [one, one] hL (false_mem_outs _)).1 hfr

/-- On a row with a wall, started with a pad: the machine halts iff some row
    satisfies `eventD`. -/
theorem halts_iff (x : List Bool) (hx : Valid x) :
    HaltsFrom machine qA (Tape.ofList (code (false :: x))) ↔
      ∃ k, eventD (iter R110.next k x) = true := by
  unfold HaltsFrom
  rw [halts_iff_iter, tape_ofList]
  refine halts_iff_of_simulation R110.next (step machine) eventD Config.isHalted Rel
    (isHalted_step machine) ?_ ?_ ?_ ⟨hx, [], .inl rfl, rfl⟩
  · rintro x c ⟨hx, L, hL, rfl⟩ he
    exact (halts_iff_iter machine _).mp (round_halt x hx he L hL)
  · rintro x c ⟨-, L, -, rfl⟩ hc
    exact absurd hc (by simp [Config.isHalted])
  · rintro x c ⟨hx, L, hL, rfl⟩ he
    obtain ⟨k, hk, hit⟩ := round_pos x L _ (round x hx he L hL)
    exact ⟨k, hk, by rw [hit]; exact ⟨hx.next, _, .inr rfl, rfl⟩⟩

/-- `R110D122` is a uniform standard UTM at `(12, 2)` if Rule 110 is universal
    from finite configurations with the halting event `eventD`. -/
def witness (h : Universal eventD) : UniformUTMWitness machine where
  startState := qA
  encodeTape M q t := Tape.ofList (code (false :: h.encode M q t))
  correct M q t := (halts_iff _ (h.valid M q t)).trans (h.correct M q t)

end R110.D122

end Utmost
