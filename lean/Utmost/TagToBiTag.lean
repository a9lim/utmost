import Utmost.BiTag
import Utmost.CockeMinsky

/-!
# From 2-tag systems, and from binary Turing machines, to bi-tag systems

Neary and Woods reach bi-tag systems from Turing machines through clockwise
Turing machines (2009, Lemmas 2.1 and 2.2), a route chosen for its polynomial
slowdown. Only halting equivalence and computability matter here, so this file
takes the shorter one: a 2-tag system is simulated by a bi-tag system
directly, and `Utmost/CockeMinsky.lean` already reduces binary Turing machines
to 2-tag systems.

## The translation

Read a bi-tag system as a machine with a queue (`BiTag.Steps.ctl`): the
control symbol takes the data symbol at the front and puts one or two at the
back. A 2-tag step takes two symbols from the front of its word and puts a
production at the back, so two queue steps do one tag step, as long as the
production has at most four symbols. A queue step cannot put nothing, so a
short production is filled out with a junk data symbol that every later
reading skips.

Over a tag alphabet `σ` the data symbols are `Option σ`, `none` being the
junk, and the control symbols are `Ctl σ`:

    read      take the first symbol x of the tag word:
                x halting          put x, go to halt
                x → p              put the first two symbols of p, go to drop x
    drop x    take the second symbol and put the rest of p (or junk), go to read
    halt      the halting symbol

Both `read` and `drop x` put a junk symbol back when they take one. The word
`read :: u` stands for the tag word `live u`, which is `u` without its junk.

## Results

- `halts_word_iff`: over the structured alphabets, for a 2-tag system whose
  productions have at most four symbols and a word whose run never gets
  shorter than two symbols, the bi-tag system halts exactly when the tag
  system does.
- `biTagSystem`, `biTagWord`, `halts_biTagSystem_iff`, `normal_biTagSystem`:
  the same from `TwoTag (Fin k)` to `BiTag (Fin (k + 1)) (Fin (k + 2))`, with
  the junk as the last data symbol and `halt` as the last control symbol, and
  the image in `BiTag.Normal`.
- `machineSystem`, `machineWord`, `halts_machineSystem_iff`,
  `normal_machineSystem`: composed with Cocke–Minsky, from a binary Turing
  machine, a start state and a tape.

The junk is why the run must never get short: a bi-tag word cannot shrink, so
the system cannot see that only junk is left and would skip it for ever.
`TwoTag.Normal` gives that hypothesis, and Cocke–Minsky words satisfy it.
-/

namespace Utmost

namespace TagToBiTag

/-- The control symbols of the bi-tag system of a 2-tag system over `σ`. -/
inductive Ctl (σ : Type) where
  | read
  | drop (x : σ)
  | halt
  deriving DecidableEq, Repr

variable {σ : Type}

/-- The production that puts the first two symbols of `p`, or junk if `p` is
    empty, and goes to the control symbol `m`. -/
def print (p : List σ) (m : Ctl σ) : BiTag.Prod (Option σ) (Ctl σ) :=
  match p with
  | [] => .one none m
  | [c] => .one (some c) m
  | c :: d :: _ => .two (some c) (some d) m

/-- The productions of `read`. -/
def onRead (S : TwoTag σ) : Option σ → BiTag.Prod (Option σ) (Ctl σ)
  | none => .one none .read
  | some x =>
    match S.prod x with
    | none => .one (some x) .halt
    | some p => print p (.drop x)

/-- The productions of `drop x`. -/
def onDrop (S : TwoTag σ) (x : σ) : Option σ → BiTag.Prod (Option σ) (Ctl σ)
  | none => .one none (.drop x)
  | some _ => print ((S.out x).drop 2) .read

/-- The bi-tag system of a 2-tag system, over the structured alphabets. -/
def system (S : TwoTag σ) : BiTag (Option σ) (Ctl σ) where
  prod
    | .read => some (onRead S)
    | .drop x => some (onDrop S x)
    | .halt => none

/-- A control symbol as a symbol of a bi-tag word. -/
abbrev ctl (c : Ctl σ) : BiTag.Sym (Option σ) (Ctl σ) := .e c

/-- Data symbols as symbols of a bi-tag word. -/
abbrev dat (u : List (Option σ)) : List (BiTag.Sym (Option σ) (Ctl σ)) := u.map .a

/-- The tag word a list of data symbols stands for: the list without its junk. -/
def live (u : List (Option σ)) : List σ := u.filterMap id

/-- The bi-tag word of a tag word. -/
def word (w : List σ) : List (BiTag.Sym (Option σ) (Ctl σ)) := ctl .read :: dat (w.map some)

@[simp] theorem live_nil : live ([] : List (Option σ)) = [] := rfl

@[simp] theorem live_none (u : List (Option σ)) : live (none :: u) = live u := rfl

@[simp] theorem live_some (x : σ) (u : List (Option σ)) : live (some x :: u) = x :: live u := rfl

@[simp] theorem live_append (u v : List (Option σ)) : live (u ++ v) = live u ++ live v := by
  simp [live]

@[simp] theorem live_map_some (w : List σ) : live (w.map some) = w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [ih]

@[simp] theorem print_next (p : List σ) (m : Ctl σ) : (print p m).next = m := by
  match p with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

@[simp] theorem live_print_data (p : List σ) (m : Ctl σ) : live (print p m).data = p.take 2 := by
  match p with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- A word of at most four symbols is its first two followed by its next two. -/
theorem take_two_append (p : List σ) (h : p.length ≤ 4) :
    p.take 2 ++ (p.drop 2).take 2 = p := by
  match p, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _, h => simp at h

/-! ## The three phases -/

section Phases

variable (S : TwoTag σ)

/-- `read` skips junk until the first symbol of the tag word, puts the first
    two symbols of its production and goes to `drop`. -/
theorem steps_read {x : σ} {p : List σ} (hx : S.prod x = some p) :
    ∀ (u acc : List (Option σ)) (w : List σ), live u = x :: w →
      ∃ u', (system S).Steps (ctl .read :: dat (u ++ acc)) (ctl (.drop x) :: dat u') ∧
        live u' = w ++ live acc ++ p.take 2 := by
  intro u
  induction u with
  | nil => intro acc w h; exact absurd h (by simp)
  | cons o u ih =>
    intro acc w h
    cases o with
    | none =>
      obtain ⟨u', hs, hl⟩ := ih (acc ++ [none]) w (by simpa using h)
      refine ⟨u', BiTag.Steps.trans ?_ hs, by simpa using hl⟩
      have := BiTag.Steps.ctl (system S) (j := .read) rfl none (u ++ acc)
      simpa [onRead, BiTag.Prod.data, BiTag.Prod.next] using this
    | some y =>
      simp only [live_some, List.cons.injEq] at h
      obtain ⟨rfl, hw⟩ := h
      refine ⟨u ++ acc ++ (print p (.drop y)).data, ?_, by simp [hw]⟩
      have := BiTag.Steps.ctl (system S) (j := .read) rfl (some y) (u ++ acc)
      simpa [onRead, hx] using this

/-- `read` skips junk until the first symbol of the tag word and, if that is a
    halting symbol, goes to `halt`. -/
theorem steps_read_halt {x : σ} (hx : S.prod x = none) :
    ∀ (u acc : List (Option σ)) (w : List σ), live u = x :: w →
      ∃ u', (system S).Steps (ctl .read :: dat (u ++ acc)) (ctl .halt :: dat u') := by
  intro u
  induction u with
  | nil => intro acc w h; exact absurd h (by simp)
  | cons o u ih =>
    intro acc w h
    cases o with
    | none =>
      obtain ⟨u', hs⟩ := ih (acc ++ [none]) w (by simpa using h)
      refine ⟨u', BiTag.Steps.trans ?_ hs⟩
      have := BiTag.Steps.ctl (system S) (j := .read) rfl none (u ++ acc)
      simpa [onRead, BiTag.Prod.data, BiTag.Prod.next] using this
    | some y =>
      simp only [live_some, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      refine ⟨u ++ acc ++ [some y], ?_⟩
      have := BiTag.Steps.ctl (system S) (j := .read) rfl (some y) (u ++ acc)
      simpa [onRead, hx, BiTag.Prod.data, BiTag.Prod.next] using this

/-- `drop x` skips junk until the second symbol of the tag word, puts the rest
    of the production of `x` in its place and goes back to `read`. -/
theorem steps_drop (x : σ) :
    ∀ (u acc : List (Option σ)) (y : σ) (w : List σ), live u = y :: w →
      ∃ u', (system S).Steps (ctl (.drop x) :: dat (u ++ acc)) (ctl .read :: dat u') ∧
        live u' = w ++ live acc ++ ((S.out x).drop 2).take 2 := by
  intro u
  induction u with
  | nil => intro acc y w h; exact absurd h (by simp)
  | cons o u ih =>
    intro acc y w h
    cases o with
    | none =>
      obtain ⟨u', hs, hl⟩ := ih (acc ++ [none]) y w (by simpa using h)
      refine ⟨u', BiTag.Steps.trans ?_ hs, by simpa using hl⟩
      have := BiTag.Steps.ctl (system S) (j := .drop x) rfl none (u ++ acc)
      simpa [onDrop, BiTag.Prod.data, BiTag.Prod.next] using this
    | some z =>
      simp only [live_some, List.cons.injEq] at h
      obtain ⟨rfl, hw⟩ := h
      refine ⟨u ++ acc ++ (print ((S.out x).drop 2) .read).data, ?_, by simp [hw]⟩
      have := BiTag.Steps.ctl (system S) (j := .drop x) rfl (some z) (u ++ acc)
      simpa [onDrop] using this

end Phases

/-! ## The simulation -/

/-- One tag step is matched by at least one step of the bi-tag system, between
    words that stand for the two tag words. -/
theorem steps_tag_step (S : TwoTag σ) {x y : σ} {rest p : List σ} (hx : S.prod x = some p)
    (hp : p.length ≤ 4) (u : List (Option σ)) (hu : live u = x :: y :: rest) :
    ∃ u', (system S).Steps (ctl .read :: dat u) (ctl .read :: dat u') ∧ live u' = rest ++ p := by
  obtain ⟨u₁, h₁, l₁⟩ := steps_read S hx u [] (y :: rest) hu
  obtain ⟨u₂, h₂, l₂⟩ := steps_drop S x u₁ [] y (rest ++ p.take 2) (by simpa using l₁)
  rw [List.append_nil] at h₁ h₂
  refine ⟨u₂, h₁.trans h₂, ?_⟩
  have ho : S.out x = p := by simp [TwoTag.out, hx]
  rw [l₂, ho]
  simp [take_two_append p hp]

/-- The relation the simulation keeps: the bi-tag word is `read` followed by
    data symbols that stand for the tag word, and the run of the tag word
    never gets short. -/
def Related (S : TwoTag σ) (w : List σ) (b : List (BiTag.Sym (Option σ) (Ctl σ))) : Prop :=
  S.NeverShort w ∧ ∃ u, b = ctl .read :: dat u ∧ live u = w

theorem neverShort_step {S : TwoTag σ} {w : List σ} (h : S.NeverShort w) :
    S.NeverShort (S.step w) := fun k => h (k + 1)

/-- The bi-tag system of `S` halts on the word of `w` exactly when `S` halts
    on `w`, provided no production of `S` has more than four symbols and the
    run from `w` never gets shorter than two symbols. -/
theorem halts_word_iff (S : TwoTag σ) (w : List σ)
    (hshort : ∀ x p, S.prod x = some p → p.length ≤ 4) (hns : S.NeverShort w) :
    (system S).Halts (word w) ↔ S.Halts w := by
  rw [BiTag.halts_iff_iter, TwoTag.halts_iff_iter]
  refine halts_iff_of_simulation S.step (system S).step S.isHalted (system S).isHalted
    (Related S) (BiTag.isHalted_step _) ?_ ?_ ?_ (a := w) ⟨hns, w.map some, rfl, by simp⟩
  · rintro a b ⟨hn, u, rfl, hu⟩ ha
    have h2 : 2 ≤ a.length := hn 0
    match a, h2, ha, hu with
    | x :: y :: rest, _, ha, hu =>
      have hx : S.prod x = none := by simpa [TwoTag.isHalted] using ha
      obtain ⟨u', hs⟩ := steps_read_halt S hx u [] (y :: rest) hu
      rw [List.append_nil] at hs
      obtain ⟨k, _, hk⟩ := hs.iter
      exact ⟨k, by rw [hk]; rfl⟩
  · rintro a b ⟨_, u, rfl, _⟩ hb
    exact absurd hb (by simp [BiTag.isHalted, system])
  · rintro a b ⟨hn, u, rfl, hu⟩ ha
    have h2 : 2 ≤ a.length := hn 0
    match a, h2, ha, hu, hn with
    | x :: y :: rest, _, ha, hu, hn =>
      cases hx : S.prod x with
      | none => simp [TwoTag.isHalted, hx] at ha
      | some p =>
        obtain ⟨u', hs, hl⟩ := steps_tag_step S hx (hshort x p hx) u hu
        obtain ⟨k, hk, hrun⟩ := hs.iter
        refine ⟨k, hk, neverShort_step hn, u', hrun, ?_⟩
        simp [TwoTag.step, hx, hl]

/-! ## The alphabets as `Fin`

Data symbols: the tag symbol `x` is `x`, and the junk is the last, `k`.
Control symbols: `read` is `0`, `drop x` is `x + 1`, and `halt` is the last,
`k + 1`. -/

section Fin

variable {k : Nat}

def dataToFin : Option (Fin k) → Fin (k + 1)
  | some x => ⟨x.val, by omega⟩
  | none => ⟨k, by omega⟩

def dataOfFin (i : Fin (k + 1)) : Option (Fin k) :=
  if h : i.val < k then some ⟨i.val, h⟩ else none

def Ctl.toFin : Ctl (Fin k) → Fin (k + 2)
  | .read => ⟨0, by omega⟩
  | .drop x => ⟨x.val + 1, by omega⟩
  | .halt => ⟨k + 1, by omega⟩

def Ctl.ofFin (j : Fin (k + 2)) : Ctl (Fin k) :=
  if h0 : j.val = 0 then .read
  else if h : j.val < k + 1 then .drop ⟨j.val - 1, by omega⟩
  else .halt

theorem dataOfFin_toFin (o : Option (Fin k)) : dataOfFin (dataToFin o) = o := by
  cases o with
  | none => simp [dataOfFin, dataToFin]
  | some x => simp [dataOfFin, dataToFin]

theorem Ctl.ofFin_toFin (c : Ctl (Fin k)) : Ctl.ofFin c.toFin = c := by
  cases c with
  | read => simp [Ctl.ofFin, Ctl.toFin]
  | drop x => simp [Ctl.ofFin, Ctl.toFin]
  | halt => simp [Ctl.ofFin, Ctl.toFin]

theorem Ctl.ofFin_eq_halt (j : Fin (k + 2)) : Ctl.ofFin j = .halt ↔ j.val + 1 = k + 2 := by
  unfold Ctl.ofFin
  split
  · simp; omega
  · split
    · simp; omega
    · simp; omega

/-- The bi-tag system of a 2-tag system over `Fin k`. -/
def biTagSystem (S : TwoTag (Fin k)) : BiTag (Fin (k + 1)) (Fin (k + 2)) :=
  (system S).relabel dataToFin dataOfFin Ctl.toFin Ctl.ofFin

/-- The bi-tag start word for the tag word `w`: `read`, then `w`. -/
def biTagWord (w : List (Fin k)) : List (BiTag.Sym (Fin (k + 1)) (Fin (k + 2))) :=
  (word w).map (BiTag.Sym.map dataToFin Ctl.toFin)

/-- The bi-tag system of `S` halts on the start word of `w` exactly when `S`
    halts on `w`, for a system with productions of at most four symbols and a
    run that never gets short. -/
theorem halts_biTagSystem_iff (S : TwoTag (Fin k)) (w : List (Fin k))
    (hshort : ∀ x p, S.prod x = some p → p.length ≤ 4) (hns : S.NeverShort w) :
    (biTagSystem S).Halts (biTagWord w) ↔ S.Halts w :=
  (BiTag.halts_relabel _ _ _ _ _ dataOfFin_toFin Ctl.ofFin_toFin _).trans
    (halts_word_iff S w hshort hns)

/-- The translation lands in the normal form. -/
theorem normal_biTagSystem (S : TwoTag (Fin k)) (w : List (Fin k)) (hns : S.NeverShort w) :
    (biTagSystem S).Normal (biTagWord w) where
  halt_iff j := by
    show ((system S).prod (Ctl.ofFin j)).map _ = none ↔ _
    rw [Option.map_eq_none_iff, ← Ctl.ofFin_eq_halt]
    cases Ctl.ofFin j <;> simp [system]
  two_le_ctl := by omega
  config := BiTag.IsConfig.map _ _ ⟨[], .read, w.map some, rfl⟩
  three_le := by
    have : 2 ≤ w.length := hns 0
    simp [biTagWord, word]
    omega

end Fin

/-! ## From binary Turing machines -/

section Machine

variable {m : Nat}

/-- No production of a Cocke–Minsky system has more than four symbols. -/
theorem length_out_le (M : TM m 2) (a : CockeMinsky.Sym m) : (CockeMinsky.out M a).length ≤ 4 := by
  cases a with
  | H => simp [CockeMinsky.out]
  | x => simp [CockeMinsky.out]
  | mk r q s =>
    cases htr : M.trans q s with
    | halt => simp [CockeMinsky.out, htr]
    | step w d q' =>
      have := w.isLt
      cases d <;> cases r <;> simp [CockeMinsky.out, htr] <;> omega

theorem length_tagSystem_prod_le (M : TM m 2) (x : Fin (CockeMinsky.alphabet m))
    (p : List (Fin (CockeMinsky.alphabet m))) (h : (CockeMinsky.tagSystem M).prod x = some p) :
    p.length ≤ 4 := by
  have h' : ((CockeMinsky.system M).prod (CockeMinsky.Sym.ofFin x)).map
      (List.map CockeMinsky.Sym.toFin) = some p := h
  cases ha : CockeMinsky.Sym.ofFin x with
  | H => rw [ha] at h'; exact absurd h' (by simp [CockeMinsky.system])
  | x =>
    rw [ha] at h'
    simp [CockeMinsky.system, CockeMinsky.out] at h'
    rw [← h']
    simp
  | mk r q s =>
    rw [ha] at h'
    have hle := length_out_le M (.mk r q s)
    simp [CockeMinsky.system] at h'
    rw [← h']
    simpa using hle

/-- The bi-tag system of a binary Turing machine: the bi-tag system of its
    Cocke–Minsky 2-tag system. It has `3 + 44 m` data symbols and `4 + 44 m`
    control symbols. -/
def machineSystem (M : TM m 2) :
    BiTag (Fin (CockeMinsky.alphabet m + 1)) (Fin (CockeMinsky.alphabet m + 2)) :=
  biTagSystem (CockeMinsky.tagSystem M)

/-- The bi-tag start word for `M` in state `q` on the tape `t`. -/
def machineWord (M : TM m 2) (q : Fin m) (t : Tape 2) :
    List (BiTag.Sym (Fin (CockeMinsky.alphabet m + 1)) (Fin (CockeMinsky.alphabet m + 2))) :=
  biTagWord (CockeMinsky.tagWord M q t)

/-- The bi-tag system of `M` halts on the start word of `(q, t)` exactly when
    `M` halts from state `q` on the tape `t`. -/
theorem halts_machineSystem_iff (M : TM m 2) (q : Fin m) (t : Tape 2) :
    (machineSystem M).Halts (machineWord M q t) ↔ HaltsFrom M q t :=
  (halts_biTagSystem_iff _ _ (length_tagSystem_prod_le M)
    (CockeMinsky.normal_tagSystem M q t).neverShort).trans (CockeMinsky.halts_tagSystem_iff M q t)

/-- The translation of a Turing machine lands in the normal form. -/
theorem normal_machineSystem (M : TM m 2) (q : Fin m) (t : Tape 2) :
    (machineSystem M).Normal (machineWord M q t) :=
  normal_biTagSystem _ _ (CockeMinsky.normal_tagSystem M q t).neverShort

end Machine

/-! ## Examples

The 2-tag system `0 → 1 1 2`, `1 → 0` with `2` halting, from the tests of
`src/universal/tag.rs`, on the word `0 1 1`:

    0 1 1 → 1 1 1 2 → 1 2 0 → 0 0 → 1 1 2 → 2 0

Its bi-tag system has data symbols `0 1 2` and the junk `3`, and control
symbols `0` (`read`), `1 2 3` (`drop`) and `4` (`halt`). After 20 steps its
word is `read 1 2 0 junk`, the third tag word with the junk that filled out
the one-symbol production of `1`, and it halts after exactly 78 steps;
`src/universal/tag_to_bitag.rs` gets the same count.

The second example is the two-state busy beaver started one step from its
halting transition. -/

namespace Example

def t3 : TwoTag (Fin 3) where
  prod x :=
    match x.val with
    | 0 => some [1, 1, 2]
    | 1 => some [0]
    | _ => none

example : t3.isHalted (t3.run 4 [0, 1, 1]) = false ∧ t3.run 5 [0, 1, 1] = [2, 0] ∧
    t3.isHalted (t3.run 5 [0, 1, 1]) = true := by
  decide +kernel

example : (biTagSystem t3).run 20 (biTagWord [0, 1, 1]) = [.e 0, .a 1, .a 2, .a 0, .a 3] := by
  decide +kernel

example :
    (biTagSystem t3).isHalted ((biTagSystem t3).run 77 (biTagWord [0, 1, 1])) = false ∧
    (biTagSystem t3).isHalted ((biTagSystem t3).run 78 (biTagWord [0, 1, 1])) = true := by
  decide +kernel

open CockeMinsky.Example in
/-- In state `A` on `0` with a `1` to its right, `bb2` writes `1`, moves right
    and halts on the `1`: two steps. Its bi-tag system halts after exactly 314
    steps. -/
example :
    let t : Tape 2 := { left := [], head := 0, right := [1] }
    (run bb2 1 (.running 0 t)).isHalted = false ∧ (run bb2 2 (.running 0 t)).isHalted = true ∧
    (machineSystem bb2).isHalted ((machineSystem bb2).run 313 (machineWord bb2 0 t)) = false ∧
    (machineSystem bb2).isHalted ((machineSystem bb2).run 314 (machineWord bb2 0 t)) = true := by
  decide +kernel

end Example

end TagToBiTag

end Utmost
