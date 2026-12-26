import Utmost.GrillTag

/-!
# The program of the (2, 14) machine: a register under prefix XOR

The pure half of `Universality/M2N14.lean`: no Turing machine here.

The machine keeps its program in a row of bits. A visit replaces every bit by
the XOR of the bits up to it (`pxorAux false`), and the last bit of the result
is the command. So the program is not a list with a pointer but the orbit of
a register under one linear map.

`enc n s` is the register whose successive last bits are a given string `s`
of length `2 ^ n`: `enc (n + 1) (A ++ B) = enc n (A xor B) ++ enc n B`. The
key fact, `enc_step`, says that the register is a queue in disguise: with
carry `c` coming in from the left,

    pxorAux c (enc n (a :: s)) = enc n (s ++ [c ^^ a])      carry out: c ^^ a

so a visit reads the head of `s` and moves it to the back. The carry is what
makes the induction on `n` go through: the right half of a register is
visited with the left half's output as its carry.

The rest of the file is the command string of a Grill Tag program
(`blk`, `cmds`, `padProg`), its length, and the rotation `rot` that a step of
the simulation applies to it.
-/

namespace Utmost

namespace M2N14

open List (replicate)

/-! ## Prefix XOR -/

/-- Prefix XOR of `l`, with carry `c` coming in. -/
def pxorAux : Bool → List Bool → List Bool
  | _, [] => []
  | c, b :: l => (c ^^ b) :: pxorAux (c ^^ b) l

/-- The carry that comes out: `c` XOR every bit of `l`. -/
def outAux : Bool → List Bool → Bool
  | c, [] => c
  | c, b :: l => outAux (c ^^ b) l

theorem pxorAux_append (c : Bool) (l₁ l₂ : List Bool) :
    pxorAux c (l₁ ++ l₂) = pxorAux c l₁ ++ pxorAux (outAux c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons b l ih => simp [pxorAux, outAux, ih]

theorem outAux_append (c : Bool) (l₁ l₂ : List Bool) :
    outAux c (l₁ ++ l₂) = outAux (outAux c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons b l ih => simp [outAux, ih]

/-! ## Pointwise XOR -/

/-- Pointwise XOR of two lists, as long as the shorter. -/
def xorL : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a ^^ b) :: xorL as bs
  | _, _ => []

theorem length_xorL : ∀ (as bs : List Bool), as.length = bs.length →
    (xorL as bs).length = as.length
  | [], _, _ => by simp [xorL]
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [xorL, length_xorL as bs h]

theorem xorL_append : ∀ (as bs as' bs' : List Bool), as.length = bs.length →
    xorL (as ++ as') (bs ++ bs') = xorL as bs ++ xorL as' bs'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], _, _, h => absurd h (Nat.succ_ne_zero _)
  | a :: as, b :: bs, as', bs', h => by
    show (a ^^ b) :: xorL (as ++ as') (bs ++ bs') = (a ^^ b) :: (xorL as bs ++ xorL as' bs')
    rw [xorL_append as bs as' bs' (Nat.succ.inj h)]

/-! ## The register for a given string of outputs -/

/-- The register whose successive last bits under prefix XOR are the string
    `s`, of length `2 ^ n`. -/
def enc : Nat → List Bool → List Bool
  | 0, s => s
  | n + 1, s => enc n (xorL (s.take (2 ^ n)) (s.drop (2 ^ n))) ++ enc n (s.drop (2 ^ n))

theorem enc_append (n : Nat) (A B : List Bool) (hA : A.length = 2 ^ n) :
    enc (n + 1) (A ++ B) = enc n (xorL A B) ++ enc n B := by
  rw [enc, ← hA, List.take_left, List.drop_left]

theorem length_enc : ∀ (n : Nat) (s : List Bool), s.length = 2 ^ n → (enc n s).length = 2 ^ n
  | 0, _, h => h
  | n + 1, s, h => by
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hd : (s.drop (2 ^ n)).length = 2 ^ n := by rw [List.length_drop]; omega
    have ht : (s.take (2 ^ n)).length = 2 ^ n := by rw [List.length_take]; omega
    rw [enc, List.length_append, length_enc n _ hd,
      length_enc n _ ((length_xorL _ _ (ht.trans hd.symm)).trans ht)]
    omega

/-- **The register is a queue.** With carry `c` coming in, a visit reads the
    head `a` of the string, puts `c ^^ a` out, and moves that to the back. -/
theorem enc_step : ∀ (n : Nat) (a : Bool) (s : List Bool) (c : Bool), (a :: s).length = 2 ^ n →
    pxorAux c (enc n (a :: s)) = enc n (s ++ [c ^^ a]) ∧ outAux c (enc n (a :: s)) = (c ^^ a)
  | 0, a, s, c, h => by
    have h1 : s.length + 1 = 1 := h
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs
    exact ⟨rfl, rfl⟩
  | n + 1, a, s, c, h => by
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hs : s.length = 2 ^ n - 1 + 2 ^ n := by
      rw [List.length_cons] at h
      omega
    obtain ⟨A1, B, rfl, hA1, hB⟩ : ∃ A1 B, s = A1 ++ B ∧ A1.length = 2 ^ n - 1 ∧
        B.length = 2 ^ n :=
      ⟨s.take (2 ^ n - 1), s.drop (2 ^ n - 1), (List.take_append_drop _ _).symm,
        by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
    match B, hB with
    | [], hB =>
      rw [List.length_nil] at hB
      omega
    | b :: B1, hB =>
      have hB1 : B1.length = 2 ^ n - 1 := by
        rw [List.length_cons] at hB
        omega
      have hx : (xorL A1 B1).length = 2 ^ n - 1 :=
        (length_xorL A1 B1 (hA1.trans hB1.symm)).trans hA1
      have e1 : a :: (A1 ++ b :: B1) = (a :: A1) ++ (b :: B1) := rfl
      have e2 : A1 ++ b :: B1 ++ [c ^^ a] = (A1 ++ [b]) ++ (B1 ++ [c ^^ a]) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have ih1 := enc_step n (a ^^ b) (xorL A1 B1) c (by rw [List.length_cons]; omega)
      have ih2 := enc_step n b B1 (c ^^ (a ^^ b)) (by rw [List.length_cons]; omega)
      have hb1 : (c ^^ (a ^^ b) ^^ b) = (c ^^ a) := by cases a <;> cases b <;> cases c <;> rfl
      have hb2 : (b ^^ (c ^^ a)) = (c ^^ (a ^^ b)) := by cases a <;> cases b <;> cases c <;> rfl
      have e3 : xorL (a :: A1) (b :: B1) = (a ^^ b) :: xorL A1 B1 := rfl
      have e4 : xorL (A1 ++ [b]) (B1 ++ [c ^^ a]) = xorL A1 B1 ++ [c ^^ (a ^^ b)] := by
        rw [xorL_append A1 B1 _ _ (hA1.trans hB1.symm), ← hb2]
        rfl
      rw [e1, enc_append n _ _ (by rw [List.length_cons]; omega), e2,
        enc_append n _ _ (by rw [List.length_append, List.length_singleton]; omega),
        e3, e4, pxorAux_append, outAux_append, ih1.1, ih1.2, ih2.1, ih2.2, hb1]
      exact ⟨rfl, rfl⟩

/-- `enc_step` with no carry, for a register given cell by cell. -/
theorem enc_visit (n : Nat) (a : Bool) (s : List Bool) (h : (a :: s).length = 2 ^ n)
    (b : Bool) (r : List Bool) (hr : enc n (a :: s) = b :: r) :
    b :: pxorAux b r = enc n (s ++ [a]) ∧ outAux b r = a := by
  have := enc_step n a s false h
  rw [hr] at this
  simpa [pxorAux, outAux] using this

theorem enc_ne_nil (n : Nat) (s : List Bool) (h : s.length = 2 ^ n) : enc n s ≠ [] := by
  intro e
  have := length_enc n s h
  rw [e] at this
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  simp at this
  omega

/-! ## Rotation -/

section Rot

variable {α β : Type}

/-- Move the first element to the back. -/
def rot : List α → List α
  | [] => []
  | a :: l => l ++ [a]

theorem length_rot (l : List α) : (rot l).length = l.length := by
  cases l <;> simp [rot]

theorem map_rot (f : α → β) (l : List α) : (rot l).map f = rot (l.map f) := by
  cases l <;> simp [rot]

theorem iter_rot_succ (p : Nat) (l : List α) : iter rot (p + 1) l = rot (iter rot p l) := by
  induction p generalizing l with
  | zero => rfl
  | succ p ih => exact ih (rot l)

theorem length_iter_rot (p : Nat) (l : List α) : (iter rot p l).length = l.length := by
  induction p with
  | zero => rfl
  | succ p ih => rw [iter_rot_succ, length_rot, ih]

theorem getD_rot (l : List α) (d : α) (i : Nat) (hi : i < l.length) :
    (rot l).getD i d = l.getD ((i + 1) % l.length) d := by
  cases l with
  | nil => simp at hi
  | cons a l =>
    rw [List.length_cons] at hi ⊢
    by_cases h : i < l.length
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp [rot, List.getElem?_append_left h]
    · have hi' : i = l.length := by omega
      subst hi'
      simp [rot]

theorem getD_iter_rot (p : Nat) (l : List α) (d : α) (i : Nat) (hi : i < l.length) :
    (iter rot p l).getD i d = l.getD ((i + p) % l.length) d := by
  induction p generalizing i with
  | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt hi]; rfl
  | succ p ih =>
    rw [iter_rot_succ, getD_rot _ _ _ (by rw [length_iter_rot]; exact hi), length_iter_rot,
      ih _ (Nat.mod_lt _ (by omega)), Nat.mod_add_mod]
    congr 2
    omega

/-- The run a Grill Tag pointer is at is the head of the rotated program. -/
theorem headD_iter_rot (runs : List Nat) (p : Nat) (h : runs ≠ []) :
    (iter rot p runs).headD 0 = GrillTag.runAt runs p := by
  have hpos : 0 < runs.length := List.length_pos_iff.mpr h
  have := getD_iter_rot p runs 0 0 hpos
  rw [Nat.zero_add] at this
  rw [GrillTag.runAt, ← this]
  cases iter rot p runs <;> rfl

end Rot

/-! ## The command string of a Grill Tag program -/

/-- The register bits for a run `m` with `j` commands of padding. A `true`
    sends the head back in state `A` ("invert and stop"), a `false` in state
    `B` ("invert and append a one"). The run itself is `2 m + 1` appends and a
    stop; the second stop only unblocks the word, and the padding before it is
    ignored. -/
def blk (x : Nat × Nat) : List Bool :=
  replicate (2 * x.1 + 1) false ++ true :: (replicate x.2 false ++ [true])

theorem length_blk (x : Nat × Nat) : (blk x).length = 2 * x.1 + x.2 + 3 := by
  simp [blk]
  omega

/-- The register bits for a list of runs with their padding. -/
def cmds : List (Nat × Nat) → List Bool
  | [] => []
  | x :: bs => blk x ++ cmds bs

theorem cmds_append (as bs : List (Nat × Nat)) : cmds (as ++ bs) = cmds as ++ cmds bs := by
  induction as with
  | nil => rfl
  | cons x as ih => simp [cmds, ih]

theorem length_cmds_rot (bs : List (Nat × Nat)) : (cmds (rot bs)).length = (cmds bs).length := by
  cases bs with
  | nil => rfl
  | cons x bs =>
    simp [rot, cmds, cmds_append]
    omega

/-- A program with padding `pad` in its last run and none elsewhere. -/
def padProg (pad : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | [n] => [(n, pad)]
  | n :: m :: rest => (n, 0) :: padProg pad (m :: rest)

theorem map_fst_padProg (pad : Nat) : ∀ runs : List Nat, (padProg pad runs).map Prod.fst = runs
  | [] => rfl
  | [_] => rfl
  | n :: m :: rest => by
    rw [padProg, List.map_cons, map_fst_padProg pad (m :: rest)]

/-- The number of commands a program needs before padding: `2 n + 3` a run. -/
def base : List Nat → Nat
  | [] => 0
  | n :: rest => 2 * n + 3 + base rest

theorem length_cmds_padProg (pad : Nat) : ∀ runs : List Nat, runs ≠ [] →
    (cmds (padProg pad runs)).length = base runs + pad
  | [], h => absurd rfl h
  | [n], _ => by
    simp [padProg, cmds, length_blk, base]
    omega
  | n :: m :: rest, _ => by
    have hb : base (n :: m :: rest) = 2 * n + 3 + base (m :: rest) := rfl
    rw [padProg, cmds, List.length_append, length_cmds_padProg pad (m :: rest) (by simp),
      length_blk, hb]
    show 2 * n + 0 + 3 + (base (m :: rest) + pad) = 2 * n + 3 + base (m :: rest) + pad
    omega

/-- The least `n` from `n₀` on with `b ≤ 2 ^ n`, given enough fuel. -/
def lgAux (b : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if b ≤ 2 ^ n then n else lgAux b fuel (n + 1)

/-- The least `n` with `b ≤ 2 ^ n`. -/
def lgUp (b : Nat) : Nat := lgAux b b 0

theorem le_two_pow_lgAux (b : Nat) : ∀ (fuel n : Nat), b ≤ 2 ^ (n + fuel) →
    b ≤ 2 ^ lgAux b fuel n
  | 0, _, h => h
  | fuel + 1, n, h => by
    rw [lgAux]
    split
    · assumption
    · exact le_two_pow_lgAux b fuel (n + 1) (by rw [Nat.add_assoc, Nat.add_comm 1 fuel]; exact h)

theorem le_two_pow_lgUp (b : Nat) : b ≤ 2 ^ lgUp b :=
  le_two_pow_lgAux b b 0 (by rw [Nat.zero_add]; exact Nat.le_of_lt Nat.lt_two_pow_self)

/-! ## Extending the word -/

/-- What one "invert and append a one" does to the word. -/
def ext (w : List Bool) : List Bool := w.map (!·) ++ [true]

theorem map_not_not (w : List Bool) : (w.map (!·)).map (!·) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.map_cons, List.map_cons, ih, Bool.not_not]

/-- `2 m + 1` appends and a last inversion append the grill of `m`. -/
theorem map_not_iter_ext (m : Nat) (w : List Bool) :
    (iter ext (2 * m + 1) w).map (!·) = w ++ grill m := by
  induction m generalizing w with
  | zero =>
    show (ext w).map (!·) = w ++ grill 0
    rw [ext, List.map_append, map_not_not]
    rfl
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
    have e2 : iter ext 2 w = w ++ [false, true] := by
      show ext (ext w) = _
      rw [ext, ext, List.map_append, map_not_not, List.append_assoc]
      rfl
    rw [e, iter_add, e2, ih, List.append_assoc]
    rfl

end M2N14

end Utmost
