import Utmost.Exempt
import Utmost.Cell

/-!
# `1LA0LB_0LC0RD_1LA---_0RB1RD`: AT1, decided

A hole of `(4, 2)` (code 3,746,295,269, group AT of `decidability/data/4x2-aside-exempt.tsv`).
`A`: 0 → 1LA, 1 → 0LB. `B`: 0 → 0LC, 1 → 0RD. `C`: 0 → 1LA, 1 halts. `D`: 0 → 0RB, 1 → 1RD.
It is the nested counter (`Nested.lean`) with `B 0` writing `0`. The notes are §10 of
`decidability/targets/4x2-nested-counter.md` and `decidability/docket4x2/nested2/lean-at1-notes.md`.

**The certificate.** As for the nested counter: the closed set is the `A:[0].*` walk on blanks,
the rank has four levels, and the exempt set is the right frontier `ABCD:.*[0]`. The definitions
from `machine` to `machine_decided_of_exempt` are the output of

```bash
utmost rank '1LA0LB_0LC0RD_1LA---_0RB1RD' --sweep --exempt 'ABCD:.*[0]' --lean machine
```

unchanged.

**The rule.** From the right frontier the machine reaches a turnaround: `A` on the nearest cell of
the word `w` to its left, with `1 0` to its right and blanks beyond (`K w [0]`, `frontier`). In tape
order, the next turnaround's word is `F(w)`, where

- `F(v 1 1 0^k) = v 0 0 0 1^k`: the walk in `A` meets `1 1`, and `D` sweeps back;
- `F(y 0 0 1 0^k) = F(F(y)) 0 0 1^k`: the walk crosses the token `0 0 1` and leaves a marker, and
  the machine runs on `y` as on a frontier word until it comes back to the marker the second time;
- `v 1 0 1 0^k` halts, and `0^k`, `1 0^k` and `0 1 0^k` enter the closed set, settling the whole
  run when they come inside a nested one.

`Run k w o` is the rule as an inductive (the word `zs k ++ w` nearest cell first, `o = none` when
it settles). It is deterministic (`Run.det`) and total (`run_total`, by the padded value `vN`,
which falls at every step: `Run.desc`). `Run.machine` is the bridge, by induction on `Run`: the
nested runs' markers form a stack of segments (`segw`, `ptail`), and each step of the rule is a run
of the machine from the turnaround, whatever stack lies below.

**Termination.** The proof is Gemini's, from a consult (`consult-neon-at1.md`), recast on `F`. No
word starts an infinite `F`-chain (`acc_all`). Every image ends in `0 0 1^j` (`Run.shape`); a word
not ending in `1 0` has its image outside a language `M` (`inM`, `Run.notM`, Sub-lemma 3); the Pop
Lemma is `Q(F(F(y))) → Q(y)` for `Q x = (x 0 0 1 ∈ M)` (`Run.pop`); four rewrites keep the outcome
and shorten the word (`acc_c` to `acc_f`, so `acc_reduce`); and on reduced words the potential `Φ`
(length, a bonus by the last cells, and 2 on `M`, `M 0` and `M 0 0 0 0 0`) never grows (`phi_le`,
Theorem 1). Along a chain of reduced words `Φ` stays bounded and the padded value falls
(`acc_of_red`), so the chain ends, and the hole is decided (`decided`).
-/

namespace Decidability.M4N2.Counters.NestedAT1

/-- Standard-format TM (4, 2): `1LA0LB_0LC0RD_1LA---_0RB1RD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 4 2
    [0, 1, 2, 3, 0, 3, 3, 3]
    [0, 1, 1, 1]
    0x3330303033f

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `ABCD:.*[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 2 0x1111111111111111

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 4 2 1 2 0x1 0x1 0x5555 0x55 0xcc0cccdccc00c080cc00c4d0cc00c000,
  .ofPacked 4 2 4 2 2 1 0x1 0x1 0xff31f131 0xff99 0xf0f000f0f0f0f0f03030000010000000f06000002000d000b020000010000000,
  .ofPacked 4 2 4 2 2 2 0x1 0x1 0x8981010101010101 0x62924141 0x12001100000010001100100011001000050000000000000001000000000000000200010000000000040000000000000002000500000000000500000000000000,
  .ofPacked 4 2 4 2 3 1 0x1 0x1 0x83c1e0f0783c1e0f31 0xa4d269391 0x28140a06000008241028148241209048241028140a06000008241028148241209048241028140a06000008241028148241209048241028140a06000009048028149048209049048]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

/-- Halting of `machine` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `machineExempt` does one
    of the two. -/
theorem machine_decided_of_exempt
    (hE : ∀ q t, (machineClosed.mark machineExempt).inN q t = true →
      Utmost.Rank.Reaches machine (Utmost.Rank.settled machineClosed) (.running q t)) :
    Utmost.MachineDecidedBy machine
      (Utmost.Rank.decideOfReaches machineClosed machine
        (Utmost.Rank.reaches_of_check_exempt machineClosed_check machineRank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check hE

/-! ## The rule on frontier words

Words are left half-tapes, nearest cell first, over `Bool` (`true` is `1`). -/

/-- `k` blanks. -/
abbrev zs (k : Nat) : List Bool := List.replicate k false

/-- `k` ones. -/
abbrev os (k : Nat) : List Bool := List.replicate k true

theorem zs_succ (k : Nat) (w : List Bool) : zs (k + 1) ++ w = zs k ++ false :: w := by
  simp [List.replicate_succ']

/-- `Run k w o`: from the word `zs k ++ w` at the right frontier, the next frontier word is `w'`
(`o = some w'`), or the machine halts or closes first (`o = none`). In tape order, with the
trailing blanks `0^k`: `v 1 1 0^k ↦ v 0 0 0 1^k`, and `Y 0 0 1 0^k ↦ F(F(Y)) 0 0 1^k`. -/
inductive Run : Nat → List Bool → Option (List Bool) → Prop
  | zero {k : Nat} {w : List Bool} {o : Option (List Bool)} :
      Run (k + 1) w o → Run k (false :: w) o
  | turn (k : Nat) (v : List Bool) :
      Run k (true :: true :: v) (some (os k ++ false :: false :: false :: v))
  | tok {k : Nat} {y y₁ y₂ : List Bool} : Run 0 y (some y₁) → Run 0 y₁ (some y₂) →
      Run k (true :: false :: false :: y) (some (os k ++ false :: false :: y₂))
  | tokS {k : Nat} {y : List Bool} : Run 0 y none → Run k (true :: false :: false :: y) none
  | tokS' {k : Nat} {y y₁ : List Bool} : Run 0 y (some y₁) → Run 0 y₁ none →
      Run k (true :: false :: false :: y) none
  | halt (k : Nat) (v : List Bool) : Run k (true :: false :: true :: v) none
  | close0 (k : Nat) : Run k [] none
  | close1 (k : Nat) : Run k [true] none
  | close2 (k : Nat) : Run k [true, false] none

theorem Run.det {k : Nat} {w : List Bool} {o₁ o₂ : Option (List Bool)}
    (h₁ : Run k w o₁) (h₂ : Run k w o₂) : o₁ = o₂ := by
  induction h₁ generalizing o₂ with
  | zero _ ih => cases h₂; exact ih ‹_›
  | turn => cases h₂; rfl
  | tok _ _ ih₁ ih₂ =>
    cases h₂ with
    | tok h₁' h₂' => cases ih₁ h₁'; cases ih₂ h₂'; rfl
    | tokS h => cases ih₁ h
    | tokS' h₁' h₂' => cases ih₁ h₁'; cases ih₂ h₂'
  | tokS _ ih =>
    cases h₂ with
    | tok h₁' _ => cases ih h₁'
    | tokS => rfl
    | tokS' => rfl
  | tokS' _ _ ih₁ ih₂ =>
    cases h₂ with
    | tok h₁' h₂' => cases ih₁ h₁'; cases ih₂ h₂'
    | tokS h => cases ih₁ h
    | tokS' => rfl
  | halt => cases h₂; rfl
  | close0 => cases h₂; rfl
  | close1 => cases h₂; rfl
  | close2 => cases h₂; rfl

theorem run_of_zs : ∀ (j : Nat) {k : Nat} {w : List Bool} {o : Option (List Bool)},
    Run (k + j) w o → Run k (zs j ++ w) o
  | 0, _, _, _, h => h
  | j + 1, k, _, _, h =>
    .zero (run_of_zs j (k := k + 1) (by rw [show k + 1 + j = k + (j + 1) by omega]; exact h))

theorem zs_of_run : ∀ (j : Nat) {k : Nat} {w : List Bool} {o : Option (List Bool)},
    Run k (zs j ++ w) o → Run (k + j) w o
  | 0, _, _, _, h => h
  | j + 1, k, w, o, h => by
    change Run k (false :: (zs j ++ w)) o at h
    cases h with
    | zero h =>
      have := zs_of_run j h
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

theorem Run.length {k : Nat} {w w' : List Bool} (h : Run k w (some w')) :
    w'.length = k + w.length + 1 := by
  generalize ho : some w' = o at h
  induction h generalizing w' with
  | zero _ ih => have := ih ho; simp; omega
  | turn k v => cases ho; simp; omega
  | tok _ _ ih₁ ih₂ => cases ho; have := ih₁ rfl; have := ih₂ rfl; simp at *; omega
  | _ => cases ho

/-- Every image ends in `0 0 1^j`. -/
theorem Run.shape {k : Nat} {w w' : List Bool} (h : Run k w (some w')) :
    ∃ j p, w' = os j ++ false :: false :: p := by
  generalize ho : some w' = o at h
  induction h generalizing w' with
  | zero _ ih => exact ih ho
  | turn k v => cases ho; exact ⟨k, false :: v, rfl⟩
  | tok => cases ho; exact ⟨_, _, rfl⟩
  | _ => cases ho

/-- An image never ends in `1 0`. -/
theorem not_ten {j : Nat} {p x : List Bool} : os j ++ false :: false :: p ≠ false :: true :: x := by
  cases j <;> simp [List.replicate_succ]

/-! ## The padded value

`vN K w` reads `w` as a binary number, its far cell the high bit, padded with blanks to `K`
cells: the tape's word compared lexicographically. Each image is below its word. -/

/-- Little-endian value. -/
def le : List Bool → Nat
  | [] => 0
  | b :: w => b.toNat + 2 * le w

/-- The value padded to `K` cells. -/
def vN (K : Nat) (w : List Bool) : Nat := 2 ^ (K - w.length) * le w

theorem le_append (a b : List Bool) : le (a ++ b) = le a + 2 ^ a.length * le b := by
  induction a with
  | nil => simp [le]
  | cons x a ih =>
    simp only [List.cons_append, le, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (2 ^ a.length) 2, Nat.mul_assoc]
    omega

theorem le_lt (w : List Bool) : le w < 2 ^ w.length := by
  induction w with
  | nil => simp [le]
  | cons x w ih =>
    simp only [le, List.length_cons, Nat.pow_succ]
    cases x <;> simp <;> omega

theorem le_zs (k : Nat) : le (zs k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, le, ih]

theorem le_os (k : Nat) : le (os k) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show le (true :: os k) + 1 = 2 ^ (k + 1)
    simp only [le, Nat.pow_succ]
    simp; omega

theorem vN_append (K : Nat) (p x : List Bool) (h : p.length + x.length ≤ K) :
    vN K (p ++ x) = 2 ^ (K - p.length - x.length) * le p + vN K x := by
  unfold vN
  rw [le_append, List.length_append, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_sub, show K - (p.length + x.length) + p.length = K - x.length by omega]

theorem mul_lt_pow {X k e f : Nat} (hX : X < 2 ^ k) (he : e + k ≤ f) : 2 ^ e * X < 2 ^ f :=
  calc 2 ^ e * X < 2 ^ e * 2 ^ k := Nat.mul_lt_mul_of_pos_left hX (Nat.two_pow_pos e)
    _ = 2 ^ (e + k) := (Nat.pow_add 2 e k).symm
    _ ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) he

theorem pow_le_mul {Y i e f : Nat} (hY : 2 ^ i ≤ Y) (he : f ≤ e + i) : 2 ^ f ≤ 2 ^ e * Y :=
  calc 2 ^ f ≤ 2 ^ (e + i) := Nat.pow_le_pow_right (by decide) he
    _ = 2 ^ e * 2 ^ i := Nat.pow_add 2 e i
    _ ≤ 2 ^ e * Y := Nat.mul_le_mul_left _ hY

/-- A word falls when a prefix (the tape's far end) falls below `2^j` while the old prefix was at
least `2^i`, and the rest does not grow. -/
theorem vN_lt_core {K i j : Nat} {p p' x x' : List Bool}
    (hl : p.length + x.length ≤ K) (hl' : p'.length + x'.length ≤ K)
    (hp' : le p' < 2 ^ j) (hp : 2 ^ i ≤ le p)
    (he : K - p'.length - x'.length + j ≤ K - p.length - x.length + i)
    (hx : vN K x' ≤ vN K x) : vN K (p' ++ x') < vN K (p ++ x) := by
  rw [vN_append K p x hl, vN_append K p' x' hl']
  have h1 := mul_lt_pow (e := K - p'.length - x'.length) hp' (Nat.le_refl _)
  have h2 := pow_le_mul hp he
  omega

theorem le_zs_append (k : Nat) (x : List Bool) : le (zs k ++ x) = 2 ^ k * le x := by
  rw [le_append, le_zs]; simp

theorem le_os_append (k : Nat) (x : List Bool) (hx : le x = 0) : le (os k ++ x) < 2 ^ k := by
  rw [le_append, hx]; have := le_os k; simp; omega

theorem Run.desc {k : Nat} {w w' : List Bool} (h : Run k w (some w')) :
    ∀ K, w'.length ≤ K → vN K w' < vN K (zs k ++ w) := by
  generalize ho : some w' = o at h
  induction h generalizing w' with
  | zero _ ih => intro K hK; rw [← zs_succ]; exact ih ho K hK
  | turn k v =>
    cases ho
    intro K hK
    simp only [List.length_append, List.length_replicate, List.length_cons] at hK
    rw [show os k ++ false :: false :: false :: v = (os k ++ zs 3) ++ v by
        rw [List.append_assoc]; rfl,
      show zs k ++ true :: true :: v = (zs k ++ [true, true]) ++ v by simp]
    refine vN_lt_core (i := k) (j := k) (by simp; omega) (by simp; omega)
      (le_os_append k _ (le_zs 3)) ?_ (by simp; omega) (Nat.le_refl _)
    rw [le_zs_append]; simp [le]; omega
  | @tok k y y₁ y₂ h₁ h₂ ih₁ ih₂ =>
    cases ho
    intro K hK
    have l₁ := h₁.length
    have l₂ := h₂.length
    simp only [List.length_append, List.length_replicate, List.length_cons] at hK
    have d₁ := ih₁ rfl K (by omega)
    have d₂ := ih₂ rfl K (by omega)
    simp only [zs, List.replicate_zero, List.nil_append] at d₁ d₂
    rw [show os k ++ false :: false :: y₂ = (os k ++ zs 2) ++ y₂ by rw [List.append_assoc]; rfl,
      show zs k ++ true :: false :: false :: y = (zs k ++ [true, false, false]) ++ y by simp]
    refine vN_lt_core (i := k) (j := k) (by simp; omega) (by simp; omega)
      (le_os_append k _ (le_zs 2)) ?_ (by simp; omega) (by omega)
    rw [le_zs_append]; simp [le]
  | _ => cases ho

theorem vN_lt_tok (K k : Nat) (y : List Bool)
    (h : (zs k ++ true :: false :: false :: y).length ≤ K) :
    vN K y < vN K (zs k ++ true :: false :: false :: y) := by
  rw [show zs k ++ true :: false :: false :: y = (zs k ++ [true, false, false]) ++ y by simp,
    vN_append _ _ _ (by simp at h ⊢; omega)]
  have : 0 < 2 ^ (K - (zs k ++ [true, false, false]).length - y.length) *
      le (zs k ++ [true, false, false]) :=
    Nat.mul_pos (Nat.two_pow_pos _) (by rw [le_zs_append]; simp [le]; exact Nat.two_pow_pos k)
  omega

theorem run_total_aux (K : Nat) :
    ∀ n k w, (zs k ++ w).length ≤ K → vN K (zs k ++ w) < n → ∃ o, Run k w o := by
  intro n
  induction n with
  | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro k w
    induction w generalizing k with
    | nil => intro _ _; exact ⟨_, .close0 k⟩
    | cons b w ihw =>
      intro hl hv
      cases b with
      | false =>
        rw [← zs_succ] at hl hv
        obtain ⟨o, h⟩ := ihw (k + 1) hl hv
        exact ⟨o, .zero h⟩
      | true =>
        match w, hl, hv with
        | [], _, _ => exact ⟨_, .close1 k⟩
        | true :: v, _, _ => exact ⟨_, .turn k v⟩
        | false :: [], _, _ => exact ⟨_, .close2 k⟩
        | false :: true :: v, _, _ => exact ⟨_, .halt k v⟩
        | false :: false :: y, hl, hv =>
          have hy := vN_lt_tok K k y hl
          simp only [List.length_append, List.length_replicate, List.length_cons] at hl
          obtain ⟨o₁, h₁⟩ := ih 0 y (by simp; omega) (by simp; omega)
          match o₁, h₁ with
          | none, h₁ => exact ⟨_, .tokS h₁⟩
          | some y₁, h₁ =>
            have hl₁ := h₁.length
            have hd₁ := h₁.desc K (by omega)
            simp only [zs, List.replicate_zero, List.nil_append] at hd₁
            obtain ⟨o₂, h₂⟩ := ih 0 y₁ (by simp; omega) (by simp; omega)
            match o₂, h₂ with
            | none, h₂ => exact ⟨_, .tokS' h₁ h₂⟩
            | some _, h₂ => exact ⟨_, .tok h₁ h₂⟩

/-- Every frontier word halts, closes or has a next one. -/
theorem run_total (w : List Bool) : ∃ o, Run 0 w o :=
  run_total_aux w.length (vN w.length w + 1) 0 w (by simp) (by simp)

/-! ## The potential

neon's `M = Σ* 1 0 0 1 (0 0 1 1 | 0 0 0 0 0 1)*` and `Φ(L) = |L| + φ₀(L) + b(L)`, read from the
near end. -/

/-- Membership in `M`. -/
def inM : List Bool → Bool
  | true :: false :: false :: true :: _ => true
  | true :: true :: false :: false :: x => inM x
  | true :: false :: false :: false :: false :: false :: x => inM x
  | _ => false

/-- `Q X`: `X 0 0 1 ∈ M`, i.e. `X` ends in `1` or `X ∈ M 0 0 0`. -/
abbrev Q (w : List Bool) : Bool := inM (true :: false :: false :: w)

/-- Sub-lemma 3 (neon): an image of a word that does not end in `1 0` is not in `M`. -/
theorem Run.notM {k : Nat} {w w' : List Bool} (h : Run k w (some w')) :
    (∀ x, zs k ++ w ≠ false :: true :: x) → inM w' = false := by
  generalize ho : some w' = o at h
  induction h generalizing w' with
  | zero _ ih => intro hw; exact ih ho (by rwa [zs_succ])
  | turn k v =>
    cases ho; intro hw
    match k, hw with
    | 0, _ => rfl
    | 1, hw => exact absurd rfl (hw (true :: v))
    | 2, _ => rfl
    | k + 3, _ =>
      show inM (true :: true :: true :: (os k ++ _)) = false
      simp [inM]
  | @tok k y y₁ y₂ h₁ _ _ ih₂ =>
    cases ho; intro hw
    match k, hw with
    | 0, _ => rfl
    | 1, hw => exact absurd rfl (hw _)
    | 2, _ =>
      show inM (true :: true :: false :: false :: y₂) = false
      simp only [inM]
      obtain ⟨j, p, rfl⟩ := h₁.shape
      exact ih₂ rfl (fun x hx => not_ten hx)
    | k + 3, _ =>
      show inM (true :: true :: true :: (os k ++ _)) = false
      simp [inM]
  | _ => cases ho

/-- `Q` of an image followed by `0 0` fails. -/
theorem Q_img {j : Nat} {p : List Bool} :
    Q (false :: false :: (os j ++ false :: false :: p)) = false := by
  cases j <;> simp [List.replicate_succ, inM]

/-- The Unified Pop Lemma (neon), in this form: `Q (F (F Y)) → Q Y`. -/
theorem Run.pop {k : Nat} {w w' : List Bool} (h : Run k w (some w')) :
    ∀ w'', Run 0 w' (some w'') → Q w'' = true → Q (zs k ++ w) = true := by
  generalize ho : some w' = o at h
  induction h generalizing w' with
  | zero _ ih => intro w'' h' hq; rw [← zs_succ]; exact ih ho w'' h' hq
  | turn k v =>
    cases ho
    intro w'' h' hq
    match k, h' with
    | 0, _ => simp [inM]
    | 1, h' =>
      change Run 0 (true :: false :: false :: false :: v) (some w'') at h'
      cases h' with
      | tok _ h₂ =>
        obtain ⟨j, p, rfl⟩ := h₂.shape
        have hq' : Q (false :: false :: (os j ++ false :: false :: p)) = true := hq
        rw [Q_img] at hq'; cases hq'
    | 2, h' =>
      change Run 0 (true :: true :: false :: false :: false :: v) (some w'') at h'
      cases h'; simp [Q, os, inM] at hq
    | 3, h' =>
      change Run 0 (true :: true :: true :: false :: false :: false :: v) (some w'') at h'
      cases h'
      simp only [Q, zs, os, List.replicate, List.nil_append, List.cons_append, inM] at hq ⊢
      rcases v with _ | ⟨_ | _, _ | ⟨_ | _, v⟩⟩ <;> simp [inM] at hq ⊢ <;> exact hq
    | k + 4, h' =>
      change Run 0 (true :: true :: (os (k + 2) ++ false :: false :: false :: v)) (some w'') at h'
      cases h'
      cases k <;> simp [Q, os, List.replicate_succ, inM] at hq
  | @tok k y y₁ y₂ h₁ h₂ ih₁ _ =>
    cases ho
    intro w'' h' hq
    match k, h' with
    | 0, _ => simp [inM]
    | 1, h' =>
      change Run 0 (true :: false :: false :: y₂) (some w'') at h'
      cases h' with
      | tok _ h₂' =>
        obtain ⟨j, p, rfl⟩ := h₂'.shape
        have hq' : Q (false :: false :: (os j ++ false :: false :: p)) = true := hq
        rw [Q_img] at hq'; cases hq'
    | 2, h' =>
      change Run 0 (true :: true :: false :: false :: y₂) (some w'') at h'
      cases h'; simp [Q, os, inM] at hq
    | 3, h' =>
      change Run 0 (true :: true :: true :: false :: false :: y₂) (some w'') at h'
      cases h'
      simp only [Q, zs, os, List.replicate, List.nil_append, List.cons_append, inM] at hq ⊢
      exact ih₁ rfl y₂ h₂ hq
    | 4, h' =>
      change Run 0 (true :: true :: true :: true :: false :: false :: y₂) (some w'') at h'
      cases h'
      simp only [Q, os, List.replicate, List.nil_append, inM] at hq
      obtain ⟨j, p, rfl⟩ := h₁.shape
      rw [h₂.notM (fun x hx => not_ten hx)] at hq; cases hq
    | k + 5, h' =>
      change Run 0 (true :: true :: (os (k + 3) ++ false :: false :: y₂)) (some w'') at h'
      cases h'
      simp [Q, os, List.replicate_succ, inM] at hq
  | _ => cases ho

theorem run_some_inv {k : Nat} {w y : List Bool} (h : Run k w (some y)) :
    (∃ j v, zs k ++ w = zs j ++ true :: true :: v ∧ y = os j ++ false :: false :: false :: v) ∨
    (∃ j u u₁ u₂, zs k ++ w = zs j ++ true :: false :: false :: u ∧ Run 0 u (some u₁) ∧
      Run 0 u₁ (some u₂) ∧ y = os j ++ false :: false :: u₂) := by
  generalize ho : some y = o at h
  induction h generalizing y with
  | zero _ ih => rw [← zs_succ]; exact ih ho
  | turn k v => cases ho; exact .inl ⟨k, v, rfl, rfl⟩
  | tok h₁ h₂ => cases ho; exact .inr ⟨_, _, _, _, rfl, h₁, h₂, rfl⟩
  | _ => cases ho

/-- The last cells: `0` for `0 0 0` (or fewer cells, all blank), `1` for a `1`, `2` for `1 0`
    or `1 0 0`. -/
def φ₀ : List Bool → Nat
  | true :: _ => 1
  | false :: true :: _ => 2
  | false :: false :: true :: _ => 2
  | _ => 0

def inM0 : List Bool → Bool
  | false :: x => inM x
  | _ => false

def inM5 : List Bool → Bool
  | false :: false :: false :: false :: false :: x => inM x
  | _ => false

/-- `b(L)`: `2` on `M ∪ M 0 ∪ M 0 0 0 0 0`. -/
def bb (w : List Bool) : Nat := 2 * (inM w || inM0 w || inM5 w).toNat

/-- neon's potential. -/
def Φ (w : List Bool) : Nat := w.length + φ₀ w + bb w

theorem Φ_le (w : List Bool) : w.length ≤ Φ w ∧ Φ w ≤ w.length + 4 := by
  have h1 : φ₀ w ≤ 2 := by
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, w⟩⟩⟩ <;> simp [φ₀]
  have h2 : bb w ≤ 2 := by unfold bb; cases (inM w || inM0 w || inM5 w) <;> simp
  unfold Φ; exact ⟨by omega, by omega⟩

/-! ## The four rewrites

At the far end (here the near end) of a frontier word, `0 0 1 0 0 0 → ε`, `0 0 1 1 1 → ε`,
`1 1 0 0 0 → 0` and `1 1 1 1 → 0` keep the outcome. -/

/-- No rewrite applies. -/
def isRed : List Bool → Bool
  | false :: false :: false :: true :: false :: false :: _ => false
  | true :: true :: true :: false :: false :: _ => false
  | false :: false :: false :: true :: true :: _ => false
  | true :: true :: true :: true :: _ => false
  | _ => true

/-- Apply the rewrites until none applies. -/
def reduce : List Bool → List Bool
  | false :: false :: false :: true :: false :: false :: x => reduce x
  | true :: true :: true :: false :: false :: x => reduce x
  | false :: false :: false :: true :: true :: x => reduce (false :: x)
  | true :: true :: true :: true :: x => reduce (false :: x)
  | x => x
termination_by x => x.length

theorem reduce_isRed (x : List Bool) : isRed (reduce x) = true := by
  induction x using reduce.induct with
  | case1 x ih => simpa [reduce] using ih
  | case2 x ih => simpa [reduce] using ih
  | case3 x ih => simpa [reduce] using ih
  | case4 x ih => simpa [reduce] using ih
  | case5 x h1 h2 h3 h4 =>
    rw [reduce]
    · unfold isRed; split <;> simp_all
    all_goals simp_all

theorem reduce_length (x : List Bool) : (reduce x).length ≤ x.length := by
  induction x using reduce.induct with
  | case1 x ih => simp [reduce]; omega
  | case2 x ih => simp [reduce]; omega
  | case3 x ih => simp [reduce]; simp at ih; omega
  | case4 x ih => simp [reduce]; simp at ih; omega
  | case5 x h1 h2 h3 h4 => rw [reduce]; all_goals simp_all

theorem vN_le_append {K : Nat} (p x : List Bool) (h : p.length + x.length ≤ K) :
    vN K x ≤ vN K (p ++ x) := by
  rw [vN_append K p x h]; omega

theorem vN_false {K : Nat} (x : List Bool) (h : x.length + 1 ≤ K) :
    vN K (false :: x) = vN K x := by
  rw [show false :: x = [false] ++ x from rfl, vN_append K [false] x (by simp; omega)]
  simp [le]

theorem vN_reduce {K : Nat} (x : List Bool) (h : x.length ≤ K) : vN K (reduce x) ≤ vN K x := by
  induction x using reduce.induct with
  | case1 x ih =>
    simp only [reduce]; simp at h
    have := vN_le_append [false, false, false, true, false, false] x (K := K) (by simp; omega)
    have := ih (by omega); exact Nat.le_trans this ‹_›
  | case2 x ih =>
    simp only [reduce]; simp at h
    have := vN_le_append [true, true, true, false, false] x (K := K) (by simp; omega)
    have := ih (by omega); exact Nat.le_trans this ‹_›
  | case3 x ih =>
    simp only [reduce]; simp at h
    have := vN_le_append [false, false, false, true, true] x (K := K) (by simp; omega)
    have := ih (by simp; omega)
    rw [vN_false x (by omega)] at this; exact Nat.le_trans this ‹_›
  | case4 x ih =>
    simp only [reduce]; simp at h
    have := vN_le_append [true, true, true, true] x (K := K) (by simp; omega)
    have := ih (by simp; omega)
    rw [vN_false x (by omega)] at this; exact Nat.le_trans this ‹_›
  | case5 x h1 h2 h3 h4 => rw [reduce]; all_goals simp_all

theorem toNat_le_of_imp {a b : Bool} (h : a = true → b = true) : a.toNat ≤ b.toNat := by
  cases a <;> cases b <;> simp_all

/-- Theorem 1 (neon): on a reduced word that has a next one, the potential of the reduced next
    word is no larger. -/
theorem phi_le {W y : List Bool} (hr : isRed W = true) (h : Run 0 W (some y)) :
    Φ (reduce y) ≤ Φ W := by
  rcases run_some_inv h with ⟨k, v, hW, rfl⟩ | ⟨k, u, u₁, u₂, hW, h₁, h₂, rfl⟩
  · change W = _ at hW
    subst hW
    match k, hr with
    | 0, hr =>
      rcases v with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, v⟩⟩⟩ <;>
        simp [zs, List.replicate, isRed] at hr <;> simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 1, _ =>
      rcases v with _ | ⟨_ | _, _ | ⟨_ | _, v⟩⟩ <;>
        simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 2, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 3, hr => simp [zs, List.replicate, isRed] at hr
    | 4, _ =>
      rcases v with _ | ⟨_ | _, v⟩ <;> simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;>
        have := Bool.toNat_le (inM v) <;> omega
    | 5, _ =>
      rcases v with _ | ⟨_ | _, _ | ⟨_ | _, v⟩⟩ <;>
        simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 6, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | k + 7, _ =>
      show Φ (reduce (true :: true :: true :: true :: true :: true :: true ::
        (os k ++ false :: false :: false :: v))) ≤
        Φ (false :: false :: false :: false :: false :: false :: false ::
        (zs k ++ true :: true :: v))
      simp [os, zs, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
  · change W = _ at hW
    subst hW
    have l₁ := h₁.length
    have l₂ := h₂.length
    simp only [Nat.zero_add] at l₁ l₂
    have hpop : (inM (true :: false :: false :: u₂)).toNat ≤
        (inM (true :: false :: false :: u)).toNat := toNat_le_of_imp (h₁.pop u₂ h₂)
    have hM : inM u₂ = false := by
      obtain ⟨j, p, rfl⟩ := h₁.shape
      exact h₂.notM (fun x hx => not_ten hx)
    match k, hr with
    | 0, _ =>
      obtain ⟨j, p, rfl⟩ := h₂.shape
      rcases j with _ | j
      · rcases p with _ | ⟨_ | _, p⟩ <;>
          simp only [inM, os, List.replicate, List.nil_append, Bool.toNat_false] at hpop <;>
          simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] at l₂ ⊢ <;> omega
      · simp only [inM, os, List.replicate, List.cons_append, Bool.toNat_true] at hpop
        simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] at l₂ ⊢; omega
    | 1, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 2, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5, hM] <;> omega
    | 3, hr => simp [zs, List.replicate, isRed] at hr
    | 4, _ =>
      obtain ⟨j, p, rfl⟩ := h₂.shape
      rcases j with _ | _ | j
      · rcases p with _ | ⟨_ | _, p⟩ <;> simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] at l₂ ⊢ <;>
          have := Bool.toNat_le (inM p) <;> have := Bool.toNat_le (inM (true :: p)) <;> omega
      · have e : reduce (os 4 ++ false :: false :: (os 1 ++ false :: false :: p)) = reduce p := by
          simp [os, List.replicate, reduce]
        rw [e]
        have hb := (Φ_le (reduce p)).2
        have hl := reduce_length p
        have hW : Φ (zs 4 ++ true :: false :: false :: u) = u.length + 7 := by
          simp [zs, List.replicate, Φ, φ₀, bb, inM, inM0, inM5]
        simp at l₂; omega
      · have e : reduce (os 4 ++ false :: false :: (os (j + 2) ++ false :: false :: p)) =
            reduce (false :: (os j ++ false :: false :: p)) := by
          simp [os, List.replicate, reduce]
        rw [e]
        have hb := (Φ_le (reduce (false :: (os j ++ false :: false :: p)))).2
        have hl := reduce_length (false :: (os j ++ false :: false :: p))
        have hW : Φ (zs 4 ++ true :: false :: false :: u) = u.length + 7 := by
          simp [zs, List.replicate, Φ, φ₀, bb, inM, inM0, inM5]
        simp at l₂ hl; omega
    | 5, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 6, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5, hM] <;> omega
    | k + 7, _ =>
      show Φ (reduce (true :: true :: true :: true :: true :: true :: true ::
        (os k ++ false :: false :: u₂))) ≤
        Φ (false :: false :: false :: false :: false :: false :: false ::
        (zs k ++ true :: false :: false :: u))
      simp [os, zs, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega

/-! ## No infinite run of frontier words -/

/-- `R w' w`: `w'` is the frontier word after `w`. -/
def R (w' w : List Bool) : Prop := Run 0 w (some w')

/-- Two steps of `R`. -/
def R2 (w'' w : List Bool) : Prop := ∃ w', R w' w ∧ R w'' w'

theorem acc_R2 {w : List Bool} (h : Acc R w) : Acc R2 w ∧ ∀ w', R w' w → Acc R2 w' := by
  induction h with
  | intro w _ ih =>
    exact ⟨⟨_, fun w'' ⟨w', h₁, h₂⟩ => (ih w' h₁).2 w'' h₂⟩, fun w' h₁ => (ih w' h₁).1⟩

/-- `u 0 0 1 1 1` goes to `u 0 0 1 0 0 0`. -/
theorem acc_c {x : List Bool} (h : Acc R (false :: false :: false :: true :: false :: false :: x)) :
    Acc R (true :: true :: true :: false :: false :: x) :=
  ⟨_, fun w' hw' => by
    change Run 0 (true :: true :: true :: false :: false :: x) (some w') at hw'
    cases hw'
    exact h⟩

/-- `u 0 0 1 0 0 0` runs as `u` does, two of `u`'s steps to two of its own
    (`F(u 0 0 1 0 0 0) = F(F(u)) 0 0 1 1 1`). -/
theorem acc_d {u : List Bool} (h : Acc R u) :
    Acc R (false :: false :: false :: true :: false :: false :: u) := by
  have h2 := (acc_R2 h).1
  clear h
  induction h2 with
  | intro u _ ih =>
    refine ⟨_, fun w' hw' => ?_⟩
    change Run 0 (false :: false :: false :: true :: false :: false :: u) (some w') at hw'
    cases hw' with | zero hw' =>
    cases hw' with | zero hw' =>
    cases hw' with | zero hw' =>
    cases hw' with | tok h₁ h₂ =>
    exact acc_c (ih _ ⟨_, h₁, h₂⟩)

/-- `u 1 1 0 0 0` goes to `u 0 0 0 1 1 1`, which runs as `u 0`. -/
theorem acc_e {u : List Bool} (h : Acc R (false :: u)) :
    Acc R (false :: false :: false :: true :: true :: u) :=
  ⟨_, fun w' hw' => by
    change Run 0 (false :: false :: false :: true :: true :: u) (some w') at hw'
    cases hw' with | zero hw' =>
    cases hw' with | zero hw' =>
    cases hw' with | zero hw' =>
    cases hw'
    exact acc_c (acc_d h)⟩

/-- `u 1 1 1 1` goes to `u 1 1 0 0 0`, which runs as `u 0`. -/
theorem acc_f {u : List Bool} (h : Acc R (false :: u)) : Acc R (true :: true :: true :: true :: u) :=
  ⟨_, fun w' hw' => by
    change Run 0 (true :: true :: true :: true :: u) (some w') at hw'
    cases hw'
    exact acc_e h⟩

/-- Corollary 1 (neon): a word runs as its reduced form. -/
theorem acc_reduce (x : List Bool) (h : Acc R (reduce x)) : Acc R x := by
  induction x using reduce.induct with
  | case1 x ih => exact acc_d (ih (by simpa only [reduce] using h))
  | case2 x ih => exact acc_c (acc_d (ih (by simpa only [reduce] using h)))
  | case3 x ih => exact acc_e (ih (by simpa only [reduce] using h))
  | case4 x ih => exact acc_f (ih (by simpa only [reduce] using h))
  | case5 x h1 h2 h3 h4 =>
    have e : reduce x = x := by rw [reduce]; all_goals simp_all
    rwa [e] at h

/-- Theorem 2 (neon): from a reduced word of potential at most `N`, the reduced next words keep
    the potential at most `N` and fall in the value padded to `N + 1` cells. -/
theorem acc_of_red (N : Nat) :
    ∀ n w, isRed w = true → Φ w ≤ N → vN (N + 1) w < n → Acc R w := by
  intro n
  induction n with
  | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro w hr hΦ hv
    refine ⟨_, fun y hy => ?_⟩
    have hl := Run.length hy
    have hw := (Φ_le w).1
    have hd := Run.desc hy (N + 1) (by omega)
    have h1 := phi_le hr hy
    have h2 := vN_reduce (K := N + 1) y (by omega)
    have h3 := (Φ_le (reduce y)).1
    simp only [zs, List.replicate_zero, List.nil_append] at hd
    exact acc_reduce y (ih _ (reduce_isRed y) (by omega) (by omega))

/-- No frontier word starts an infinite run. -/
theorem acc_all (w : List Bool) : Acc R w :=
  acc_reduce w (acc_of_red _ _ (reduce w) (reduce_isRed w) (Nat.le_refl _) (Nat.lt_succ_self _))

/-! ## The machine -/

open Utmost

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

/-- `k` blanks. -/
abbrev zeros (k : Nat) : List (Fin 2) := List.replicate k O

/-- `k` ones. -/
abbrev ones (k : Nat) : List (Fin 2) := List.replicate k I

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List (Fin 2)) : Fin 2 := l.headD 0

/-- `machine` gets from `c` to `c'`. -/
abbrev Rch (c c' : Config 4 2) : Prop := Utmost.Reaches machine c c'

theorem rch_trans {a b c : Config 4 2} (h₁ : Rch a b) (h₂ : Rch b c) : Rch a c :=
  Utmost.Reaches.trans h₁ h₂

theorem rch_run {c c' : Config 4 2} (k : Nat) (h : run machine k c = c') : Rch c c' := ⟨k, h⟩

/-- The decider's stopping set: halted, or in the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_rch {c c' : Config 4 2} (h : Rch c c') (h' : Settles c') : Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 4 2} (h : Halts machine c) : Settles c :=
  Rank.reaches_settled_of_halts machineClosed machine c h

theorem ones_snoc (n : Nat) (u : List (Fin 2)) : ones (n + 1) ++ u = ones n ++ I :: u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show I :: (ones (n + 1) ++ u) = I :: (ones n ++ I :: u)
    rw [ih]

/-- `A` on the first cell of `w` (the rest of `w` to its left), `R` to its right. -/
def Ar (w R : List (Fin 2)) : Config 4 2 := .running sA ⟨w.tail, hd0 w, R⟩

/-- `D` on the first cell of `v` (the rest of `v` to its right), `l` to its left. -/
def Dc (l v : List (Fin 2)) : Config 4 2 := .running sD ⟨l, hd0 v, v.tail⟩

/-- A cell of a word. -/
def cell : Bool → Fin 2
  | true => I
  | false => O

/-- A word as a half-tape. -/
abbrev tp (w : List Bool) : List (Fin 2) := w.map cell

/-- A turnaround: `A` on the first cell of `w`, with the marker `1` and then `Z` to its right
    (`Z` starts with the marker's `0`). -/
def K (w : List Bool) (Z : List (Fin 2)) : Config 4 2 := Ar (tp w) (I :: Z)

/-- A segment `[a₁, …, a_m]` of neon's stack after the marker: `0 1^{a₁+1} … 0 1^{a_m+1}`; a
    `0` closes it. -/
def segw : List Nat → List (Fin 2)
  | [] => []
  | a :: s => O :: ones (a + 1) ++ segw s

/-- What popping a segment adds to the word: `0 0 1^a` for each entry. -/
def ptail : List Nat → List Bool → List Bool
  | [], w => w
  | a :: s, w => ptail s (os a ++ false :: false :: w)

theorem tp_os (k : Nat) (w : List Bool) : tp (os k ++ w) = ones k ++ tp w := by
  simp [tp, List.map_replicate, cell]

theorem tp_zs (k : Nat) (w : List Bool) : tp (zs k ++ w) = zeros k ++ tp w := by
  simp [tp, List.map_replicate, cell]

/-! ### The walk in `A`

On `0` it writes `1`; on the `1` of `0 0 1` it writes `0`, `B` writes `0` and `C` writes `1`.
It turns on `1 1`, halts on `1 0 1`, and closes off the far end. -/

theorem walk_a (L R : List (Fin 2)) : Rch (Ar (O :: L) R) (Ar L (I :: R)) :=
  rch_run 1 (by cases L <;> rfl)

theorem walk_zs (k : Nat) (L : List Bool) (R : List (Fin 2)) :
    Rch (Ar (tp (zs k ++ L)) R) (Ar (tp L) (ones k ++ R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    refine rch_trans (walk_a _ R) ?_
    rw [ones_snoc]
    exact ih (I :: R)

theorem walk_b (L R : List (Fin 2)) : Rch (Ar (I :: O :: O :: L) R) (Ar L (I :: O :: O :: R)) :=
  rch_run 3 (by cases L <;> rfl)

/-- The turn: `1 1` under the walk becomes `0 0`, and `D` starts on the second. -/
theorem turn_w (v R : List (Fin 2)) : Rch (Ar (I :: I :: v) R) (Dc (O :: v) (O :: R)) :=
  rch_run 2 (by cases v <;> rfl)

/-- `1 0 1` under the walk halts. -/
theorem halt_w (v R : List (Fin 2)) : Halts machine (Ar (I :: O :: I :: v) R) :=
  ⟨3, by cases v <;> rfl⟩

/-- `A` on a blank with only blanks to its left is in the closed set. -/
theorem closed0 (R : List (Fin 2)) : Settles (Ar [] R) := by
  refine ⟨0, ?_⟩
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR R < 2 := machineClosed.classR_lt hR hdR R
  have key : ∀ b : Fin 2, machineClosed.nonhalt 0 0 0 b.val = true := by decide +kernel
  exact key ⟨_, hr⟩

theorem closed1 (R : List (Fin 2)) : Settles (Ar [I] R) :=
  settles_of_rch (rch_run 3 rfl) (closed0 (I :: O :: O :: R))

theorem closed2 (R : List (Fin 2)) : Settles (Ar [I, O] R) :=
  settles_of_rch (rch_run 3 rfl) (closed0 (I :: O :: O :: R))

/-! ### The sweep in `D`

`D` skips a `1`; on `0 1` it zeroes the `1` (through `B`) and goes on; on `0 0` it turns
around: `D 0RB`, `B 0LC`, `C 1LA` write `1 0` and put `A` to their left. -/

theorem sw1 (l v : List (Fin 2)) : Rch (Dc l (I :: v)) (Dc (I :: l) v) :=
  rch_run 1 (by cases v <;> rfl)

theorem sw0 (l v : List (Fin 2)) : Rch (Dc l (O :: I :: v)) (Dc (O :: O :: l) v) :=
  rch_run 2 (by cases v <;> rfl)

theorem swOnes (a : Nat) (l X : List (Fin 2)) : Rch (Dc l (ones a ++ X)) (Dc (ones a ++ l) X) := by
  induction a generalizing l with
  | zero => exact ⟨0, rfl⟩
  | succ a ih =>
    refine rch_trans (sw1 l _) ?_
    rw [ones_snoc a l]
    exact ih (I :: l)

theorem swRun (a : Nat) (l X : List (Fin 2)) :
    Rch (Dc l (O :: ones (a + 1) ++ X)) (Dc (ones a ++ O :: O :: l) X) :=
  rch_trans (sw0 l (ones a ++ X)) (swOnes a _ X)

theorem swSeg (seg : List Nat) (w : List Bool) (X : List (Fin 2)) :
    Rch (Dc (tp w) (segw seg ++ X)) (Dc (tp (ptail seg w)) X) := by
  induction seg generalizing w with
  | nil => exact ⟨0, rfl⟩
  | cons a s ih =>
    rw [segw, List.append_assoc]
    refine rch_trans (swRun a _ _) ?_
    have e : ones a ++ O :: O :: tp w = tp (os a ++ false :: false :: w) := by
      rw [tp_os]; rfl
    rw [e]
    exact ih _

/-- The turnaround. -/
theorem back (l Z : List (Fin 2)) (hZ : hd0 Z = O) :
    Rch (Dc l (O :: Z)) (Ar l (I :: O :: Z.tail)) := by
  match Z, hZ with
  | [], _ => exact rch_run 3 (by cases l <;> rfl)
  | ⟨0, _⟩ :: Z, _ => exact rch_run 3 (by cases l <;> rfl)

/-- Walking a `0 0 1` token pushes an empty segment and puts the trailing blanks, now ones, in
    front of the segment below. -/
theorem walk_tok (k : Nat) (y : List Bool) (seg : List Nat) (Z : List (Fin 2)) :
    Rch (K (zs k ++ true :: false :: false :: y) (segw seg ++ O :: Z))
      (K y (segw [] ++ O :: (segw (k :: seg) ++ O :: Z))) := by
  unfold K
  refine rch_trans (walk_zs k _ _) ?_
  refine rch_trans (walk_b (tp y) _) ?_
  have e : segw [] ++ O :: (segw (k :: seg) ++ O :: Z) = O :: O :: (ones k ++ I :: (segw seg ++ O :: Z)) := by
    simp only [segw, List.nil_append, List.cons_append, List.append_assoc]
    rw [ones_snoc]
  rw [e]
  exact ⟨0, rfl⟩

/-- The bridge: a run of the rule from `zs k ++ w` is a run of the machine from the
    turnaround, whatever segment and stack lie below. -/
theorem Run.machine {k : Nat} {w : List Bool} {o : Option (List Bool)} (h : Run k w o) :
    ∀ (seg : List Nat) (Z : List (Fin 2)), hd0 Z = O →
      (o = none → Settles (K (zs k ++ w) (segw seg ++ O :: Z))) ∧
      (∀ w', o = some w' →
        Rch (K (zs k ++ w) (segw seg ++ O :: Z)) (K (ptail seg w') (O :: Z.tail))) := by
  induction h with
  | zero _ ih => intro seg Z hZ; rw [← zs_succ]; exact ih seg Z hZ
  | turn k v =>
    intro seg Z hZ
    refine ⟨fun h => (nomatch h), fun w' h => ?_⟩
    cases h
    unfold K
    refine rch_trans (walk_zs k _ _) ?_
    refine rch_trans (turn_w (tp v) _) ?_
    rw [show O :: (ones k ++ I :: (segw seg ++ O :: Z)) = O :: ones (k + 1) ++ (segw seg ++ O :: Z)
      by rw [List.cons_append, ones_snoc]]
    refine rch_trans (swRun k _ _) ?_
    rw [show ones k ++ O :: O :: O :: tp v = tp (os k ++ false :: false :: false :: v) by
      rw [tp_os]; rfl]
    exact rch_trans (swSeg seg _ _) (back _ Z hZ)
  | @tok k y y₁ y₂ _ _ ih₁ ih₂ =>
    intro seg Z hZ
    refine ⟨fun h => (nomatch h), fun w' h => ?_⟩
    cases h
    refine rch_trans (walk_tok k y seg Z) ?_
    exact rch_trans ((ih₁ [] _ rfl).2 y₁ rfl) ((ih₂ (k :: seg) Z hZ).2 y₂ rfl)
  | @tokS k y _ ih₁ =>
    intro seg Z _
    exact ⟨fun _ => settles_of_rch (walk_tok k y seg Z) ((ih₁ [] _ rfl).1 rfl),
      fun _ h => nomatch h⟩
  | @tokS' k y y₁ _ _ ih₁ ih₂ =>
    intro seg Z hZ
    exact ⟨fun _ => settles_of_rch (walk_tok k y seg Z)
      (settles_of_rch ((ih₁ [] _ rfl).2 y₁ rfl) ((ih₂ (k :: seg) Z hZ).1 rfl)),
      fun _ h => nomatch h⟩
  | halt k v =>
    intro seg Z _
    exact ⟨fun _ => settles_of_rch (walk_zs k _ _) (settles_of_halts (halt_w (tp v) _)),
      fun _ h => nomatch h⟩
  | close0 k =>
    intro seg Z _
    exact ⟨fun _ => settles_of_rch (walk_zs k [] _) (closed0 _), fun _ h => nomatch h⟩
  | close1 k =>
    intro seg Z _
    exact ⟨fun _ => settles_of_rch (walk_zs k [true] _) (closed1 _), fun _ h => nomatch h⟩
  | close2 k =>
    intro seg Z _
    exact ⟨fun _ => settles_of_rch (walk_zs k [true, false] _) (closed2 _),
      fun _ h => nomatch h⟩

/-- Every turnaround at the right frontier settles. -/
theorem settles_K (w : List Bool) : Settles (K w [O]) := by
  have ha := acc_all w
  induction ha with
  | intro w _ ih =>
    obtain ⟨o, h⟩ := run_total w
    have hm := Run.machine h [] [] rfl
    cases o with
    | none => exact hm.1 rfl
    | some w' => exact settles_of_rch (hm.2 w' rfl) (ih w' h)

theorem exists_tp : ∀ l : List (Fin 2), ∃ w, tp w = l
  | [] => ⟨[], rfl⟩
  | x :: l => by
    obtain ⟨w, hw⟩ := exists_tp l
    match x with
    | ⟨0, _⟩ => exact ⟨false :: w, by simp [tp, cell] at hw ⊢; exact hw⟩
    | ⟨1, _⟩ => exact ⟨true :: w, by simp [tp, cell] at hw ⊢; exact hw⟩

theorem settles_ar (l : List (Fin 2)) : Settles (Ar l [I, O]) := by
  obtain ⟨w, rfl⟩ := exists_tp l
  exact settles_K w

/-! ## From the frontier -/

theorem settles_congr {c c' : Config 4 2} (h : Config.Same c c') : Settles c ↔ Settles c' :=
  Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine h

theorem zeros_same (j : Nat) : SameCells (zeros j) [] := sameCells_append_replicate [] j

/-- Every configuration on a blank with only blanks to its right settles: `D 0RB`, `B 0LC`,
    `C 1LA` (or `A 1LA`, or `C 1LA` alone) reach a turnaround; from `B`, `C` halts on a `1`. -/
theorem frontier (q : Fin 4) (l : List (Fin 2)) (j : Nat) :
    Settles (.running q ⟨l, O, zeros j⟩) := by
  have h1 : SameCells (zeros j) [O] := (zeros_same j).trans (zeros_same 1).symm
  match q with
  | ⟨0, _⟩ =>
    refine (settles_congr (c := .running sA ⟨l, O, zeros j⟩) (c' := .running sA ⟨l, O, [O]⟩) ⟨rfl, rfl, SameCells.refl _, h1⟩).2 ?_
    exact settles_of_rch (rch_run 1 (by cases l <;> rfl)) (settles_ar l)
  | ⟨1, _⟩ =>
    refine (settles_congr (c := .running sB ⟨l, O, zeros j⟩) (c' := .running sB ⟨l, O, []⟩) ⟨rfl, rfl, SameCells.refl _,
      zeros_same j⟩).2 ?_
    match l with
    | [] => exact settles_of_rch (rch_run 2 rfl) (settles_ar [])
    | ⟨1, _⟩ :: l => exact settles_of_halts ⟨2, rfl⟩
    | ⟨0, _⟩ :: l => exact settles_of_rch (rch_run 2 (by cases l <;> rfl)) (settles_ar l)
  | ⟨2, _⟩ =>
    refine (settles_congr (c := .running sC ⟨l, O, zeros j⟩) (c' := .running sC ⟨l, O, [O]⟩) ⟨rfl, rfl, SameCells.refl _, h1⟩).2 ?_
    exact settles_of_rch (rch_run 1 (by cases l <;> rfl)) (settles_ar l)
  | ⟨3, _⟩ =>
    refine (settles_congr (c := .running sD ⟨l, O, zeros j⟩) (c' := .running sD ⟨l, O, []⟩) ⟨rfl, rfl, SameCells.refl _,
      zeros_same j⟩).2 ?_
    exact settles_of_rch (rch_run 3 (by cases l <;> rfl)) (settles_ar l)

/-! ## The decider -/

/-- The right half-tapes of class 0 are the blank ones. -/
theorem blank_of_classR : ∀ R : List (Fin 2), machineClosed.classR R = 0 → R = zeros R.length
  | [], _ => rfl
  | x :: R, h => by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR R < 2 := machineClosed.classR_lt hR hdR R
    have key : ∀ (b : Fin 2) (x : Fin 2), machineClosed.dR b.val x.val = 0 → b.val = 0 ∧ x = O := by
      decide +kernel
    obtain ⟨hb, hx⟩ := key ⟨_, hr⟩ x h
    subst hx
    exact congrArg (O :: ·) (blank_of_classR R hb)

/-- The classes `machineExempt` marks: a blank under the head, the right half-tape of
    class 0. -/
theorem machineExempt_spec : ∀ (a : Fin 4) (q : Fin 4) (s : Fin 2) (b : Fin 2),
    machineExempt a.val q.val s.val b.val = true → s = O ∧ b.val = 0 := by
  decide +kernel

/-- Every configuration in a class of `machineExempt` halts or enters the closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (hin : (machineClosed.mark machineExempt).inN q t = true) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q t) := by
  rw [Mitm.mark_inN] at hin
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 4 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 2 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨hs, hb⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ hin
  cases t with
  | mk l hd r =>
    have hs' : hd = O := hs
    subst hs'
    have e : (⟨l, O, r⟩ : Tape 2) = ⟨l, O, zeros r.length⟩ :=
      congrArg (Tape.mk l O) (blank_of_classR r hb)
    rw [e]
    exact frontier q l r.length

/-- `machine` is the table of code 3,746,295,269, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 3746295269 := by decide +kernel

/-- Run `machine` until it halts or enters the closed set. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `1LA0LB_0LC0RD_1LA---_0RB1RD` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machine_decided_of_exempt exempt_settles

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 3746295269) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Counters.NestedAT1
