import Decidability.M4N2.Counters.NestedAT2Word

/-!
# AT2: the big step of a 0-ending word

A 0-ending word is `U 0^t` (tape order) with `t ≥ 1` and `U` empty or 1-ending; nearest cell
first it is `zs t ++ u`. Its next frontier word is `F(U 0^t) = G(U) 1^(t-1) 00 = X 00 1^(t-1) 00`,
where `X = V 0` if `U = V 11` and `X = F(Y)` if `U = Y 001` (`Xr`; `U = Y 101` halts). The tail
`00 1^r 00` then collapses (Gemini's proof of the 0-ending half, `consult-neon-at2c.md`): for
`r ≥ 2` one visit gives `Z(r - 2) T` with `Z(m) = X 00 1^m 0`, five visits take `Z(m + 6)` to
`Z(m) G_0 T`, and `Z(0)`, …, `Z(5)` end in `X 0^3`, `F(X) 0^4`, `X 0^7`, `F(X) 0^7 T`, `X 0^10 T`,
`F(X) G_0 T`. Tails `T` and `G_0` at the near end do not change whether the orbit stops
(`stops_tB`, `stops_g0`), so the orbit of `U 0^t` stops if the orbit of one word does, which
depends on `X` and on `t` only through its class (`cls t`: `t = 1`, `t = 2`, or `(t - 3) mod 6`):
`stops_big`. Each identity is proved by evaluating the rules with `X` unknown.
-/

namespace Decidability.M4N2.Counters.NestedAT2

abbrev zs (k : Nat) : List Bool := List.replicate k false
abbrev os (k : Nat) : List Bool := List.replicate k true

/-- `F` iterated, stopping at the first `.stop`. -/
def Fi : Nat → List Bool → Res
  | 0, w => .word w
  | k + 1, w => (F w).bind (Fi k)

theorem stops_of_Fi : ∀ (k : Nat) (w : List Bool), StopsR (Fi k w) → Stops w
  | 0, _, h => h
  | k + 1, w, h => by
    apply stops_of_F
    cases hF : F w with
    | word c => rw [Fi, hF] at h; exact stops_of_Fi k c h
    | stop => trivial
    | fuel => exact absurd hF (F_ne_fuel w)

/-- `X` of `U`: `V 0` if `U = V 11`, `F(Y)` if `U = Y 001`, nothing otherwise. -/
def Xr : List Bool → Res
  | true :: true :: v => .word (false :: v)
  | true :: false :: false :: y => F y
  | _ => .stop

/-- `U` is empty or ends in `1` (tape order). -/
def Valid : List Bool → Prop
  | [] => True
  | b :: _ => b = true

theorem G_zs (u : List Bool) : ∀ j, G (zs j ++ u) = (G u).map (os j ++ ·)
  | 0 => by
    simp only [List.replicate_zero, List.nil_append]
    cases G u <;> rfl
  | j + 1 => by
    rw [show zs (j + 1) ++ u = false :: (zs j ++ u) from rfl, G_zero, G_zs u j]
    cases G u <;> rfl

theorem G_Xr : ∀ (u : List Bool), Valid u → G u = (Xr u).map (fun x => false :: false :: x)
  | [], _ => rfl
  | [true], _ => rfl
  | [true, false], _ => rfl
  | true :: true :: v, _ => by simp [Xr]
  | true :: false :: true :: y, _ => by simp [Xr]
  | true :: false :: false :: y, _ => by simp [Xr]
  | false :: _, h => absurd h (by simp [Valid])

/-- `00 1^r 00`, which is its own reverse. -/
def bB (r : Nat) : List Bool := false :: false :: (os r ++ [false, false])

/-- `Z(m) = X 00 1^m 0`, nearest cell first. -/
def zZ (m : Nat) (x : List Bool) : List Bool := false :: (os m ++ false :: false :: x)

theorem F_big (t : Nat) (u : List Bool) (hu : Valid u) :
    F (zs (t + 1) ++ u) = (Xr u).map (fun x => bB t ++ x) := by
  rw [show zs (t + 1) ++ u = false :: (zs t ++ u) from rfl, F_zero, G_zs, G_Xr u hu]
  cases Xr u <;> simp [bB]

theorem F_bB (s : Nat) (x : List Bool) : F (bB (s + 2) ++ x) = .word (tB ++ zZ s x) := by
  simp [bB, zZ, tB, List.replicate_succ]

theorem Fi_zZ (m : Nat) (x : List Bool) : Fi 5 (zZ (m + 6) x) = .word (tB ++ (g0 ++ zZ m x)) := by
  simp [Fi, zZ, tB, g0, List.replicate_succ]

theorem F_z1 (x : List Bool) : F (zZ 1 x) = (F x).map (zs 4 ++ ·) := by
  simp [zZ, List.replicate_succ]

theorem F_z2 (x : List Bool) : F (zZ 2 x) = .word (zs 7 ++ x) := by
  simp [zZ, List.replicate_succ]

theorem Fi_z3 (x : List Bool) : Fi 4 (zZ 3 x) = (F x).map (fun c => tB ++ (zs 7 ++ c)) := by
  simp [Fi, zZ, tB, List.replicate_succ]

theorem Fi_z4 (x : List Bool) : Fi 4 (zZ 4 x) = .word (tB ++ (zs 10 ++ x)) := by
  simp [Fi, zZ, tB, List.replicate_succ]

theorem Fi_z5 (x : List Bool) : Fi 5 (zZ 5 x) = (F x).map (fun c => tB ++ (g0 ++ c)) := by
  simp [Fi, zZ, tB, g0, List.replicate_succ]

/-! ## Classes -/

/-- The class of `t ≥ 1`: `0` for `t = 1`, `1` for `t = 2`, `2 + (t - 3) % 6` for `t ≥ 3`. -/
def cls : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | t + 3 => 2 + t % 6

/-- Whether the word of a class is `F(X) 0^k` (otherwise `X 0^k`). -/
def kF : Nat → Bool
  | 3 => true
  | 5 => true
  | 7 => true
  | _ => false

/-- The zeros `k` of a class. -/
def kK : Nat → Nat
  | 0 => 4
  | 1 => 0
  | 2 => 3
  | 3 => 4
  | 4 => 7
  | 5 => 7
  | 6 => 10
  | _ => 0

/-- The word whose orbit decides that of `U 0^t`, from `X` and the class of `t`. -/
def tgt (c : Nat) (x : List Bool) : Res :=
  if kF c then (F x).map (zs (kK c) ++ ·) else .word (zs (kK c) ++ x)

theorem stops_zZ (x : List Bool) : ∀ (q j : Nat), j < 6 → StopsR (tgt (2 + j) x) →
    Stops (zZ (6 * q + j) x)
  | 0, 0, _, h => h
  | 0, 1, _, h => by
    apply stops_of_F
    rw [show 6 * 0 + 1 = 1 from rfl, F_z1]
    exact h
  | 0, 2, _, h => by
    apply stops_of_F
    rw [show 6 * 0 + 2 = 2 from rfl, F_z2]
    exact h
  | 0, 3, _, h => by
    apply stops_of_Fi 4
    rw [show 6 * 0 + 3 = 3 from rfl, Fi_z3]
    have := stopsR_tB h
    simpa [tgt, kF, kK] using this
  | 0, 4, _, h => by
    apply stops_of_Fi 4
    rw [show 6 * 0 + 4 = 4 from rfl, Fi_z4]
    exact stops_tB h
  | 0, 5, _, h => by
    apply stops_of_Fi 5
    rw [show 6 * 0 + 5 = 5 from rfl, Fi_z5]
    have := stopsR_tB (stopsR_g0 h)
    simpa [tgt, kF, kK] using this
  | 0, j + 6, hj, _ => absurd hj (by omega)
  | q + 1, j, hj, h => by
    rw [show 6 * (q + 1) + j = (6 * q + j) + 6 by omega]
    apply stops_of_Fi 5
    rw [Fi_zZ]
    exact stops_tB (stops_g0 (stops_zZ x q j hj h))

theorem stops_collapse (x : List Bool) : ∀ t, StopsR (tgt (cls (t + 1)) x) → Stops (bB t ++ x)
  | 0, h => h
  | 1, h => stops_tB h
  | s + 2, h => by
    apply stops_of_F
    rw [F_bB]
    apply stops_tB
    have e : zZ s x = zZ (6 * (s / 6) + s % 6) x := by rw [Nat.div_add_mod]
    rw [e]
    exact stops_zZ x (s / 6) (s % 6) (Nat.mod_lt _ (by decide)) h

/-- The orbit of `U 0^(t+1)` stops if that of its class's word does. -/
theorem stops_big (t : Nat) (u : List Bool) (hu : Valid u)
    (h : StopsR ((Xr u).bind (tgt (cls (t + 1))))) : Stops (zs (t + 1) ++ u) := by
  apply stops_of_F
  rw [F_big t u hu]
  cases hx : Xr u with
  | word x => rw [hx] at h; exact stops_collapse x t h
  | stop => trivial
  | fuel => rw [hx] at h; exact h.elim

theorem Xr_len {u x : List Bool} (h : Xr u = .word x) : x.length + 1 = u.length := by
  match u, h with
  | true :: true :: v, h =>
    simp only [Xr, Res.word.injEq] at h; subst h; simp
  | true :: false :: false :: y, h =>
    have := F_len h; simp only [List.length_cons]; omega
  | [], h | [true], h | [true, false], h | true :: false :: true :: _, h => simp [Xr] at h
  | false :: _, h => simp [Xr] at h

theorem tgt_len {c : Nat} {x y : List Bool} (h : tgt c x = .word y) :
    y.length = x.length + kK c + (if kF c then 2 else 0) := by
  unfold tgt at h
  cases hk : kF c with
  | false =>
    rw [hk] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Res.word.injEq] at h
    subst h; simp; omega
  | true =>
    rw [hk] at h
    simp only [↓reduceIte] at h
    cases hF : F x with
    | word f =>
      rw [hF] at h
      simp only [Res.map_word, Res.word.injEq] at h
      subst h
      have := F_len hF
      simp; omega
    | stop => rw [hF] at h; simp at h
    | fuel => exact absurd hF (F_ne_fuel x)

end Decidability.M4N2.Counters.NestedAT2
