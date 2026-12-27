import Utmost.CounterToWord.Output

/-!
# One packet, one pass over the word program

The program `T.program` has `period` sites: `before = 140 * h` empty ones,
the `samples` sites `T.sites` with fifteen empty sites after each, and empty
sites to the end. Its price is `256 * h = 2 ^ costExp` (`program_cost`).

A packet `x` is a full period of bits, `T.Packet x w`. Only the bits at the
sample sites, at `before + 16 * i`, carry information: they are `T.code x`.
The bits before, between and after are ignored, so one pass of the program
over any such `w` appends `T.raw x` (`read_packet`). `T.packet x` is the
packet with `false` everywhere else (`packet_ok`).

Fewer than 18 units of bits with no packet before them fall on the first
empty sites and drain (`drain_pad`).

Port of `UTMs/Binary14/Packet.lean` in `haskallcurry/UTMs`.
-/

namespace Utmost

namespace CounterQueue

namespace Table

open List WordQueue

variable {α : Type} (T : Table α)

/-- The number of empty sites before the first sample site. -/
def before : Nat := 140 * T.h

/-- The number of empty sites after the last sample site and its fifteen. -/
def afterSize : Nat := T.period - T.before - 16 * T.samples

theorem sizes : T.before + 16 * T.samples + T.afterSize = T.period := by
  have := T.samples_fit
  rw [afterSize, before, period]; omega

variable [DecidableEq α]

/-- The word queue program of the table. -/
def program : Program := pad T.before ++ sparse T.sites ++ pad T.afterSize

theorem program_length : T.program.length = T.period := by
  rw [program, length_append, length_append, length_pad, length_pad,
    length_sparse, sites_length, sizes]

/-- The price of the program is a power of two. -/
theorem program_cost : price T.program = 2 ^ T.costExp := by
  rw [price, program_length, program, flatten_append, flatten_append, flatten_pad,
    flatten_pad, flatten_sparse, nil_append, append_nil, sites_cost, period, ← cost_power]
  omega

/-- The word `w` is a packet `x`: a period of bits whose sample sites hold
    the code of `x`. -/
def Packet (x : α) (w : Word) : Prop :=
  w.length = T.period ∧ ∀ i < T.samples, w[T.before + 16 * i]? = (T.code x)[i]?

/-- One pass of the program over a packet appends its output. -/
theorem read_packet {x : α} {w : Word} (hv : T.Packet x w) :
    Reads T.program w (T.raw x) := by
  obtain ⟨hl, he⟩ := hv
  have hs := T.sizes
  let left := w.take T.before
  let mid := (w.drop T.before).take (16 * T.samples)
  let right := (w.drop T.before).drop (16 * T.samples)
  have hl' : left.length = T.before := by
    unfold left
    rw [length_take, Nat.min_eq_left (by omega)]
  have hm : mid.length = 16 * T.samples := by
    simp only [mid, length_take, length_drop]
    omega
  have hr : right.length = T.afterSize := by
    simp only [right, length_drop]
    omega
  have hmid := (T.read_sites x).sparse_run mid (by rw [code_length, hm]) (by
    intro i hi
    rw [code_length] at hi
    simp only [mid, getElem?_take, show 16 * i < 16 * T.samples by omega, ↓reduceIte,
      getElem?_drop]
    exact he i hi)
  have h := ((read_pad left).append hmid).append (read_pad right)
  rw [hl', hr, nil_append, append_nil, append_assoc (as := left)] at h
  simp only [left, mid, right, take_append_drop] at h
  exact h

/-- The packet `x` as bits: its code at the sample sites, `false`
    elsewhere. -/
def packet (x : α) : Word :=
  replicate T.before false ++ (T.code x).flatMap (fun b => b :: replicate 15 false) ++
    replicate T.afterSize false

theorem packet_ok (x : α) : T.Packet x (T.packet x) := by
  let f := fun b : Bool => b :: replicate 15 false
  have hl (b) : (f b).length = 16 := rfl
  constructor
  · rw [packet, length_append, length_append, length_replicate, length_replicate,
      uniform_length hl, code_length, sizes]
  · intro i hi
    have hu : i < (T.code x).length := by rw [code_length]; exact hi
    have hsplit : T.code x = (T.code x).take i ++ (T.code x)[i] :: (T.code x).drop (i + 1) := by
      rw [← drop_eq_getElem_cons hu, take_append_drop]
    rw [packet, getElem?_eq_getElem hu]
    conv => lhs; pattern T.code x; rw [hsplit]
    rw [flatMap_append, flatMap_cons, append_assoc, append_assoc,
      getElem?_append_right (by rw [length_replicate]; omega), length_replicate,
      Nat.add_sub_cancel_left, append_assoc,
      getElem?_append_right
        (by rw [uniform_length hl, length_take, Nat.min_eq_left (Nat.le_of_lt hu)]
            exact Nat.le_refl _),
      uniform_length hl, length_take, Nat.min_eq_left (Nat.le_of_lt hu), Nat.sub_self]
    rfl

/-- Fewer than 18 units of bits, with no packet before them, drain. -/
theorem drain_pad {q : Nat} (hq : q < 18) {xs : Word} (h : xs.length = q * T.unitSize) :
    Opt.Halts WordQueue.tick ⟨T.program, xs⟩ := by
  have he : xs.length ≤ T.before := by
    rw [h, unitSize, before, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hp : pad T.before = pad xs.length ++ pad (T.before - xs.length) := by
    rw [pad, pad, pad, replicate_append_replicate, Nat.add_sub_of_le he]
  rw [program, hp, append_assoc, append_assoc]
  exact skip_pad _ _

end Table

end CounterQueue

end Utmost
