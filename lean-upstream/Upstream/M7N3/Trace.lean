import Universality.M7N3
import UTMs.Binary13.Sampling

/-!
# Sampling a queue with two short appendants

A transcript specifies the bits read and written in one interval. The
first parameter is the current parity of the queue. Every sample resets
that parity to zero. A transcript starting at parity zero can therefore
be programmed by cuts at which we specify the prefix parity.

During shutdown we may start consuming the very bits being emitted.
`Trace.run` covers this case by requiring either sufficient input or
survival of the run.
-/

namespace Upstream.M7N3

open List UTMs Utmost.M7N3
open Utmost

abbrev Word := List Bool
abbrev tick := Utmost.M7N3.next

def raw (ts : Word) := ts.flatMap token

@[simp] theorem raw_nil : raw [] = [] := rfl
@[simp] theorem raw_cons (b : Bool) (ts : Word) : raw (b :: ts) = token b ++ raw ts := rfl
@[simp] theorem raw_append (x y : Word) : raw (x ++ y) = raw x ++ raw y := flatMap_append
@[simp] theorem parity_raw (ts : Word) : parity (raw ts) = parity ts := by
  induction ts with
  | nil => rfl
  | cons b ts ih => rw [raw_cons, parity_append, parity_token, ih, parity]

def phase (x : Word) (i : ℕ) := parity (x.take i)

theorem phase_left (x y : Word) {i : ℕ} (h : i ≤ x.length) :
    phase (x ++ y) i = phase x i := by rw [phase,take_append_of_le_length h]; rfl

theorem phase_right (x y : Word) (i : ℕ) :
    phase (x ++ y) (x.length+i) = (parity x ^^ phase y i) := by
  rw [phase,take_add,take_left,drop_left,parity_append]; rfl

inductive Trace : Bool → Word → Word → Word → Prop
  | nil : Trace false [] [] []
  | pop {a b : Bool} {cs x y : Word} : Trace (a ^^ b) cs x y →
      Trace a (true :: cs) (b :: x) y
  | emit {a b : Bool} {cs x y : Word} : Trace false cs x y →
      Trace a (false :: cs) (b :: x) (token (a ^^ b) ++ y)

namespace Trace

variable {a : Bool} {cs x y w v : Word}

theorem size (h : Trace a cs x y) : cs.length = x.length := by
  induction h <;> simp_all only [length_cons]

theorem join {ds u z : Word} (h : Trace a cs x y) (g : Trace false ds u z) :
    Trace a (cs ++ ds) (x ++ u) (y ++ z) := by
  induction h with
  | nil => exact g
  | pop _ ih => exact ih.pop
  | emit _ ih => rw [append_assoc]; exact ih.emit

theorem run (h : Trace a cs x y) (ds : Word) (hw : parity w = a)
    (he : w ++ y = x ++ v)
    (hs : x.length ≤ w.length ∨ ¬ Opt.Halts tick (cs ++ ds, w)) :
    Opt.runFor tick cs.length (cs ++ ds, w) = some (ds ++ cs, v) := by
  induction h generalizing w ds with
  | nil => simp only [length_nil, Opt.runFor, append_nil, nil_append] at he ⊢; rw [he]
  | @pop a b cs x y h ih =>
    cases w with
    | nil =>
      rcases hs with hs | hs
      · simp at hs
      · exact False.elim (hs (Opt.halts_now rfl))
    | cons c w =>
      rw [cons_append,cons_append,cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      have hp : parity w = (a ^^ c) := by rw [← hw,parity]; simp [Bool.xor_comm]
      have ht : tick ((true :: cs) ++ ds,c :: w) = some (cs ++ ds ++ [true],w) := rfl
      rw [length_cons,Opt.runFor,ht,Option.bind_some,append_assoc]
      rw [append_assoc] at ht
      refine (append_assoc ds [true] cs) ▸ ih (ds ++ [true]) hp he ?_
      rcases hs with hs | hs
      · exact .inl (by simpa using hs)
      · exact .inr (fun hh => hs (Opt.halts_of_reaches (.single ht) hh))
  | @emit a b cs x y h ih =>
    cases w with
    | nil =>
      rcases hs with hs | hs
      · simp at hs
      · exact False.elim (hs (Opt.halts_now rfl))
    | cons c w =>
      rw [cons_append,cons_append,cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      have hp : (a ^^ c) = parity w := by rw [← hw,parity]; simp [Bool.xor_comm]
      rw [hp, ← append_assoc] at he
      have ht : tick ((false :: cs) ++ ds,c :: w) =
          some (cs ++ ds ++ [false],w ++ token (parity w)) := rfl
      rw [length_cons,Opt.runFor,ht,Option.bind_some,append_assoc]
      rw [append_assoc] at ht
      refine (append_assoc ds [false] cs) ▸ ih (ds ++ [false])
        (by rw [parity_append,parity_token,Bool.xor_self]) he ?_
      rcases hs with hs | hs
      · left; simp only [length_append, length_cons] at hs ⊢; omega
      · exact .inr (fun hh => hs (Opt.halts_of_reaches (.single ht) hh))

end Trace

/-- The last deletion in every nonempty group also samples. -/
def group : ℕ → Word
  | 0 => []
  | k+1 => replicate k true ++ [false]

def code (ks : List ℕ) := ks.flatMap group

theorem code_size (ks : List ℕ) : (code ks).length = ks.sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change (group k ++ code ks).length = _
    rw [length_append, ih, sum_cons]
    cases k <;> simp [group]

theorem group_trace (a : Bool) {x : Word} (h : x ≠ []) :
    Trace a (group x.length) x (token (a ^^ parity x)) := by
  induction x generalizing a with
  | nil => contradiction
  | cons b x ih =>
    cases x with
    | nil =>
      rw [parity, parity, Bool.xor_false]
      simpa [group] using (Trace.emit (a := a) (b := b) Trace.nil)
    | cons c x =>
      rw [parity, ← Bool.xor_assoc]
      simpa [group, replicate_succ] using (ih (a ^^ b) (by simp)).pop (b := b) (a := a)

/-- Upstream counts zero bits and uses different tokens. Its partition
theorem still applies because the short token has odd parity in both systems. -/
theorem counted (x : Word) : Binary13.zeros (x.map (!·)) = parity x := by
  induction x <;> simp_all [Binary13.zeros, parity]

theorem short_count (y : Word) : Binary13.zeros (Binary13.raw y) = parity y := by
  induction y <;> simp_all [Binary13.zeros, parity]

theorem translate {ks : List ℕ} {x y : Word} (h : Binary13.Reads ks x y) :
    Trace false (code ks) (x.map (!·)) (raw y) := by
  induction h with
  | nil => exact Trace.nil
  | @cons u v ts ks hn _ ih =>
    have g := group_trace false (x := u.map (!·)) (by simpa using hn)
    have h' : parity (u.map (!·)) = Binary13.zeros u := by
      simpa [Function.comp_def] using (counted (u.map (!·))).symm
    rw [length_map, Bool.false_xor, h'] at g
    rw [map_append]
    exact g.join ih

abbrev Probes := Binary13.Probes

theorem sample {m L : ℕ} (p : Probes m L) (hm : 0 < m) {x ts : Word}
    (hx : x.length = L) (ht : ts.length = m) (hz : parity x = parity ts)
    (h : ∀ i, i+1 < m → phase x (p.cut i) = phase ts (i+1)) :
    Trace false (code p.groups) x (raw ts) := by
  have g : Binary13.Reads p.groups (x.map (!·)) ts := by
    refine p.reads hm _ _ (by simpa using hx) ht (by rw [counted,short_count,hz]) ?_
    intro i hi
    rw [Binary13.phase, ← map_take, counted, Binary13.signature, short_count]
    exact h i hi
  simpa [Function.comp_def] using translate g

end Upstream.M7N3
