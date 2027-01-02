import Universality.Paired
import Upstream.M7N3.Trace

/-!
# Sampling only between two ones

Each token contributes one zero to the tape. At cut i the effect of
the earlier samples is exactly i mod 2. A safe cut has a tape one on
each side of it. Both sides are part of the proof even if the machine
has begun reading newly printed tokens.
-/

set_option linter.concreteInstances false

namespace Upstream.Paired

open List UTMs Utmost Utmost.Paired
open Utmost.M7N3 (parity parity_append)
open Upstream.M7N3 (Word phase phase_left phase_right Probes)

variable [v : Style]

def raw (ts : Word) := ts.flatMap token

@[simp] theorem raw_nil : raw [] = [] := rfl
@[simp] theorem raw_cons (b : Bool) (ts : Word) : raw (b :: ts) = token b ++ raw ts := rfl
@[simp] theorem raw_append (x y : Word) : raw (x ++ y) = raw x ++ raw y := flatMap_append
theorem good_raw (ts : Word) : Good (raw ts) := by
  induction ts with
  | nil => exact .nil
  | cons b ts ih => exact (good_token b).append ih

omit v in
theorem flip (i : ℕ) : ((i+1)%2 == 1) = !(i%2 == 1) := by
  by_cases h : i%2 = 1
  · simp [h,show (i+1)%2 = 0 by omega]
  · simp [show i%2 = 0 by omega,show (i+1)%2 = 1 by omega]

theorem parity_raw (ts : Word) : parity (raw ts) = (ts.length%2 == 1) := by
  induction ts with
  | nil => rfl
  | cons b ts ih => rw [raw_cons,parity_append,parity_token,Bool.true_xor,ih,length_cons,flip]

def read (x : Word) (i : ℕ) : Option Bool :=
  if x[i-1]? = some false ∧ x[i]? = some false then some (phase x i) else none

omit v in
theorem read_left (x y : Word) {i : ℕ} (h : i < x.length) :
    read (x ++ y) i = read x i := by
  rw [read,read,getElem?_append_left h,getElem?_append_left (by omega : i-1 < x.length),
    phase_left _ _ h.le]

omit v in
theorem read_right (x y : Word) {i : ℕ} (h : 0 < i) :
    read (x ++ y) (x.length+i) = (read y i).map (parity x ^^ ·) := by
  rw [read,read,phase_right,getElem?_append_right (by omega : x.length ≤ x.length+i-1),
    getElem?_append_right (by omega : x.length ≤ x.length+i),
    show x.length+i-1-x.length = i-1 by omega,Nat.add_sub_cancel_left]
  split <;> rfl

def signature (y : Word) : ℕ → Bool
  | 0 => false
  | i+1 => y[i]?.getD false ^^ (i%2 == 1)

omit v in
theorem signature_cons (b : Bool) (ts : Word) (j : ℕ) :
    signature (b :: ts) (j+2) = !signature ts (j+1) := by
  rw [signature, signature, getElem?_cons_succ,flip,Bool.xor_not]

inductive Trace : Bool → Word → Word → Word → Prop
  | nil : Trace false [] [] []
  | pop {a b : Bool} {cs x y : Word} : Trace (a ^^ b) cs x y →
      Trace a (true :: cs) (b :: x) y
  | emit {a : Bool} {cs x y : Word} : Trace (!a) cs (false :: x) y →
      Trace a (false :: cs) (false :: false :: x) (token a ++ y)

namespace Trace

variable {a : Bool} {cs x y w v : Word}

theorem size (h : Trace a cs x y) : cs.length = x.length := by
  induction h <;> simp_all only [length_cons]

theorem prepend (u : Word) (h : Trace (a ^^ parity u) cs x y) :
    Trace a (replicate u.length true ++ cs) (u ++ x) y := by
  induction u generalizing a with
  | nil => rw [parity,Bool.xor_false] at h; exact h
  | cons b u ih =>
    rw [parity,← Bool.xor_assoc] at h
    rw [length_cons,replicate_succ,cons_append,cons_append]
    exact .pop (ih h)

theorem run (h : Trace a cs x y) (ds : Word) (hw : parity w = a)
    (he : w ++ y = x ++ v)
    (hs : x.length ≤ w.length ∨ ¬ Opt.Halts next (cs ++ ds, w)) :
    Opt.runFor next cs.length (cs ++ ds, w) = some (ds ++ cs, v) := by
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
      have ht : next ((true :: cs) ++ ds,c :: w) = some (cs ++ ds ++ [true],w) := rfl
      rw [length_cons,Opt.runFor,ht,Option.bind_some,append_assoc]
      rw [append_assoc] at ht
      refine (append_assoc ds [true] cs) ▸ ih (ds ++ [true]) hp he ?_
      rcases hs with hs | hs
      · exact .inl (by simpa using hs)
      · exact .inr (fun hh => hs (Opt.halts_of_reaches (.single ht) hh))
  | @emit a cs x y h ih =>
    match w with
    | [] | [_] => cases a <;> simp [token] at he
    | b :: c :: w =>
      simp only [cons_append,cons.injEq] at he
      obtain ⟨rfl,rfl,he⟩ := he
      rw [parity,parity,Bool.false_xor,Bool.false_xor] at hw
      subst a
      have ht : next ((false :: cs) ++ ds,false :: false :: w) =
          some (cs ++ ds ++ [false], false :: w ++ token (parity w)) := rfl
      rw [length_cons,Opt.runFor,ht,Option.bind_some,append_assoc]
      rw [append_assoc] at ht
      refine (append_assoc ds [false] cs) ▸ ih (ds ++ [false]) ?_ ?_ ?_
      · simp [parity_append,parity]
      · simp only [cons_append,append_assoc,he]
      · rcases hs with hs | hs
        · left; simp only [length_append, length_cons] at hs ⊢; omega
        · exact .inr (fun hh => hs (Opt.halts_of_reaches (.single ht) hh))

end Trace

variable {m L : ℕ}

def later (p : Probes (m+1) L) : Probes m (L-p.cut 0) where
  cut j := p.cut (j+1) - p.cut 0
  pos := by intro i hi; exact Nat.sub_pos_of_lt (p.ordered _ _ (by omega) (by omega))
  bound := by
    intro i hi
    have := p.ordered 0 (i+1) (by omega) (by omega)
    have := p.bound (i+1) (by omega)
    omega
  ordered := by
    intro i j hi hj
    have := p.ordered 0 (i+1) (by omega) (by omega)
    have := p.ordered (i+1) (j+1) (by omega) (by omega)
    omega

/-- All cuts are internal. Use deletes for the final suffix. -/
def code : {n L : ℕ} → Probes n L → Word
  | 0, l, _ => replicate l true
  | _+1, _, p => replicate (p.cut 0-1) true ++ false :: code (later p)

omit v in
theorem code_size (p : Probes m L) : (code p).length = L := by
  induction m generalizing L with
  | zero => rw [code,length_replicate]
  | succ m ih =>
    have := p.pos 0 (by omega)
    have := p.bound 0 (by omega)
    rw [code,length_append,length_replicate,length_cons,ih]
    omega

omit v in
theorem code_sample (p : Probes m L) (hp : 0 < m) : false ∈ code p := by
  cases m with
  | zero => omega
  | succ m => simp [code]

omit v in
theorem code_head (p : Probes m L) (hp : 0 < m) (h : 1 < p.cut 0) :
    ∃ cs, code p = true :: cs := by
  cases m with
  | zero => omega
  | succ m =>
    rw [code,show p.cut 0 - 1 = p.cut 0 - 2 + 1 by omega,replicate_succ,cons_append]
    exact ⟨_,rfl⟩

omit v in
private theorem split_cut {x : Word} {n : ℕ} {a : Bool} (h : read x n = some a)
    (hp : 0 < n) :
    ∃ u v : Word, x = u ++ false :: false :: v ∧ u.length+1 = n ∧ parity u = a := by
  rw [read] at h
  split at h
  next hg =>
    obtain ⟨hl,hr⟩ := hg
    let u := x.take (n-1)
    have hx : n < x.length := by
      by_contra! h
      rw [getElem?_eq_none h] at hr; contradiction
    have hu : u.length+1 = n := by simp [u]; omega
    have he : x.drop (n-1) = false :: false :: x.drop (n+1) := by
      have g {k : ℕ} (hk : k < x.length) (ha : x[k]? = some false) :
          x.drop k = false :: x.drop (k+1) := by
        rw [getElem?_eq_getElem hk] at ha
        rw [drop_eq_getElem_cons hk,Option.some.inj ha]
      rw [g (by omega) hl,show n-1+1 = n by omega,g hx hr]
    refine ⟨u,x.drop (n+1),by rw [← he]; exact (take_append_drop ..).symm,hu,?_⟩
    rw [← Option.some.inj h,phase,← (show n-1+1 = n by omega),take_add_one,hl]
    simp [parity_append,parity,u]
  next => contradiction

omit v in
private theorem cancel {a b x y : Bool} (h : (a ^^ b ^^ x) = (a ^^ !y)) :
    x = (!b ^^ y) := by
  revert h; revert a b x y; decide

theorem sample_aux (p : Probes m L) {x ts : Word} (a : Bool)
    (hx : x.length = L) (ht : ts.length = m) (hz : parity x = (a ^^ parity (raw ts)))
    (h : ∀ i, i < m → read x (p.cut i) = some (a ^^ signature ts (i+1))) :
    Trace a (code p) x (raw ts) := by
  induction m generalizing L x ts a with
  | zero =>
    have : ts = [] := eq_nil_of_length_eq_zero ht
    subst ts
    rw [raw_nil,parity,Bool.xor_false] at hz
    have g : Trace (a ^^ parity x) [] [] [] := by rw [hz,Bool.xor_self]; exact .nil
    simpa only [code,hx,append_nil,raw_nil] using Trace.prepend x g
  | succ m ih =>
    cases ts with
    | nil => contradiction
    | cons b ts =>
      have h₀ := h 0 (by omega)
      have hs : signature (b :: ts) 1 = b := by simp [signature]
      rw [hs] at h₀
      obtain ⟨u,v,rfl,hu,ha⟩ := split_cut h₀ (p.pos _ (by omega))
      have hu' : (u ++ [false]).length = p.cut 0 := by simpa using hu
      have hv : (false :: v).length = L-p.cut 0 := by
        rw [length_append,length_cons,length_cons] at hx
        rw [length_cons]; omega
      have he : parity (u ++ [false]) = (a ^^ b) := by simp [parity_append,ha,parity]
      have ht' : ts.length = m := Nat.succ.inj ht
      have hh := ih (later p) (!b) hv ht'
      have hi : Trace (!b) (code (later p)) (false :: v) (raw ts) := by
        apply hh
        · rw [parity_append,ha,parity,Bool.false_xor,raw_cons,parity_append,parity_token,
            Bool.true_xor] at hz
          exact cancel hz
        · intro i hi
          have g := h (i+1) (by omega)
          have hi' := p.ordered 0 (i+1) (by omega) (by omega)
          have hd : 0 < (later p).cut i := (later p).pos _ hi
          have hd' : p.cut (i+1) = (u ++ [false]).length + (later p).cut i := by
            rw [hu']; change _ = _ + (_ - _); omega
          rw [show u ++ false :: false :: v = (u ++ [false]) ++ false :: v by simp,
            hd',read_right _ _ hd,he,signature_cons] at g
          cases h' : read (false :: v) ((later p).cut i) with
          | none => rw [h'] at g; contradiction
          | some z =>
            rw [h',Option.map_some,Option.some.injEq] at g
            exact congrArg some (cancel g)
      rw [code,raw_cons,show p.cut 0-1 = u.length by omega]
      apply Trace.prepend
      rw [ha,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
      exact hi.emit

theorem sample (p : Probes m L) {x ts : Word}
    (hx : x.length = L) (ht : ts.length = m) (hz : parity x = parity (raw ts))
    (h : ∀ i, i < m → read x (p.cut i) = some (signature ts (i+1))) :
    Trace false (code p) x (raw ts) := by
  apply sample_aux p false hx ht
  · rwa [Bool.false_xor]
  · simpa only [Bool.false_xor] using h

end Upstream.Paired
