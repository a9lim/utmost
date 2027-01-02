import Decidability.M4N2.Gliders.T19M7.Words.T19Small

/-!
# A conditional in the difference calculus

Both inputs use the same outer program. One branch runs the encoded
program inside a longer calculation. The other only moves the payload
farther to the right.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Gate

open Utmost Program Blocks Small

abbrev input (b i : Nat) (u : Word) := three 0 b 1 i (I :: u)
abbrev passive (i n : Nat) (u : Word) := three 1 1 1 i (I :: put O n u)

theorem choose_zero (i : Nat) (u : Word) :
    zeros 1 (T (input 0 i u)) = val (special 2 i u) := by
  rw [input,zero_case,zero_layer,zeros_val]
  rfl

theorem choose_one (i : Nat) (u : Word) :
    zeros 1 (T (input 1 i u)) = val (passive i 1 u) := by
  rw [input,positive 0 0,zero_layer,zeros_val]
  rfl

theorem move (i n : Nat) (u : Word) :
    T (passive i n u) = val (passive i (n+2) u) := by
  rw [passive,positive 1 0,layer,pow_val]
  change zeros 1 (T (three 0 1 1 i (delta (I :: put O n u)))) = _
  rw [positive 0 0,zero_layer,zeros_val]
  rfl

theorem glide (i n k : Nat) (u : Word) :
    Repeat k (passive i n u) (some (passive i (n+2*k) u)) := by
  induction k generalizing n with
  | zero => exact .nil _
  | succ k ih =>
    rw [show n+2*(k+1) = n+2+2*k by omega]
    exact .cons (by rw [move]; rfl) (ih (n+2))

theorem bypass (i k : Nat) (u : Word) :
    pow k (zeros 1 (T (input 1 i u))) (some (passive i (1+2*k) u)) := by
  rw [choose_one]
  exact .inr ⟨_,rfl,glide _ _ _ _⟩

def post (i : Nat) (f : Values) : Values :=
  layer 2 (layer 1 (zeros (2*i) (pow 1 (zeros 2 (pow 1 f)))))

theorem enter (i : Nat) (u : Word) :
    feed (input 0 i u) = post i (T (O :: u)) := by
  rw [feed,choose_zero,pow_val]
  exact short 2 1 i (O :: u)

abbrev wire (p x : Word) : Word := e (pack p x)
abbrev run (p x : Word) := times 1 (execute p x)

theorem payload (p x : Word) :
    T (O :: wire p x) = fun z =>
      ∃ b, run p x b ∧ z = b.map (fun v => O :: e v) := by
  change T (e (I :: pack p x)) = _
  funext z
  apply propext
  rw [conjugate,compile]
  constructor
  · rintro ⟨_,⟨b,h,rfl⟩,rfl⟩
    exact ⟨b,h,by cases b <;> rfl⟩
  · rintro ⟨b,h,rfl⟩
    exact ⟨_,⟨b,h,rfl⟩,by cases b <;> rfl⟩

theorem typed (b i p x) : parity (input b i (wire p x)) = I := by
  rw [input,three,parity_put,mark,parity,parity,parity_pair,parity_pair,parity_pair,
      parity,wire,parity_edges]
  rfl

theorem run_inside (i : Nat) (p x : Word) :
    feed (input 0 i (wire p x)) =
      post i (fun z => ∃ b, run p x b ∧ z = b.map (fun v => O :: e v)) := by
  rw [enter,payload]

variable {f : Values} {z : Option Word} {k i : Nat} {p x : Word}

theorem need_pow (h : pow k f z) : ∃ a, f a := by
  rcases h with ⟨t,_⟩ | ⟨_,t,_⟩ <;> exact ⟨_,t⟩

theorem need_zero (h : zeros k f z) : ∃ a, f a := by
  obtain ⟨a,t,_⟩ := h
  exact ⟨a,t⟩

theorem need_layer (h : layer k f z) : ∃ a, f a := by
  obtain ⟨_,q⟩ := need_zero h
  exact need_pow q

/-- A finite result in the active branch requires a result of the program. -/
theorem required (h : feed (input 0 i (wire p x)) z) : ∃ a, run p x a := by
  rw [run_inside] at h
  obtain ⟨_,a⟩ := need_layer h
  obtain ⟨_,b⟩ := need_layer a
  obtain ⟨_,c⟩ := need_zero b
  obtain ⟨_,d⟩ := need_pow c
  obtain ⟨_,g⟩ := need_zero d
  obtain ⟨_,b,t,_⟩ := need_pow g
  exact ⟨b,t⟩

theorem stopped (h : T (O :: x) none) (i : Nat) : feed (input 0 i x) none := by
  rw [enter]
  have z : ∀ k {f : Values}, f none → zeros k f none := fun _ _ b => ⟨none,b,rfl⟩
  have t : ∀ k {f : Values}, f none → pow k f none := fun _ _ b => .inl ⟨b,rfl⟩
  exact z 1 (t 2 (z 1 (t 1 (z (2*i) (t 1 (z 2 (t 1 h)))))))

theorem program_stop (h : run p x none) (i : Nat) :
    feed (input 0 i (wire p x)) none := by
  apply stopped
  rw [payload]
  exact ⟨none,h,rfl⟩

/-- 100 b 0100010101 x has a bit at the same address for either choice. -/
abbrev select (b : Fin 2) (x : Word) : Word :=
  I :: O :: O :: b :: O :: I :: O :: O :: O :: I :: O :: I :: O :: I :: x

abbrev idle (n : Nat) (x : Word) : Word :=
  I :: I :: I :: O :: O :: O :: O :: I :: O :: O :: O :: I :: O :: I :: O ::
    put I (n+1) x

abbrev live (x : Word) : Word :=
  I :: I :: I :: O :: O :: O :: O :: I :: O :: O :: O :: I :: O :: I :: I :: O :: I :: x

theorem inactive (x : Word) :
    zeros 1 (T (e (select O x))) = val (passive 0 1 (e x)) := choose_one 0 _

theorem activate (x : Word) :
    zeros 1 (T (e (select I x))) = val (special 1 1 (I :: I :: e x)) := by
  change zeros 1 (T (three 0 0 0 1 (pairBlock 0 (I :: e x)))) = _
  rw [zero_case,zero_layer,zeros_val]
  rfl

theorem e_idle (n : Nat) (x : Word) : e (idle n x) = passive 0 n (e x) := by
  change put O 3 (mark (pairBlock 1 (pairBlock 1 (pairBlock 0
    (I :: edges I (put I n x)))))) = _
  rw [repeatBit]

theorem unmap {x y : Word} (h : T (e x) (some (e y))) : J x (some y) := by
  obtain ⟨b,t,q⟩ := (conjugate x _).mp h
  cases b with
  | none => contradiction
  | some w =>
    have eq : y = w := edges_inj (Option.some.inj q)
    exact eq.symm ▸ t

theorem first {x y : Word} (h : zeros 1 (T (e x)) = val (e (I :: y))) :
    J x (some y) := by
  have t : zeros 1 (T (e x)) (some (e (I :: y))) := by rw [h]; rfl
  obtain ⟨a,p,q⟩ := t
  cases a with
  | none => contradiction
  | some w =>
    have g : e y = w := (List.cons.inj (Option.some.inj q)).2
    exact unmap (g.symm ▸ p)

theorem skip_first (x : Word) : J (select O x) (some (idle 1 x).tail) := by
  apply first
  exact (inactive x).trans (congrArg val (e_idle 1 x).symm)

theorem run_first (x : Word) : J (select I x) (some (live x).tail) := by
  apply first
  exact activate x

theorem insert_pair (n : Nat) (x : Word) :
    J (idle n x) (some (idle (n+2) x)) := by
  apply unmap
  rw [e_idle,e_idle,move]
  rfl

theorem skip_all (k n : Nat) (x : Word) :
    Many k (idle n x) (some (idle (n+2*k) x)) := by
  induction k generalizing n with
  | zero => exact .nil _
  | succ k ih =>
    rw [show n+2*(k+1) = n+2+2*k by omega]
    exact .cons (insert_pair _ _) (ih (n+2))

/-- The selected program is evaluated under this fixed continuation. -/
def continuation (f : Values) : Values :=
  layer 1 (layer 1 (zeros 2 (pow 1 (zeros 2 (pow 1 (layer 1 f))))))

theorem inside (x : Word) : T (e (live x)) = continuation (T (e x)) := by
  change T (put O 3 (mark (pairBlock 1 (pairBlock 1 (I :: O :: I :: I :: e x))))) = _
  rw [short 1 1 1]
  have a : T (O :: I :: I :: e x) = layer 1 (T (e x)) := by
    change T (argT 0 0 (e x)) = _
    rw [active,zeros_zero]
  rw [a]
  rfl

theorem required_bit (h : J (live x) z) : ∃ a, J x a := by
  have t := encode h
  rw [inside] at t
  obtain ⟨_,a⟩ := need_layer t
  obtain ⟨_,b⟩ := need_layer a
  obtain ⟨_,c⟩ := need_zero b
  obtain ⟨_,d⟩ := need_pow c
  obtain ⟨_,g⟩ := need_zero d
  obtain ⟨_,k⟩ := need_pow g
  obtain ⟨_,q⟩ := need_layer k
  obtain ⟨_,r,_⟩ := (conjugate _ _).mp q
  exact ⟨_,r⟩

theorem required_program (h : J (live (I :: pack p x)) z) : ∃ a, run p x a := by
  obtain ⟨_,q⟩ := required_bit h
  rw [compile] at q
  obtain ⟨_,r,_⟩ := q
  exact ⟨_,r⟩

theorem stop_bit (h : J x none) : J (live x) none := by
  have d : T (e (live x)) none := by
    rw [inside]
    have b : ∀ k {f : Values}, f none → zeros k f none := fun _ _ a => ⟨none,a,rfl⟩
    have q : ∀ k {f : Values}, f none → pow k f none := fun _ _ a => .inl ⟨a,rfl⟩
    have g : ∀ {f : Values}, f none → layer 1 f none := fun a => b 1 (q 1 a)
    exact g (g (b 2 (q 1 (b 2 (q 1 (g (encode h)))))))
  obtain ⟨z,f,q⟩ := (conjugate _ _).mp d
  cases z with
  | none => exact f
  | some _ => contradiction

theorem stop_selected_program (h : run p x none) : J (live (I :: pack p x)) none := by
  apply stop_bit
  rw [compile]
  exact ⟨none,h,rfl⟩

/-- 1001 followed by the selection word performs the next call too. -/
abbrev guard (b : Fin 2) (x : Word) : Word := chunk 2 (select b x)

theorem close_guard {b : Fin 2} {y : Word}
    (h : J (select b x) (some y)) (t : J (I :: y) z) :
    J (guard b x) (z.map (List.cons I)) := by
  cases z with
  | none => exact .call 0 1 h (.halt 0 t)
  | some _ => exact .call 0 1 h (.cons t (.nil _))

abbrev saved (j i : Nat) (v : Word) : Word :=
  put O 4 (mark (pairBlock j (pairBlock i v)))

theorem guard_zero (x : Word) :
    T (e (guard O x)) (some (saved 1 1 (pairBlock 0 (I :: put O 3 (e x))))) := by
  have t := encode (close_guard (skip_first x) (insert_pair 1 x))
  change T (e (guard O x)) (some (O :: e (idle 3 x))) at t
  rw [e_idle] at t
  exact t

theorem guard_stop (h : J x none) : J (guard I x) none :=
  close_guard (run_first x) (stop_bit h)

theorem guard_eval (b : Fin 2) (x : Word) :
    T (e (guard b x)) = zeros 1 (feed (e (select b x))) := by
  rw [guard]
  change T (e (arg 0 1 (select b x))) = _
  rw [e_arg,active]
  rfl

theorem active_guard (x : Word) :
    T (e (guard I x)) = zeros 1 (continuation (T (e x))) := by
  rw [guard_eval,feed,activate,pow_val,← inside]
  rfl

abbrev savedNext (j i : Nat) (v : Word) : Word :=
  pairBlock 0 (delta (pairBlock j (pairBlock 1 (pairBlock i (delta v)))))

theorem continue_saved (j i : Nat) (v : Word) :
    zeros 1 (continuation (val (saved j i v))) = val (saved 2 1 (savedNext j i v)) := by
  have a : layer 1 (val (saved j i v)) =
      val (three 0 2 j i v) := layer_even 0 2 _
  have b : T (three 0 2 j i v) = val (put O 2 (mark
      (pairBlock 0 (pairBlock j (pairBlock 1 (pairBlock i (delta v))))))) := by
    rw [positive 0 1,zero_layer]
    rfl
  unfold continuation
  rw [a,pow_val,b,zeros_val,pow_val]
  let r := pairBlock 0 (pairBlock j (pairBlock 1 (pairBlock i (delta v))))
  have c : T (put O 2 (put O 2 (mark r))) = val (mark (pairBlock 2 r)) :=
    push_direct 2 _
  rw [c,zeros_val,layer_even 0 1]
  change zeros 1 (layer 1 (val (three 0 1 2 0
    (pairBlock j (pairBlock 1 (pairBlock i (delta v))))))) = _
  rw [layer_succ 0,positive 0 0,zero_layer,zero_layer,zeros_val]
  rfl

/-- A list of literal control bits. The final argument is itself a
program input, for example the stop word 1. -/
def chain : Word → Word → Word
  | [], x => x
  | b :: p, x => guard b (chain p x)

theorem skip_eq (x : Word) :
    T (e (guard O x)) = val (saved 1 1 (pairBlock 0 (I :: put O 3 (e x)))) := by
  rw [guard_eval,feed,inactive,pow_val,move,zeros_val]
  rfl

theorem skip_suffix (p x : Word) (b : O ∈ p) :
    ∃ j v, T (e (chain p x)) = val (saved j 1 v) := by
  induction p with
  | nil => cases b
  | cons c p ih =>
    rcases bit c with rfl | rfl
    · exact ⟨_,_,skip_eq _⟩
    have d : O ∈ p := (List.mem_cons.mp b).resolve_left (by decide)
    obtain ⟨j,v,h⟩ := ih d
    rw [chain,active_guard,h,continue_saved]
    exact ⟨_,_,rfl⟩

theorem all_ones (p : Word) (b : O ∉ p) (h : J x none) : J (chain p x) none := by
  induction p with
  | nil => exact h
  | cons c p ih =>
    rcases bit c with rfl | rfl
    · exact (b (.head _)).elim
    exact guard_stop (ih fun t => b (.tail _ t))

/-- Taking the end word 1 makes a finite short-circuit AND with stop
as the true output and an ordinary answer as the false output. -/
theorem and_stop (p : Word) : J (chain p [I]) none ↔ O ∉ p := by
  refine ⟨fun h b => ?_,fun b => all_ones p b (.last 0 0)⟩
  obtain ⟨_,_,q⟩ := skip_suffix p [I] b
  have t := encode h
  rw [q] at t
  cases t

theorem and_result (p : Word) :
    (∃ w, J (chain p [I]) (some w)) ↔ O ∈ p := by
  constructor
  · rintro ⟨w,h⟩
    by_cases b : O ∈ p
    · exact b
    have t := Power.sound ((and_stop p).mpr b)
    have q := Power.sound h
    change Run _ .done at t
    change H _ _ at q
    cases q with
    | d u | a u => have := LongGap.unique t u; contradiction
  · intro b
    obtain ⟨j,v,t⟩ := skip_suffix p [I] b
    have g : T (e (chain p [I])) (some (saved j 1 v)) := by rw [t]; rfl
    obtain ⟨a,u,q⟩ := (conjugate _ _).mp g
    cases a with
    | none => contradiction
    | some => exact ⟨_,u⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Gate
