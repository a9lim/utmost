import Decidability.M4N2.BDScan.Reduction

/-!
# Pairing the B returns of #38

A single call of W encodes a scan on 00 followed by its argument.
An exit in D encodes two successive returns in B on the argument.
Both directions of the correspondence hold, even inside another scan.
-/

namespace Decidability.M4N2.Narrow.N38

open Decidability.M4N2.BDScan Variant Tag

inductive Mode where
  | go | high | low

open Mode

abbrev C (x : Word) := P (I :: O :: x)

def tag : Mode → Mode
  | go => low
  | _ => go

def push : Mode → Word → Word
  | go, x => x
  | high, x => H x
  | low, x => P x

inductive W : Word → Mode → Word → Prop where
  | hit {x} : W (U x) go (C x)
  | one {x t y} : W x t y → W (I :: x) (tag t) (push t y)
  | wait {x y} : W x go y → W (P x) high y
  | emit {x y} : W x high y → W (P x) go (C y)
  | call {x y t z} : W x low y → W y t z → W (P x) (tag t) (push t z)

def Exit : Mode → Tag
  | go => d
  | _ => b

def wrap : Mode → Word → Word
  | go, x => O :: x
  | high, x => H x
  | low, x => P x

theorem advance {x y t z} (h : Eval swap x b (P y))
    (p : Eval swap (P y) (Exit t) (wrap t z)) :
    Eval swap (P x) (Exit (tag t)) (wrap (tag t) (push t z)) := by
  cases t <;> exact .nested h p

theorem realize {x t y} (h : W x t y) : Eval swap (P x) (Exit t) (wrap t y) := by
  induction h with
  | hit => exact .nested .hit .one
  | one _ ih => exact advance .one ih
  | wait _ ih => exact .pair ih
  | emit _ ih => exact .nested ih .one
  | call _ _ ih jh => exact advance ih jh

def Result (x : Word) : Tag → Word → Prop
  | d, y => ∃ z, y = O :: z ∧ W x go z
  | b, y => (∃ z, y = H z ∧ W x high z) ∨ ∃ z, y = P z ∧ W x low z

theorem lift {x y} (f : ∀ {t z}, W y t z → W x (tag t) (push t z))
    {q r} (h : Result y q r) : Result x (alter swap q) (O :: r) := by
  cases q with
  | b =>
    rcases h with ⟨_,rfl,u⟩ | ⟨_,rfl,u⟩
    · exact ⟨_,rfl,f u⟩
    · exact ⟨_,rfl,f u⟩
  | d =>
    obtain ⟨_,rfl,u⟩ := h
    exact .inr ⟨_,rfl,f u⟩

theorem readN (n) {x : Word} (hl : x.length < n) {q y} (h : Eval swap (P x) q y) :
    Result x q y := by
  induction n generalizing x q y with
  | zero => exact False.elim (Nat.not_lt_zero _ hl)
  | succ n ih =>
    cases h with
    | pair f =>
      match x with
      | [] => cases f
      | i :: x =>
        rcases bit i with rfl | rfl
        · match x with
          | [] => cases f
          | j :: x =>
            rcases bit j with rfl | rfl
            · change x.length + 2 < n+1 at hl
              obtain ⟨_,rfl,h⟩ := ih (x := x) (by omega) f
              exact .inl ⟨_,rfl,.wait h⟩
            cases (unique f .hit).1
        cases (unique f .one).1
    | nested f p =>
      match x with
      | [] => cases f
      | i :: x =>
        rcases bit i with rfl | rfl
        · match x with
          | [] => cases f
          | j :: x =>
            rcases bit j with rfl | rfl
            · change x.length + 2 < n+1 at hl
              rcases ih (x := x) (by omega) f with ⟨_,rfl,t⟩ | ⟨w,rfl,t⟩
              · cases p
                exact ⟨_,rfl,.emit t⟩
              have m := len f
              simp only [List.length_cons] at m
              exact lift (fun g => .call t g) (ih (x := w) (by omega) p)
            obtain ⟨_,rfl⟩ := unique f .hit
            cases p
            exact ⟨_,rfl,.hit⟩
        obtain ⟨_,rfl⟩ := unique f .one
        change x.length + 1 < n+1 at hl
        exact lift (fun t => .one t) (ih (x := x) (by omega) p)


theorem decode {x q y} (h : Eval swap (P x) q y) : Result x q y :=
  readN _ (Nat.lt_succ_self _) h

theorem single {x t y} : W x t y ↔ Eval swap (P x) (Exit t) (wrap t y) := by
  refine ⟨realize,fun p => ?_⟩
  have h := decode p
  cases t with
  | go =>
    obtain ⟨_,e,g⟩ := h
    cases e
    exact g
  | high | low =>
    rcases h with ⟨_,e,g⟩ | ⟨_,e,g⟩ <;> cases e <;> exact g

theorem fromD {x q y} (h : Eval swap (P x) q y) (hq : q = d) :
    ∃ r z, Eval swap x b r ∧ Eval swap r b z ∧ y = O :: z := by
  cases h with
  | pair => contradiction
  | @nested _ _ _ a _ h g =>
    cases a with
    | b => exact ⟨_,_,h,g,rfl⟩
    | d => cases hq

theorem paired {x z} : W x go z ↔ ∃ y, Eval swap x b y ∧ Eval swap y b z := by
  constructor
  · intro h
    obtain ⟨y,_,f,g,e⟩ := fromD (realize h) rfl
    cases e
    exact ⟨_,f,g⟩
  · rintro ⟨y,f,g⟩
    exact single.mpr (.nested f g)

theorem low_len {x y} (h : W x low y) : y.length = x.length + 1 := by
  have e := len (realize h)
  change y.length + 2 = x.length + 2 + 1 at e
  omega

end Decidability.M4N2.Narrow.N38
