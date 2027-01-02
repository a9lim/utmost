import Decidability.M4N2.Gliders.T19M7.Trits.TriLoop

/-!
# An exact transducer on an arbitrary row of trit blocks

The proof terms for individual blocks are emitted by triformal.py.
Only the four common call constructors for nonempty input are needed
besides the marker and a single hypothesis for the rest of the row.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Row

open W Result Suffix

variable {b x y : W}

def Ready (b x y : W) := EvalT (jump b) (i (o (i (o (i (o (jump b x))))))) (exit (i (i (o (t y)))))

def Code (a d : W) := ∀ {b x y}, Ready b x y → Ready b (cat a x) (cat d y)

/-- 0102 ↦ 0102. -/
theorem block0102 : Code (o (i (o (t e)))) (o (i (o (t e)))) := by
  intro b x y h
  unfold Ready at *
  exact (.oneMore (.zeroExit (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore (.marker (act := jump
    b) (o (t x))) (.marker (act := jump b) (i (i (o x))))) (.oneMore (.marker (act := jump b)
    (t (i (o x)))) (.marker (act := jump b) (i (o (i (o x))))))))) (.oneExit (.zeroExit
    (.oneMore (.zeroMore (.marker (act := jump b) (o (i (o x))))) (.marker (act := jump b) (o
    (i (t (o x)))))) (.oneMore (.marker (act := jump b) (i (t (t (o x))))) (.marker (act :=
    jump b) (t (t (t (o x))))))))) (.oneExit (.oneMore (.oneExit (.zeroExit (.oneMore
    (.zeroMore (.marker (act := jump b) (t (o x)))) (.marker (act := jump b) (o (i (o (o
    x)))))) (.oneMore (.marker (act := jump b) (i (t (o (o x))))) (.marker (act := jump b) (t
    (t (o (o x)))))))) (.oneMore (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act :=
    jump b) (o (o x)))) (.marker (act := jump b) (o (i (i (jump b x)))))) (.oneMore (.marker
    (act := jump b) (i (t (i (jump b x))))) (.marker (act := jump b) (t (t (i (jump b
    x)))))))) (.oneMore (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (i
    (jump b x)))) (.marker (act := jump b) (o (t (jump b x))))) (.oneMore (.marker (act :=
    jump b) (i (i (o (jump b x))))) (.marker (act := jump b) (t (i (o (jump b x))))))))
    (.oneExit h)))))) (.oneExit (.oneMore (.marker (act := jump b) (t (i (o (t y))))) (.marker
    (act := jump b) (i (o (i (o (t y)))))))))

/-- 1110122 ↦ 0020102. -/
theorem block1110122 : Code (i (i (i (o (i (t (t e))))))) (o (o (t (o (i (o (t e))))))) := by
  intro b x y h
  unfold Ready at *
  exact (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (i (i
    (o (i (t (t x)))))))) (.marker (act := jump b) (o (t (i (o (i (t (t x))))))))) (.oneMore
    (.marker (act := jump b) (i (i (o (i (o (i (t (t x))))))))) (.marker (act := jump b) (t (i
    (o (i (o (i (t (t x))))))))))))) (.oneExit (.zeroExit (.oneMore (.zeroMore (.oneMore
    (.zeroExit (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore (.marker (act := jump b) (t
    x)) (.marker (act := jump b) (i (o x)))) (.oneMore (.marker (act := jump b) (t (o x)))
    (.marker (act := jump b) (i (o (o x)))))))) (.oneExit (.zeroExit (.oneMore (.zeroMore
    (.marker (act := jump b) (o (o x)))) (.marker (act := jump b) (o (i (i (jump b x))))))
    (.oneMore (.marker (act := jump b) (i (t (i (jump b x))))) (.marker (act := jump b) (t (t
    (i (jump b x))))))))) (.oneExit (.oneMore (.oneExit (.zeroExit (.oneMore (.zeroMore
    (.marker (act := jump b) (i (jump b x)))) (.marker (act := jump b) (o (t (jump b x)))))
    (.oneMore (.marker (act := jump b) (i (i (o (jump b x))))) (.marker (act := jump b) (t (i
    (o (jump b x)))))))) (.oneExit h)))) (.oneMore (.marker (act := jump b) (t (i (o (t y)))))
    (.marker (act := jump b) (i (o (i (o (t y))))))))) (.marker (act := jump b) (i (o (t (o (i
    (o (t y))))))))) (.oneMore (.marker (act := jump b) (t (o (t (o (i (o (t y))))))))
    (.marker (act := jump b) (i (o (o (t (o (i (o (t y)))))))))))))

/-- 11010221 ↦ 01020102. -/
theorem block11010221 : Code (i (i (o (i (o (t (t (i e)))))))) (o (i (o (t (o (i (o (t e)))))))) := by
  intro b x y h
  unfold Ready at *
  exact (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (i (o
    (i (o (t (t (i x))))))))) (.marker (act := jump b) (o (t (o (i (o (t (t (i x))))))))))
    (.oneMore (.marker (act := jump b) (i (i (o (o (i (o (t (t (i x)))))))))) (.marker (act :=
    jump b) (t (i (o (o (i (o (t (t (i x)))))))))))))) (.oneExit (.zeroExit (.oneMore
    (.zeroMore (.oneMore (.zeroMore (.oneExit (.zeroExit (.zeroExit (.oneMore (.zeroMore
    (.marker (act := jump b) (t (i x)))) (.marker (act := jump b) (o (i (o (i x))))))
    (.oneMore (.marker (act := jump b) (i (t (o (i x))))) (.marker (act := jump b) (t (t (o (i
    x))))))) (.oneMore (.marker (act := jump b) (i (o (t (o (i x)))))) (.marker (act := jump
    b) (t (o (t (o (i x)))))))))) (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore
    (.zeroMore (.zeroMore (.marker (act := jump b) (o (i x))))) (.marker (act := jump b) (o (o
    (i (t x)))))) (.oneMore (.marker (act := jump b) (i (i (t (t x))))) (.marker (act := jump
    b) (t (i (t (t x))))))))) (.oneMore (.zeroExit (.oneMore (.zeroMore (.oneExit (.zeroExit
    (.oneMore (.marker (act := jump b) (t x)) (.marker (act := jump b) (i (o x)))) (.oneMore
    (.marker (act := jump b) (t (o x))) (.marker (act := jump b) (i (o (o x)))))))) (.oneExit
    (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (o (o x)))) (.marker (act := jump
    b) (o (i (i (jump b x)))))) (.oneMore (.marker (act := jump b) (i (t (i (jump b x)))))
    (.marker (act := jump b) (t (t (i (jump b x))))))))) (.oneExit (.oneMore (.oneExit
    (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (i (jump b x)))) (.marker (act :=
    jump b) (o (t (jump b x))))) (.oneMore (.marker (act := jump b) (i (i (o (jump b x)))))
    (.marker (act := jump b) (t (i (o (jump b x)))))))) (.oneExit h)))) (.oneMore (.marker
    (act := jump b) (t (i (o (t y))))) (.marker (act := jump b) (i (o (i (o (t y)))))))))))
    (.marker (act := jump b) (i (i (o (t (o (i (o (t y)))))))))) (.oneMore (.marker (act :=
    jump b) (t (i (o (t (o (i (o (t y))))))))) (.marker (act := jump b) (i (o (i (o (t (o (i
    (o (t y))))))))))))))

/-- 010010200 ↦ 010100102. -/
theorem block010010200 : Code (o (i (o (o (i (o (t (o (o e))))))))) (o (i (o (i (o (o (i (o (t e))))))))) := by
  intro b x y h
  unfold Ready at *
  exact (.oneMore (.zeroExit (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore (.marker (act := jump
    b) (o (o (i (o (t (o (o x)))))))) (.marker (act := jump b) (i (i (t (o (t (o (o x)))))))))
    (.oneMore (.marker (act := jump b) (t (i (t (o (t (o (o x)))))))) (.marker (act := jump b)
    (i (o (i (t (o (t (o (o x))))))))))))) (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker
    (act := jump b) (o (i (t (o (t (o (o x))))))))) (.marker (act := jump b) (o (i (t (t (o (t
    (o (o x)))))))))) (.oneMore (.marker (act := jump b) (i (t (t (t (o (t (o (o x)))))))))
    (.marker (act := jump b) (t (t (t (t (o (t (o (o x))))))))))))) (.oneExit (.oneMore
    (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (t (t (o (t (o (o
    x)))))))) (.marker (act := jump b) (o (i (o (t (o (t (o (o x)))))))))) (.oneMore (.marker
    (act := jump b) (i (t (o (t (o (t (o (o x))))))))) (.marker (act := jump b) (t (t (o (t (o
    (t (o (o x)))))))))))) (.oneMore (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act
    := jump b) (o (t (o (t (o (o x)))))))) (.marker (act := jump b) (o (i (i (o (o (t (o (o
    x)))))))))) (.oneMore (.marker (act := jump b) (i (t (i (o (o (t (o (o x))))))))) (.marker
    (act := jump b) (t (t (i (o (o (t (o (o x)))))))))))) (.oneMore (.oneExit (.zeroExit
    (.oneMore (.zeroMore (.marker (act := jump b) (i (o (o (t (o (o x)))))))) (.marker (act :=
    jump b) (o (t (o (o (t (o (o x))))))))) (.oneMore (.marker (act := jump b) (i (i (o (o (o
    (t (o (o x))))))))) (.marker (act := jump b) (t (i (o (o (o (t (o (o x))))))))))))
    (.oneExit (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore (.zeroMore (.zeroMore
    (.zeroMore (.marker (act := jump b) (o (o x)))))) (.marker (act := jump b) (o (o (o (i (i
    (jump b x)))))))) (.oneMore (.marker (act := jump b) (i (i (i (t (i (jump b x)))))))
    (.marker (act := jump b) (t (i (i (t (i (jump b x))))))))))) (.oneExit (.zeroExit
    (.oneMore (.zeroMore (.oneMore (.zeroMore (.oneExit (.oneMore (.marker (act := jump b) (i
    (jump b x))) (.marker (act := jump b) (t (jump b x)))))) h)) (.marker (act := jump b) (t
    (i (o (t y)))))) (.oneMore (.marker (act := jump b) (i (o (i (o (t y)))))) (.marker (act
    := jump b) (t (o (i (o (t y)))))))))))))))) (.oneExit (.oneMore (.marker (act := jump b)
    (t (i (o (i (o (o (i (o (t y)))))))))) (.marker (act := jump b) (i (o (i (o (i (o (o (i (o
    (t y))))))))))))))

/-- 002201101 ↦ 010120102. -/
theorem block002201101 : Code (o (o (t (t (o (i (i (o (i e))))))))) (o (i (o (i (t (o (i (o (t e))))))))) := by
  intro b x y h
  unfold Ready at *
  exact (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore (.zeroMore (.oneMore (.oneExit (.oneMore
    (.zeroMore (.marker (act := jump b) (o (i (i (o (i x))))))) (.marker (act := jump b) (o (i
    (t (i (o (i x))))))))) (.oneMore (.oneExit (.zeroExit (.oneMore (.marker (act := jump b)
    (t (i (o (i x))))) (.marker (act := jump b) (i (o (i (o (i x))))))) (.oneMore (.marker
    (act := jump b) (t (o (i (o (i x)))))) (.marker (act := jump b) (i (o (o (i (o (i
    x)))))))))) (.oneExit (.oneMore (.zeroMore (.marker (act := jump b) (o (o (i (o (i
    x))))))) (.marker (act := jump b) (o (i (i (t (o (i x)))))))))))) (.marker (act := jump b)
    (t (i (o (i (t (i (t (o (i x))))))))))) (.oneMore (.marker (act := jump b) (i (o (i (o (i
    (t (i (t (o (i x))))))))))) (.marker (act := jump b) (t (o (i (o (i (t (i (t (o (i
    x))))))))))))))) (.oneExit (.zeroExit (.oneMore (.zeroMore (.oneMore (.zeroMore (.zeroMore
    (.oneExit (.zeroExit (.oneMore (.marker (act := jump b) (i (t (o (i x))))) (.marker (act
    := jump b) (t (t (o (i x)))))) (.oneMore (.marker (act := jump b) (i (o (t (o (i x))))))
    (.marker (act := jump b) (t (o (t (o (i x))))))))))) (.oneMore (.zeroMore (.zeroMore
    (.oneExit (.zeroExit (.oneMore (.zeroMore (.zeroMore (.marker (act := jump b) (o (i x)))))
    (.marker (act := jump b) (o (o (i (t x)))))) (.oneMore (.marker (act := jump b) (i (i (t
    (t x))))) (.marker (act := jump b) (t (i (t (t x)))))))))) (.oneMore (.zeroMore (.zeroExit
    (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore (.marker (act := jump b) (t x))
    (.marker (act := jump b) (i (o x)))) (.oneMore (.marker (act := jump b) (t (o x)))
    (.marker (act := jump b) (i (o (o x)))))))) (.oneExit (.zeroExit (.oneMore (.zeroMore
    (.marker (act := jump b) (o (o x)))) (.marker (act := jump b) (o (i (i (jump b x))))))
    (.oneMore (.marker (act := jump b) (i (t (i (jump b x))))) (.marker (act := jump b) (t (t
    (i (jump b x))))))))) (.oneExit (.oneMore (.oneExit (.zeroExit (.oneMore (.zeroMore
    (.marker (act := jump b) (i (jump b x)))) (.marker (act := jump b) (o (t (jump b x)))))
    (.oneMore (.marker (act := jump b) (i (i (o (jump b x))))) (.marker (act := jump b) (t (i
    (o (jump b x)))))))) (.oneExit h))))) (.oneMore (.zeroMore (.marker (act := jump b) (t (i
    (o (t y)))))) (.marker (act := jump b) (o (i (o (i (o (t y)))))))))))) (.marker (act :=
    jump b) (i (i (o (i (t (o (i (o (t y))))))))))) (.oneMore (.marker (act := jump b) (t (i
    (o (i (t (o (i (o (t y)))))))))) (.marker (act := jump b) (i (o (i (o (i (t (o (i (o (t
    y)))))))))))))))

/-- 010010220 ↦ 010210002. -/
theorem block010010220 : Code (o (i (o (o (i (o (t (t (o e))))))))) (o (i (o (t (i (o (o (o (t e))))))))) := by
  intro b x y h
  unfold Ready at *
  exact (.oneMore (.zeroExit (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore (.marker (act := jump
    b) (o (o (i (o (t (t (o x)))))))) (.marker (act := jump b) (i (i (t (o (t (t (o x)))))))))
    (.oneMore (.marker (act := jump b) (t (i (t (o (t (t (o x)))))))) (.marker (act := jump b)
    (i (o (i (t (o (t (t (o x))))))))))))) (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker
    (act := jump b) (o (i (t (o (t (t (o x))))))))) (.marker (act := jump b) (o (i (t (t (o (t
    (t (o x)))))))))) (.oneMore (.marker (act := jump b) (i (t (t (t (o (t (t (o x)))))))))
    (.marker (act := jump b) (t (t (t (t (o (t (t (o x))))))))))))) (.oneExit (.oneMore
    (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (t (t (o (t (t (o
    x)))))))) (.marker (act := jump b) (o (i (o (t (o (t (t (o x)))))))))) (.oneMore (.marker
    (act := jump b) (i (t (o (t (o (t (t (o x))))))))) (.marker (act := jump b) (t (t (o (t (o
    (t (t (o x)))))))))))) (.oneMore (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act
    := jump b) (o (t (o (t (t (o x)))))))) (.marker (act := jump b) (o (i (i (o (o (t (t (o
    x)))))))))) (.oneMore (.marker (act := jump b) (i (t (i (o (o (t (t (o x))))))))) (.marker
    (act := jump b) (t (t (i (o (o (t (t (o x)))))))))))) (.oneMore (.oneExit (.zeroExit
    (.oneMore (.zeroMore (.marker (act := jump b) (i (o (o (t (t (o x)))))))) (.marker (act :=
    jump b) (o (t (o (o (t (t (o x))))))))) (.oneMore (.marker (act := jump b) (i (i (o (o (o
    (t (t (o x))))))))) (.marker (act := jump b) (t (i (o (o (o (t (t (o x))))))))))))
    (.oneExit (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore (.zeroMore (.zeroMore
    (.zeroMore (.marker (act := jump b) (t (o x)))))) (.marker (act := jump b) (o (o (o (i (o
    (o x)))))))) (.oneMore (.marker (act := jump b) (i (i (i (t (o (o x))))))) (.marker (act
    := jump b) (t (i (i (t (o (o x))))))))))) (.oneExit (.zeroExit (.oneMore (.zeroExit
    (.oneMore (.zeroMore (.oneExit (.oneMore (.marker (act := jump b) (o (o x))) (.marker (act
    := jump b) (i (i (jump b x))))))) (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act
    := jump b) (i (jump b x)))) (.marker (act := jump b) (o (t (jump b x))))) (.oneMore
    (.marker (act := jump b) (i (i (o (jump b x))))) (.marker (act := jump b) (t (i (o (jump b
    x))))))))) (.oneMore (.oneExit h) (.oneMore (.marker (act := jump b) (i (o (t y))))
    (.marker (act := jump b) (t (o (t y))))))) (.zeroMore (.marker (act := jump b) (i (o (o (t
    y))))))) (.oneMore (.marker (act := jump b) (o (t (o (o (t y)))))) (.marker (act := jump
    b) (i (i (o (o (o (t y))))))))))))))))) (.oneExit (.oneMore (.marker (act := jump b) (t (i
    (o (t (i (o (o (o (t y)))))))))) (.marker (act := jump b) (i (o (i (o (t (i (o (o (o (t
    y))))))))))))))

def tailIn (x : W) := (i (i (o (i (i (t (t (i x))))))))
def tailOut (b x : W) := (o (o (t (o (i (o (i (o (t (jump b (jump b x)))))))))))
theorem final (b x : W) : Ready b (tailIn x) (tailOut b x) := by
  unfold Ready
  exact (.oneMore (.zeroMore (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (i (o
    (i (i (t (t (i x))))))))) (.marker (act := jump b) (o (t (o (i (i (t (t (i x))))))))))
    (.oneMore (.marker (act := jump b) (i (i (o (o (i (i (t (t (i x)))))))))) (.marker (act :=
    jump b) (t (i (o (o (i (i (t (t (i x)))))))))))))) (.oneExit (.zeroExit (.oneMore
    (.zeroMore (.oneMore (.zeroExit (.oneMore (.zeroMore (.zeroMore (.oneExit (.oneMore
    (.marker (act := jump b) (t (i x))) (.marker (act := jump b) (i (o (i x)))))))) (.oneExit
    (.zeroExit (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (o (i x)))) (.marker
    (act := jump b) (o (i (t x))))) (.oneMore (.marker (act := jump b) (i (t (t x)))) (.marker
    (act := jump b) (t (t (t x)))))) (.oneMore (.marker (act := jump b) (i (o (t (t x)))))
    (.marker (act := jump b) (t (o (t (t x))))))))) (.oneExit (.oneMore (.oneExit (.zeroExit
    (.oneMore (.zeroMore (.zeroMore (.marker (act := jump b) (t x)))) (.marker (act := jump b)
    (o (o (i (o x)))))) (.oneMore (.marker (act := jump b) (i (i (t (o x))))) (.marker (act :=
    jump b) (t (i (t (o x)))))))) (.oneExit (.oneMore (.zeroMore (.oneExit (.zeroExit
    (.oneMore (.marker (act := jump b) (o x)) (.marker (act := jump b) (i (jump b x))))
    (.oneMore (.marker (act := jump b) (t (jump b x))) (.marker (act := jump b) (i (o (jump b
    x)))))))) (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (o (jump b
    x)))) (.marker (act := jump b) (o (i (jump b (jump b x)))))) (.oneMore (.marker (act :=
    jump b) (i (t (jump b (jump b x))))) (.marker (act := jump b) (t (t (jump b (jump b
    x))))))))))))) (.oneMore (.marker (act := jump b) (t (i (o (i (o (t (jump b (jump b
    x))))))))) (.marker (act := jump b) (i (o (i (o (i (o (t (jump b (jump b x)))))))))))))
    (.marker (act := jump b) (i (o (t (o (i (o (i (o (t (jump b (jump b x)))))))))))))
    (.oneMore (.marker (act := jump b) (t (o (t (o (i (o (i (o (t (jump b (jump b
    x)))))))))))) (.marker (act := jump b) (i (o (o (t (o (i (o (i (o (t (jump b (jump b
    x)))))))))))))))))

def input (x : W) := (i (i (o (i (o (t (o (o x))))))))
def output (y : W) := (o (i (t (i (o (t y))))))
theorem send (h : Ready b x y) : EvalT (jump b) (input x) (nextW (output y)) := by
  unfold Ready at h
  exact (.oneMore (.oneExit (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (o (o x))))
    (.marker (act := jump b) (o (i (i (jump b x)))))) (.oneMore (.marker (act := jump b) (i (t
    (i (jump b x))))) (.marker (act := jump b) (t (t (i (jump b x)))))))) (.oneMore (.oneExit
    (.zeroExit (.oneMore (.zeroMore (.marker (act := jump b) (i (jump b x)))) (.marker (act :=
    jump b) (o (t (jump b x))))) (.oneMore (.marker (act := jump b) (i (i (o (jump b x)))))
    (.marker (act := jump b) (t (i (o (jump b x)))))))) (.oneExit h)))

theorem join {a a' d d' : W} (h : Code a d) (g : Code a' d') : Code (cat a a') (cat d d') := by
  intro b x y p
  rw [assoc,assoc]
  exact h (g p)

def blocks (z : List (W × W)) (f : W × W → W) : W :=
  z.foldr (fun p w => cat (f p) w) e

theorem row (z : List (W × W)) (h : ∀ p ∈ z, Code p.1 p.2) :
    Code (blocks z Prod.fst) (blocks z Prod.snd) := by
  induction z with
  | nil => exact fun g => g
  | cons p z ih =>
    exact join (h p (.head _)) (ih fun q m => h q (.tail _ m))

theorem transmit (z : List (W × W)) (h : ∀ p ∈ z, Code p.1 p.2) (b x : W) :
    EvalT (jump b) (input (cat (blocks z Prod.fst) (tailIn x)))
      (nextW (output (cat (blocks z Prod.snd) (tailOut b x)))) :=
  send (row z h (final b x))

def data (n : Nat) (x : W) : W := match n with
 | 0 => x
 | n+1 => o (i (o (t (data n x))))

theorem copy (b x : W) (n : Nat) :
    EvalT (jump b) (input (data n (tailIn x))) (nextW (output (data n (tailOut b x)))) := by
  apply send
  induction n with
  | zero => exact final b x
  | succ n ih => exact block0102 ih

theorem after (b x : W) :
    EvalT (jump b) (output x) (exit (t (i (o (o (o (t x))))))) := by
  exact .zeroExit (.oneMore (.marker _) (.marker _)) (.oneMore (.marker _) (.marker _))

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Row
