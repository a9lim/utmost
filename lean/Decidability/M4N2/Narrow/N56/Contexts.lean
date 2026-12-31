import Decidability.M4N2.Narrow.N56.Pass

/-!
# Termination of the two iterations

The terms inside X and Y are finite compositions of prepending a
bit and making a pass. These twelve implications close under taking
one input block. Three more cases end immediately because the
result of a pass on a word starting with 1 always begins with 0.
-/

namespace Decidability.M4N2.Narrow.N56

structure Safe (w : Input) : Prop where
  x : X w
  y : Y w
  xif : X (i (f w))
  yf : Y (f w)
  yfif : Y (f (i (f w)))
  xiif : X (i (i (f w)))
  xizf : X (i (z (f w)))
  yfiff : Y (f (i (f (f w))))
  yff : Y (f (f w))
  yfifif : Y (f (i (f (i (f w)))))
  yfifff : Y (f (i (f (f (f w)))))
  yfiffif : Y (f (i (f (f (i (f w))))))

variable {w : Input}

theorem first_zero (w) : ∃ v, f (i w) = z v := by
  match w with
  | none | some [] => exact ⟨none, rfl⟩
  | some (a :: w) =>
    rcases bit a with rfl | rfl
    · match w with
      | [] => exact ⟨none, rfl⟩
      | b :: w =>
        rcases bit b with rfl | rfl
        · exact ⟨none, rfl⟩
        · exact ⟨i (i (pass w)), rfl⟩
    · exact ⟨some (I :: O :: w), rfl⟩

theorem x11fi : X (i (i (f (i w)))) := by
  obtain ⟨v, e⟩ := first_zero w
  rw [e]
  exact x110

theorem x10fi : X (i (z (f (i w)))) := by
  obtain ⟨v, e⟩ := first_zero w
  rw [e]
  exact x100

theorem Done.tail {g : Input → Input} (p : Done g w) (h : g none = none) : Done g (g w) := by
  cases p with
  | stop => rw [h]; exact .stop
  | step t => exact t

theorem xf (p : X w) : X (f w) := p.tail rfl
theorem yt (p : Y w) : Y (i (f w)) := p.tail rfl

theorem Safe.zero (h : Safe w) : Safe (z w) := by
  constructor <;> try simp only [f0, f11, f101]
  · exact x0 h.xif
  · exact y0 h.x
  · exact h.xiif
  · exact yt h.y
  · exact y0 h.xizf
  · exact x111 h.yfiff
  · exact x101 h.yff
  · exact h.yfifif
  · exact h.yfif
  · exact y0 (x111 h.yfifff)
  · exact h.yfiffif
  · exact y0 x10fi

theorem safe100 (w) : Safe (i (z (z w))) := by
  constructor <;> try simp only [f100]
  · exact x100
  · exact y100
  all_goals exact .stop

theorem Safe.zig (h : Safe w) : Safe (i (z (i w))) := by
  constructor <;> try simp only [f0, f11, f101]
  · exact x101 h.yf
  · exact y101 h.y
  · exact x101 h.yfif
  · exact y0 h.xiif
  · exact y0 x11fi
  · exact x110
  · exact x100
  · exact y0 x100
  · exact y101 (y0 (xf h.x))
  · exact y0 x11fi
  · exact y0 x110
  · exact y0 x100

theorem triple (w) : Y (f (i (f (i (f (i (z w))))))) := by
  match w with
  | none | some [] => exact .stop
  | some (a :: w) =>
    rcases bit a with rfl | rfl
    · exact .stop
    · change Y (f (i (f (i (f (i (z (i (some w)))))))))
      simp only [f101]
      exact y0 x11fi

theorem Safe.pair (h : Safe w) (a : X (i (i w))) (b : X (i (z w))) (c : Y (i (z w))) :
    Safe (i (i w)) := by
  constructor <;> try simp only [f0, f11, f101]
  · exact a
  · exact y11 h.x
  · apply x101; rw [f0]; exact yt h.y
  · exact y0 b
  · exact y0 (x111 h.yfiff)
  · exact x110
  · exact x100
  · exact y0 x10fi
  · exact yt c
  · exact y0 x110
  · exact triple _
  · exact y0 x100

theorem safe (w : Word) : Safe (some w) := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    match w with
    | [] =>
      constructor
      · exact .step .stop
      · exact .step .stop
      all_goals exact .stop
    | a :: w =>
      have e : w.length + 1 = n := he
      rcases bit a with rfl | rfl
      · exact (prev w.length (by omega) w rfl).zero
      · match w with
        | [] =>
          constructor
          · exact .step .stop
          · exact .step .stop
          all_goals exact .stop
        | b :: w =>
          have e : w.length + 2 = n := he
          have h := prev w.length (by omega) w rfl
          rcases bit b with rfl | rfl
          · match w with
            | [] =>
              constructor
              · exact .step .stop
              · exact .step .stop
              all_goals exact .stop
            | c :: w =>
              have e : w.length + 3 = n := he
              rcases bit c with rfl | rfl
              · exact safe100 (some w)
              · exact (prev w.length (by omega) w rfl).zig
          · match w with
            | [] => exact h.pair (.step (.step .stop)) (.step .stop) (.step .stop)
            | c :: w =>
              have e : w.length + 3 = n := he
              have g := prev w.length (by omega) w rfl
              rcases bit c with rfl | rfl
              · exact h.pair (x110 (w := some w)) (x100 (w := some w)) (y100 (w := some w))
              · exact h.pair (x111 g.yfif) (x101 g.yf) (y101 g.y)

end Decidability.M4N2.Narrow.N56
