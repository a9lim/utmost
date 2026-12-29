import Decidability.M4N2.Counters.NestedAT2O1Ca
import Decidability.M4N2.Counters.NestedAT2O1Cb
import Decidability.M4N2.Counters.NestedAT2O1Cc
import Decidability.M4N2.Counters.NestedAT2O1Cd

/-!
# AT2: every 1-ending word stops

The chain of `NestedAT2O1Data`, put together: each closure of `NestedAT2O1Ca` … `Cd` shows that the
words of its pattern stop, given the patterns before it, and `0^7 1` comes from the identity
`F^2(X 0^7 1) = G^3(X) 000 1 00 111` (`id_g71`, by evaluating the rules with `X` unknown) and the
image of `G^3`, which ends in `000`, `0011` or `111` (`g3_sub`). The last pattern is `1`, so every
word whose nearest cell is `1` (in tape order, every word that ends in `1`) stops: `stops_one`.
-/

namespace Decidability.M4N2.Counters.NestedAT2

/-- `F^2(X 0^7 1) = G^3(X) 000 1 00 111`. -/
theorem id_g71 (x : List Bool) :
    (F (g71 ++ x)).bind F =
      (((G x).bind G).bind G).map
        (fun c => true :: true :: true :: false :: false :: true :: false :: false :: false :: c) := by
  show (F (true :: false :: false :: false :: false :: false :: false :: false :: x)).bind F = _
  simp

/-- The abstract image of `G^3`. -/
def g3img : PT := setA false (setA false (setA false .all))

/-- `000 1 00 111`, nearest cell first. -/
def suf71 : List Bool := [true, true, true, false, false, true, false, false, false]

theorem g3_sub : subsumed (pfx suf71 g3img) K4 = true := by decide +kernel

theorem allStop_g71 (hK : AllStop K4) : AllStop (pfx g71 .all) := by
  intro w hw
  obtain ⟨x, rfl⟩ := pfx_all_covers g71 w hw
  have e := id_g71 x
  apply stops_of_F
  cases h1 : F (g71 ++ x) with
  | stop => trivial
  | fuel => exact absurd h1 (F_ne_fuel _)
  | word c1 =>
    show Stops c1
    rw [h1, Res.bind_word] at e
    apply stops_of_F
    rw [e]
    cases h2 : G x with
    | stop => trivial
    | fuel => exact absurd h2 (G_ne_fuel _)
    | word a =>
      cases h3 : G a with
      | stop => simp [h3, StopsR]
      | fuel => exact absurd h3 (G_ne_fuel _)
      | word b =>
        cases h4 : G b with
        | stop => simp [h3, h4, StopsR]
        | fuel => exact absurd h4 (G_ne_fuel _)
        | word c =>
          simp only [Res.bind_word, h3, h4, Res.map_word, StopsR]
          apply hK
          have hc : g3img.covers c = true := setA_sound false _ b c
            (setA_sound false _ a b (setA_sound false _ x a rfl h2) h3) h4
          exact covers_of_subsumed _ _ _ g3_sub ((covers_pfx suf71 g3img c).trans hc)

theorem allStop_K0 : AllStop K0 := allStop_cf0

theorem allStop_K1 : AllStop K1 :=
  allStop_union allStop_K0 (closeT_sound 23 K0 allStop_K0 80 _ o1_s1)

theorem allStop_K2 : AllStop K2 :=
  allStop_union allStop_K1 (closeT_sound 23 K1 allStop_K1 80 _ o1_s2)

theorem allStop_K3 : AllStop K3 :=
  allStop_union allStop_K2 (closeT_sound 23 K2 allStop_K2 80 _ o1_s3)

theorem allStop_K4 : AllStop K4 :=
  allStop_union allStop_K3 (closeT_sound 23 K3 allStop_K3 80 _ o1_s4)

theorem allStop_K5 : AllStop K5 := allStop_union allStop_K4 (allStop_g71 allStop_K4)

theorem allStop_K6 : AllStop K6 :=
  allStop_union allStop_K5 (closeT_sound 23 K5 allStop_K5 80 _ o1_z14)

theorem allStop_K7 : AllStop K7 :=
  allStop_union allStop_K6 (closeT_sound 23 K6 allStop_K6 80 _ o1_p1)

theorem allStop_K8 : AllStop K8 :=
  allStop_union allStop_K7 (closeT_sound 23 K7 allStop_K7 80 _ o1_p2)

theorem allStop_K9 : AllStop K9 :=
  allStop_union allStop_K8 (closeT_sound 23 K8 allStop_K8 80 _ o1_p3)

theorem allStop_K10 : AllStop K10 :=
  allStop_union allStop_K9 (closeT_sound 23 K9 allStop_K9 80 _ o1_p4)

theorem allStop_K11 : AllStop K11 :=
  allStop_union allStop_K10 (closeT_sound 28 K10 allStop_K10 80 _ o1_s5)

theorem allStop_K12 : AllStop K12 :=
  allStop_union allStop_K11 (closeT_sound 23 K11 allStop_K11 80 _ o1_cb)

theorem allStop_K13 : AllStop K13 :=
  allStop_union allStop_K12 (closeT_sound 23 K12 allStop_K12 80 _ o1_l1)

theorem allStop_K14 : AllStop K14 :=
  allStop_union allStop_K13 (closeT_sound 23 K13 allStop_K13 80 _ o1_l2)

theorem allStop_K15 : AllStop K15 :=
  allStop_union allStop_K14 (closeT_sound 23 K14 allStop_K14 80 _ o1_l3)

theorem allStop_K16 : AllStop K16 :=
  allStop_union allStop_K15 (closeT_sound 23 K15 allStop_K15 80 _ o1_l4)

theorem allStop_K17 : AllStop K17 :=
  allStop_union allStop_K16 (closeT_sound 23 K16 allStop_K16 80 _ o1_l5)

theorem allStop_K18 : AllStop K18 :=
  allStop_union allStop_K17 (closeT_sound 23 K17 allStop_K17 80 _ o1_l6)

/-- Every word whose nearest cell is `1` stops (the 1-ending half, in tape order). -/
theorem stops_one (x : List Bool) : Stops (true :: x) :=
  allStop_K18 _ (by
    rw [K18, covers_union, show (pfx l6 .all).covers (true :: x) = true from covers_pfx_all [true] x]
    simp)

end Decidability.M4N2.Counters.NestedAT2
