import Decidability.M4N2.Gliders.T19M7.Trits.TriCross

/-!
# T19 trit extension from a single binary seed

Starting with 001, each appended trit invokes at most one ordinary J
call. All costs add, and the total is the exact number of blanks.
The binary history is also the residual program for every suffix
and for either endpoint convention.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Online

open Utmost W Result Joint Suffix Cross

abbrev text (k : Nat) (s : Word) := put I k (O :: O :: s)

variable {b x u z : W} {v r : Tri.Result} {w s y p : Word} {k a j n : Nat}

def Done (x : W) (a : Nat) := Start e x (put O a []) hit

theorem done_iff : Accept x ↔ ∃ a, Done x a := by
  rw [Tri.iff_hits,Hits]
  exact exists_congr fun k => (Cross.single x [] k).symm

theorem before (g : Done (cat x z) k) : Done x k := by
  obtain ⟨v,p⟩ := run_total (exit x) (put O k [])
  change Suffix.Run shift _ _ _ at g
  cases v with
  | hit => exact p
  | nextW _ | exit _ =>
    obtain ⟨_,_,a⟩ := run_extend p (by simp)
    cases (a e z).det g

theorem finish_hit (q : W → W) (w : Word) : Suffix.Run q hit w hit := by
  induction w with
  | nil => exact .nil _
  | cons j w ih =>
    rcases bit j with rfl|rfl
    · exact .zero .stay ih
    · exact .one ih

theorem auto (g : FitsP y) : Residual e e y hit := by
  obtain ⟨k,s,rfl⟩ := g
  rw [shape,asc_empty]
  exact ⟨_,.endWord,finish_hit _ _⟩

structure Log (x : W) (a : Nat) (y : Word) : Prop where
  label : FitsP y
  length : y.length = width x + a + 2
  exact : ∀ {k}, Done x k → a ≤ k
  effect : ∀ {b z p v}, Start b (cat x z) (put O a p) v ↔ Residual b z (y ++ p) v

theorem Log.done (g : Log x a y) : Done x a := by
  change Start e x (put O a []) hit
  rw [← cat_e x,g.effect,List.append_nil]
  exact auto g.label

theorem Log.accept (g : Log x a y) : Accept x :=
  done_iff.mpr ⟨_,g.done⟩

theorem seed : Log e 1 [O,O,I] where
  label := ⟨0,[I],rfl⟩
  length := rfl
  exact := by
    intro k h
    cases k with
    | zero => cases h
    | succ k => omega
  effect := by
    intro b z p v
    exact onN.trans (shape (k := 0)).symm

theorem text_append (k : Nat) (s p : Word) :
    text k s ++ p = text k (s ++ p) := by
  rw [text,text,Control.put_append]
  rfl

theorem text_iff :
    Residual b z (text k s ++ p) v ↔ Finish b (asc b k z) (s ++ p) v := by
  rw [text_append]; exact shape

theorem triple (g : J w (some y)) (d : y.length = w.length+2+j) (p : Word) :
    Action (w ++ put O j p) (y ++ p) := by
  obtain ⟨i,e,f⟩ := Space.one g _ rfl
  have a : i = j := by omega
  subst i
  exact act (f y.length (by omega) p)

theorem fits (g : J w (some y)) : FitsP y := by
  obtain ⟨_,d,_⟩ := Space.one g _ rfl
  have h := (triple g d []).1
  rwa [List.append_nil] at h

theorem cap (w : Word) (k : Nat) : Start e e (w ++ put O k []) hit ↔
    ∃ y, J w (some y) ∧ y.length ≤ w.length+2+k := by
  rw [Cross.hit_iff]
  exact (Joint.exact_prefix _ _).symm.trans (Space.limit _ _)

abbrev last (x : W) (d : W → W) := cat x (d e)

inductive Route : Word → (W → W) → Word → Nat → Prop where
 | zero (s : Word) : Route (I :: s) o s 1
 | one (s : Word) : Route s i s 0
 | marker (s : Word) : Route s t (I :: s) 0

variable {d : W → W} {m : Nat}

theorem Route.join (g : Route y d w m) (x z : W) :
    cat (last x d) z = cat x (d z) := by
  cases g <;> rw [last,assoc] <;> rfl

theorem Route.size (g : Route y d w m) (x : W) :
    width (last x d) + y.length = width x + 2 + w.length + m := by
  cases g <;> simp only [last,width_cat,width,List.length_cons] <;> omega

theorem asc_shift (b : W) (k : Nat) (x : W) : asc b k (jump b x) = asc b (k+1) x := by
  rw [← show asc b 1 x = jump b x from rfl,← asc_add,Nat.add_comm]

theorem Route.next (g : Route y d w m) (t : FitsP y) :
    Residual b (d z) (y ++ p) v ↔ Start b (asc b m z) (w ++ p) v := by
  cases g with
  | one y =>
    obtain ⟨k,s,rfl⟩ := t
    rw [text_append]
    exact same ⟨_,_,rfl⟩
  | marker y =>
    obtain ⟨k,s,rfl⟩ := t
    change Residual b (W.t z) (text k s ++ p) v ↔
      Start b z (text (k+1) s ++ p) v
    rw [text_iff,text_append,lift_one,asc]
    change Finish b _ _ _ ↔ Finish b (asc b (k+1) (i z)) _ _
    rw [← asc_shift]; rfl
  | zero y =>
    obtain ⟨k,s,h⟩ := t
    cases k with
    | zero => cases h
    | succ k =>
      cases h
      change Residual b (o z) (text (k+1) s ++ p) v ↔
        Start b (jump b z) (text k s ++ p) v
      rw [text_iff,text_append,lift_one,← asc_shift]; rfl

theorem transport (l : Log x a y) (g : Route y d w m) :
    Start b (cat (last x d) z) (put O a p) v ↔
      Start b (asc b m z) (w ++ p) v := by
  rw [g.join,l.effect,g.next l.label]

theorem budget (l : Log x a y) (g : Route y d w m) :
    Done (last x d) (a+k) ↔ ∃ z, J w (some z) ∧ z.length ≤ w.length+2+k := by
  unfold Done
  rw [put_add,← cat_e (last x d),transport l g,asc_empty,cap]

theorem route_iff (l : Log x a y) (g : Route y d w m) :
    Accept (last x d) ↔ Live.Success w := by
  rw [done_iff]
  constructor
  · rintro ⟨k,h⟩
    have := l.exact (before (z := d e) h)
    obtain ⟨z,p,_⟩ := (budget l g (k:=k-a)).mp (by rwa [Nat.add_sub_of_le this])
    exact ⟨_,p⟩
  · rintro ⟨z,p⟩
    exact ⟨_,(budget l g (k:=z.length)).mpr ⟨_,p,by omega⟩⟩

theorem continued (l : Log x a y) (g : Route y d w m)
    (h : J w (some s)) (c : s.length = w.length+2+j) :
    Log (last x d) (a+j) (put I m s) where
  label := by
    obtain ⟨k,p,rfl⟩ := fits h
    exact ⟨m+k,p,(put_add _ _ _ _).symm⟩
  length := by
    have := g.size x
    have := l.length
    rw [length_put]; omega
  exact := by
    intro k t
    have e := l.exact (before (z := d e) t)
    obtain ⟨_,u,f⟩ := (budget l g (k:=k-a)).mp (by rwa [Nat.add_sub_of_le e])
    cases Space.unique h u
    omega
  effect := by
    intro b z p v
    have t : FitsP (s ++ p) := by
      obtain ⟨k,q,rfl⟩ := fits h
      rw [Control.put_append]
      exact ⟨_,_,rfl⟩
    rw [put_add,transport l g,(triple h c p).2,Control.put_append,front t]

theorem initial_zero (l : Log x a (O :: s)) :
    Log (last x o) a (O :: O :: O :: s) where
  label := ⟨0,_,rfl⟩
  length := by
    have := l.length
    simp only [last,width_cat,width,List.length_cons] at *
    omega
  exact := fun h => l.exact (before h)
  effect := by
    intro b z p v
    obtain ⟨k,u,g⟩ := l.label
    cases k with
    | succ k => cases g
    | zero =>
      cases g
      rw [last,assoc]
      change Start b (cat x (o z)) _ _ ↔ _
      rw [l.effect]
      change Residual b (o z) (text 0 u ++ p) v ↔ Residual b z (text 0 (O :: O :: u) ++ p) v
      rw [text_iff,text_iff]
      exact Cross.zero

/-- Generate the binary word online. Each premise J w (some s)
requires an ordinary return, including any needed blanks. -/
inductive History : W → Word → Prop where
 | root : History e [O,O,I]
 | push {x : W} {s : Word} : History x (O :: s) →
     History (last x o) (O :: O :: O :: s)
 | run {x : W} {y w s : Word} {d : W → W} {m : Nat} :
     History x y → Route y d w m → J w (some s) → History (last x d) (put I m s)

theorem History.sound (h : History x y) : ∃ a, Log x a y := by
  induction h with
  | root => exact ⟨_,seed⟩
  | push _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,initial_zero p⟩
  | run _ g t ih =>
    obtain ⟨_,p⟩ := ih
    obtain ⟨_,d,_⟩ := Space.one t _ rfl
    exact ⟨_,continued p g t d⟩

theorem History.result (h : History x y) : Accept x := by
  obtain ⟨_,l⟩ := h.sound
  exact l.accept

theorem History.gap (h : History x y) :
    y.length = width x + (y.length-width x-2) + 2 ∧
    Done x (y.length-width x-2) ∧ ∀ k, Done x k → y.length-width x-2 ≤ k := by
  obtain ⟨a,l⟩ := h.sound
  have := l.length
  rw [show y.length-width x-2 = a by omega]
  exact ⟨this,l.done,fun _ p => l.exact p⟩

theorem History.advance (h : History x y) (g : Route y d w m)
    (a : Accept (last x d)) : ∃ z, History (last x d) z := by
  obtain ⟨_,p⟩ := h.sound
  obtain ⟨_,t⟩ := (route_iff p g).mp a
  exact ⟨_,.run h g t⟩

theorem snoc (x : W) : x = e ∨ ∃ u,
    x = last u o ∨ x = last u i ∨ x = last u t := by
  induction x with
  | e => exact .inl rfl
  | o x ih =>
    right
    rcases ih with rfl|⟨u,rfl|rfl|rfl⟩
    · exact ⟨e,.inl rfl⟩
    · exact ⟨o u,.inl rfl⟩
    · exact ⟨o u,.inr (.inl rfl)⟩
    · exact ⟨o u,.inr (.inr rfl)⟩
  | i x ih =>
    right
    rcases ih with rfl|⟨u,rfl|rfl|rfl⟩
    · exact ⟨e,.inr (.inl rfl)⟩
    · exact ⟨i u,.inl rfl⟩
    · exact ⟨i u,.inr (.inl rfl)⟩
    · exact ⟨i u,.inr (.inr rfl)⟩
  | t x ih =>
    right
    rcases ih with rfl|⟨u,rfl|rfl|rfl⟩
    · exact ⟨e,.inr (.inr rfl)⟩
    · exact ⟨t u,.inl rfl⟩
    · exact ⟨t u,.inr (.inl rfl)⟩
    · exact ⟨t u,.inr (.inr rfl)⟩

theorem complete (h : Accept x) : ∃ y, History x y := by
  generalize e : width x = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    rcases snoc x with rfl|⟨u,rfl|rfl|rfl⟩
    · exact ⟨_,.root⟩
    · obtain ⟨y,g⟩ := ih (width u) (by simp only [last,width_cat,width] at e; omega)
        (prefix_closed (w := u) h) rfl
      obtain ⟨_,l⟩ := g.sound
      obtain ⟨k,s,rfl⟩ := l.label
      cases k with
      | zero => exact ⟨_,.push g⟩
      | succ k => exact g.advance (.zero _) h
    · obtain ⟨_,g⟩ := ih (width u) (by simp only [last,width_cat,width] at e; omega)
        (prefix_closed (w := u) h) rfl
      exact g.advance (.one _) h
    · obtain ⟨_,g⟩ := ih (width u) (by simp only [last,width_cat,width] at e; omega)
        (prefix_closed (w := u) h) rfl
      exact g.advance (.marker _) h

theorem iff_accept : (∃ y, History x y) ↔ Accept x :=
  ⟨fun ⟨_,h⟩ => h.result, complete⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Online
