import Engine.IntervalBuffer
import Engine.ReserveMap

/-! The interval buffer is a reserve representation of an ordinary list.
Its local operations induce expression maps with explicit reserve charges. -/

namespace Engine.IntervalBuffer
variable {A S T : Type}

/-- The two-sided spare capacity is the available reserve. -/
def view (A : Type) : Reserve (List A) (Store A) where
  fits := Fits
  mono le h := h.mono le

theorem empty_view_fits [Inhabited A] (n : Nat) :
    (view A).fits n [] (empty n) :=
  empty_fits n

variable {u : Reserve S T} {f : S → List A} {g : T → Store A}
  {v : S → A} {w : T → A} {r rv : Nat}

/-- Prepending consumes one additional unit beyond the charge of the
input list expression. The value expression uses the same reserve. -/
theorem pushLeftMap (a : Reserve.Maps u (view A) f g r)
    (b : Reserve.Maps u (Reserve.same A) v w rv) :
    Reserve.Maps u (view A) (fun s => v s :: f s) (fun t => pushLeft (g t) (w t))
      (max (r + 1) rv) := by
  constructor
  intro n s t h
  have ha : Fits (n + 1) (f s) (g t) :=
    a.run (n + 1) s t (u.mono (by have := Nat.le_max_left (r + 1) rv; omega) h)
  have hv : w t = v s :=
    b.run n s t (u.mono (Nat.add_le_add_right (Nat.le_max_right _ _) n) h)
  change Fits n (v s :: f s) (pushLeft (g t) (w t))
  rw [hv]
  exact ha.pushLeft _

theorem pushRightMap (a : Reserve.Maps u (view A) f g r)
    (b : Reserve.Maps u (Reserve.same A) v w rv) :
    Reserve.Maps u (view A) (fun s => f s ++ [v s]) (fun t => pushRight (g t) (w t))
      (max (r + 1) rv) := by
  constructor
  intro n s t h
  have ha : Fits (n + 1) (f s) (g t) :=
    a.run (n + 1) s t (u.mono (by have := Nat.le_max_left (r + 1) rv; omega) h)
  have hv : w t = v s :=
    b.run n s t (u.mono (Nat.add_le_add_right (Nat.le_max_right _ _) n) h)
  change Fits n (f s ++ [v s]) (pushRight (g t) (w t))
  rw [hv]
  exact ha.pushRight _

theorem dropLeftMap (a : Reserve.Maps u (view A) f g r) :
    Reserve.Maps u (view A) (fun s => (f s).tail) (fun t => dropLeft (g t)) r :=
  ⟨fun n s t h => Fits.dropLeft (a.run n s t h)⟩

theorem dropRightMap (a : Reserve.Maps u (view A) f g r) :
    Reserve.Maps u (view A) (fun s => (f s).dropLast) (fun t => dropRight (g t)) r :=
  ⟨fun n s t h => Fits.dropRight (a.run n s t h)⟩

theorem sizeMap (a : Reserve.Maps u (view A) f g r) :
    Reserve.Maps u (Reserve.same Nat) (fun s => (f s).length) (fun t => size (g t)) r :=
  ⟨fun n s t h => Fits.length (a.run n s t h)⟩

variable {i : S → Nat} {j : T → Nat} {ri : Nat}

/-- Independent observations can share their reserve, including an
input-dependent fallback value. -/
theorem readMapWith (a : Reserve.Maps u (view A) f g r)
    (index : Reserve.Maps u (Reserve.same Nat) i j ri)
    (fallback : Reserve.Maps u (Reserve.same A) v w rv) :
    Reserve.Maps u (Reserve.same A) (fun s => ((f s)[i s]?).getD (v s))
      (fun t => read (g t) (j t) (w t)) (max (max r ri) rv) := by
  constructor
  intro n s t h
  have hl := Nat.le_max_left (max r ri) rv
  have ha : Fits n (f s) (g t) :=
    a.run n s t (u.mono (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_left r ri) hl) n) h)
  have hi : j t = i s :=
    index.run n s t (u.mono (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_right r ri) hl) n) h)
  have hv : w t = v s :=
    fallback.run n s t (u.mono (Nat.add_le_add_right (Nat.le_max_right _ _) n) h)
  change read (g t) (j t) (w t) = ((f s)[i s]?).getD (v s)
  rw [hi, hv]
  simpa only [List.getD_eq_getElem?_getD] using ha.getD (i s) (v s)

theorem readMap (a : Reserve.Maps u (view A) f g r)
    (index : Reserve.Maps u (Reserve.same Nat) i j ri) (fallback : A) :
    Reserve.Maps u (Reserve.same A) (fun s => ((f s)[i s]?).getD fallback)
      (fun t => read (g t) (j t) fallback) (max r ri) := by
  simpa only [Nat.max_zero] using readMapWith a index (Reserve.Maps.constant u fallback)

theorem headMap (a : Reserve.Maps u (view A) f g r) (fallback : A) :
    Reserve.Maps u (Reserve.same A) (fun s => (f s).headD fallback)
      (fun t => read (g t) 0 fallback) r := by
  constructor
  intro n s t h
  change read (g t) 0 fallback = (f s).headD fallback
  rw [List.headD_eq_getD]
  exact Fits.getD (a.run n s t h) 0 fallback

theorem writeMap (a : Reserve.Maps u (view A) f g r)
    (index : Reserve.Maps u (Reserve.same Nat) i j ri)
    (value : Reserve.Maps u (Reserve.same A) v w rv) :
    Reserve.Maps u (view A) (fun s => (f s).set (i s) (v s))
      (fun t => write (g t) (j t) (w t)) (max (max r ri) rv) := by
  constructor
  intro n s t h
  have hl := Nat.le_max_left (max r ri) rv
  have ha : Fits n (f s) (g t) :=
    a.run n s t (u.mono (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_left r ri) hl) n) h)
  have hi : j t = i s :=
    index.run n s t (u.mono (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_right r ri) hl) n) h)
  have hv : w t = v s :=
    value.run n s t (u.mono (Nat.add_le_add_right (Nat.le_max_right _ _) n) h)
  change Fits n ((f s).set (i s) (v s)) (write (g t) (j t) (w t))
  rw [hi, hv]
  exact ha.write _ _

end Engine.IntervalBuffer
