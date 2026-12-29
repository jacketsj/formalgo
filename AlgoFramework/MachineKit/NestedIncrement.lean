import MachineKit.Stratified

/-! A growing parameter slice may control the additive growth of another
live slice. Its own growth can be bounded using independent protected data. -/

namespace MachineKit.Control.SliceIncrement

open Engine

/-- Accumulate the growth of an intermediate slice, then use its enlarged
cap to bound the cumulative increment of the outer live slice. -/
def nested {A : Type} [Layout A] {keep bounded live : A → A} {p : Kernel A A}
    (inner : SliceIncrement keep bounded bounded p) (fixed : Preserves keep keep p)
    (outer : SliceIncrement bounded live live p) (kb : Protected bounded keep) (g : A → Prop) :
    SliceIncrement bounded live live (Kernel.loop g p) := by
  let C := Envelope.stable.drift inner.delta
  let growth := C.thenDo outer.delta
  let D := Envelope.stable.drift growth
  let bound := C.add D
  refine { delta := bound, sound := ?_ }
  intro m n x y k hm hmn hlive hbounded hr
  have aux : ∀ {a b j}, Kernel.Repeat g p a b j → ∀ t,
      SizeOK m (keep a) → SizeOK (C.eval m t) (bounded a) →
      SizeOK (n + bound.eval m t) (live a) → SizeOK (n + bound.eval m (t + j)) (live b) := by
    intro a b j path
    induction path with
    | @stop a _ =>
      intro t _ _ h
      exact h.widen (Nat.add_le_add_left (bound.mono le_rfl (Nat.le_add_right _ _)) n)
    | @step a b z i j _ body tail ih =>
      intro t hkeep hbounded hlive
      let u := t + 1 + i
      have hbase := C.covers m t
      have hCu := C.mono (m := m) (n := m) le_rfl (show t ≤ u by omega)
      have hnew := inner.sound hm hbase hbounded hkeep body
      have hi := inner.delta.mono (m := m) (n := m) le_rfl (show i ≤ u by omega)
      have hC : C.eval m t + inner.delta.eval m i ≤ C.eval m u :=
        drift_step inner.delta (by omega) hi
      have hbig : C.eval m t ≤ n + bound.eval m t := by
        change C.eval m t ≤ n + (C.eval m t + D.eval m t)
        omega
      have houter := outer.sound (hm.trans_le hbase) hbig hlive hbounded body
      have ho : outer.delta.eval (C.eval m t) i ≤ growth.eval m u :=
        outer.delta.mono hCu (by omega)
      have hD : D.eval m t + outer.delta.eval (C.eval m t) i ≤ D.eval m u :=
        drift_step growth (by omega) ho
      have hl : SizeOK (n + bound.eval m u) (live b) := by
        apply houter.widen
        change n + (C.eval m t + D.eval m t) + outer.delta.eval (C.eval m t) i ≤
          n + (C.eval m u + D.eval m u)
        omega
      have result := ih u (fixed hm hkeep body) (hnew.widen hC) hl
      simpa only [u, Nat.add_assoc] using result
  simpa only [Nat.zero_add] using aux hr 0 (kb.sound hm hbounded) (hbounded.widen (C.covers _ _))
    (hlive.widen (Nat.le_add_right _ _))

end MachineKit.Control.SliceIncrement
