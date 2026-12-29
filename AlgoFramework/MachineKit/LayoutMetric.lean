import Engine.WordMetric
import MachineKit.RowChanges

/-!
# Bounding the input metric from a live layout

A flat word contributes one cell. A packed array contributes its
length word and a payload whose length already fits the live cap.
The product layout sums these bounds.
-/

namespace MachineKit.Control

open Formalgo Formalgo.Lib.IR Engine Layout

class Layout.MetricBound (A : Type) [Layout A] [Formalgo.Code A Nat] : Prop where
  bound : ∀ {m : Nat} {x : A}, SizeOK m x → inputMetric x ≤ width (A := A) * m

namespace Layout.MetricBound

instance nat : MetricBound Nat where
  bound := by
    intro m x h
    have hx := SizeOK.nat_iff.mp h
    change inputMetric x ≤ 1 * m
    rw [one_mul]
    exact WordMetric.metric_le (WordMetric.nat hx.le) (show 1 ≤ m by omega)

instance list : MetricBound (List Nat) where
  bound := by
    intro m xs h
    obtain ⟨hl,hv⟩ := SizeOK.list_iff.mp h
    change inputMetric xs ≤ 1 * m
    rw [one_mul]
    apply WordMetric.metric_le (WordMetric.list hl.le (fun v h => WordMetric.nat (hv v h).le))
    change (xs.length :: xs.flatMap (fun v => [v])).length ≤ m
    simpa using Nat.succ_le_of_lt hl

variable {A B : Type} [Formalgo.Code A Nat] [Formalgo.Code B Nat]

instance packed : MetricBound (List (A × B)) where
  bound := by
    intro m xs h
    have hz : SizeOK m (MachineKit.Control.rows xs) := ⟨h.fits, h.bounded⟩
    obtain ⟨hn, hv⟩ := SizeOK.pair_iff.mp hz
    obtain ⟨hl, hh⟩ := SizeOK.list_iff.mp hv
    change inputMetric xs ≤ 2 * m
    apply WordMetric.metric_le
    · intro w hw
      change w ∈ xs.length :: (MachineKit.Control.rows xs).2 at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (SizeOK.nat_iff.mp hn).le.trans (by omega)
      · exact (hh w hw).le.trans (by omega)
    · change (MachineKit.Control.rows xs).2.length + 1 ≤ 2 * m
      exact (Nat.succ_le_of_lt hl).trans (by omega)

instance pair [Layout A] [Layout B] [MetricBound A] [MetricBound B] :
    MetricBound (A × B) where
  bound := by
    intro m x h
    obtain ⟨ha, hb⟩ := SizeOK.pair_iff.mp h
    have h1 := bound ha
    have h2 := bound hb
    change inputMetric x ≤ (width (A := A) + width (A := B)) * m
    rw [Nat.add_mul]
    apply WordMetric.metric_le
    · exact WordMetric.prod
        (fun _ hw => (le_inputMetric x.1 hw).trans (h1.trans (Nat.le_add_right _ _)))
        (fun _ hw => (le_inputMetric x.2 hw).trans (h2.trans (Nat.le_add_left _ _)))
    · change (words x.1 ++ words x.2).length ≤ _
      rw [List.length_append]
      exact Nat.add_le_add ((length_le_inputMetric _).trans h1)
        ((length_le_inputMetric _).trans h2)

end Layout.MetricBound
end MachineKit.Control
