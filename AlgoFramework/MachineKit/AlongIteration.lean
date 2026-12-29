import Engine.Computes
import MachineKit.Along
import MachineKit.IterationBound

/-! Close a group of mutually dependent fields under an additive
recurrence. A bound obtained in this way is available to every later
group, with no restriction on the number of groups. -/
namespace MachineKit.Control
open Engine
variable {A B C : Type} [Layout A] [Layout B] [Layout C]

theorem Source.pair {f : A → B} {g : A → C} (a : Source f) (b : Source g) :
    Source (fun x => (f x, g x)) :=
  ⟨fun h => SizeOK.pair_iff.mpr ⟨a.sound h, b.sound h⟩⟩

/-- A single application may use the current maximum from any field in
this group. Each of its other operands has a previously proven bound. -/
def Along.close (u : A → A) (field : A → B) (start : Source field)
    (inc : Increment u field (fun x => field (u x))) : Along u field where
  bound := Envelope.stable.drift inc.delta
  sound := by
    intro m x hm hx k
    change SizeOK (m + k * inc.delta.eval m k) (field (u^[k] x))
    induction k with
    | zero => simpa using start.sound hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply (inc.sound hm hx k _ (Nat.le_add_right _ _) ih).widen
      calc
        _ = m + (k + 1) * inc.delta.eval m k := by rw [Nat.succ_mul, Nat.add_assoc]
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (inc.delta.mono
          le_rfl (Nat.le_succ k))) _

/-- Every concrete loop prefix agrees with the corresponding iterate
of its mathematical update. Intermediate computations may vary. -/
def IterationBound.ofComputes {p : Kernel A A} {u : A → A}
    (h : p.Computes u) (a : Along u id) : IterationBound p where
  cap := a.bound
  inv m k y := ∃ x, SizeOK m x ∧ y = u^[k] x
  start hx := ⟨_, hx, rfl⟩
  step := by
    rintro m k x y j ⟨s, hs, rfl⟩ hr
    exact ⟨s, hs, by rw [h.eq hr, Function.iterate_succ_apply']⟩
  fits := by
    rintro m k x hm ⟨s, hs, rfl⟩
    exact a.sound hm hs k

end MachineKit.Control
