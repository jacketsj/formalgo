import Engine.Library.GroupRuns.Correct
import Engine.Charged

/-!
# Structural charges for grouping sparse records

The digit passes are charged by their indexed radix algorithm. Around
that plan we count a traversal into an array, gathering records, and
a single right fold. Costs are abstract traversal units.
-/

namespace Engine.Library.GroupRuns

variable {u : Nat} {α : Type}

/-- Charge gathering and the cons-only run fold per record. -/
def groupPlan (xs : List (Fin u × α)) : Charged (List (Fin u × List α)) :=
  match xs with
  | [] => Charged.pay 1 []
  | x :: ys =>
    let a := (x :: ys).toArray
    let orderPlan := Radix.plan Array.size (fun _ => u) (key x)
    (Charged.pay (a.size + 1) a).thenDo fun b =>
      (Charged.pay (orderPlan.cost b) (Radix.order Array.size (fun _ => u) (key x) b)).thenDo
        fun is => Charged.pay (4 * is.length + 1) (runs (is.map (fetch x b)))

-- Sketch: Erasing charges gives the radix-ordered run fold.
theorem groupPlan_value (xs : List (Fin u × α)) : (groupPlan xs).value = group xs := by
  cases xs <;> rfl

-- Sketch: Gathering sees one record per original input, including ties.
theorem groupPlan_cost (xs : List (Fin u × α)) :
    (groupPlan xs).cost ≤ (u.log2 + 1) * (5 * xs.length + 18) + 8 * xs.length + 13 := by
  cases xs with
  | nil => simp [groupPlan]
  | cons x xs =>
    have hp := (Radix.order_perm Array.size (fun _ => u) (key x)
      (x :: xs).toArray).length_eq
    simp only [groupPlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value,
      order_cost, hp, List.length_range, List.size_toArray]
    omega

end Engine.Library.GroupRuns
