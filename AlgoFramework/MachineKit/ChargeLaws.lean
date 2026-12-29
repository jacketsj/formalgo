import Engine.Charged
import MachineKit.Variant

/-! One set of observation laws for priced values, shared by the
control and data representation passes. -/
namespace MachineKit.Control.Quote.Charges
open Lean Engine

private theorem valueIf {A : Type} (p : Prop) [Decidable p] (a b : Charged A) :
    (if p then a else b).value = if p then a.value else b.value := by split <;> rfl

private theorem costIf {A : Type} (p : Prop) [Decidable p] (a b : Charged A) :
    (if p then a else b).cost = if p then a.cost else b.cost := by split <;> rfl

-- A match on an optional value may be exposed before a data view
-- gets to interpret its observation. Restore the defaulting operation
-- regardless of the arbitrary payload supplied in the empty case.
private theorem recoverGetD {A : Type} (o : Option A) (fallback other : A) :
    (if o.isSome = true then o.getD fallback else other) = o.getD other := by
  cases o <;> rfl

def projections : List Name :=
  [``recoverGetD, ``valueIf, ``costIf, ``Charged.free_value, ``Charged.free_cost,
   ``Charged.pay_value, ``Charged.pay_cost, ``Charged.map_value, ``Charged.map_cost,
   ``Charged.thenDo_value, ``Charged.thenDo_cost, ``Variant.headOption]

end MachineKit.Control.Quote.Charges
