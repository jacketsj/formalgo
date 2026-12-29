import Engine.NaturalMassTreePlan
import Engine.NaturalMassForest

/-!
# Staged capped-ticket queries

A Boolean comparison embedded into a tuple can be expanded into
an opaque decidable eliminator during a larger storage placement.
Expose the test as a branch after computing the integer ticket once.
Both the ordinary and offset-tree queries share this plan.
-/

namespace Engine.NaturalMassTree

abbrev TicketRequest (A : Type) := Nat × Nat × A × Nat × Nat × Nat
abbrev TicketFrame (A : Type) := Nat × Nat × A × Nat

def ticketFrame (x : TicketRequest A) : TicketFrame A :=
  (x.1,x.2.1,x.2.2.1,ticket x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

def selectWith (move : A → Cursor → Cursor) (root : A → Nat) (x : TicketRequest A) : Nat :=
  let z := ticketFrame x
  if z.2.2.2 ≤ root z.2.2.1 then
    ((move z.2.2.1)^[z.1] (1,z.2.2.2)).1-z.2.1
  else z.2.1

def selectWithPlan (move : A → Cursor → Cursor) (root : A → Nat) :
    Algorithm (selectWith move root) :=
  let active := ((Algorithm.iterateWith move).first Nat).prepare
    (fun z : TicketFrame A => ((z.1,z.2.2.1,(1,z.2.2.2)),z.2.1))
  ((Algorithm.branch (fun z : TicketFrame A => z.2.2.2 ≤ root z.2.2.1)
    (active.map (fun z : Cursor × Nat => z.1.1-z.2))
    (Algorithm.act (fun z : TicketFrame A => z.2.1))).prepare ticketFrame).congr (fun _ => rfl)

theorem selectWithPlan_cost_le (move : A → Cursor → Cursor) (root : A → Nat) (x : TicketRequest A) :
    (selectWithPlan move root).cost x ≤ 2*x.1+8 := by
  change 1+(1+max (1+(2*x.1+4)+1) 1) ≤ _
  omega

def selectPlanStaged : Algorithm select :=
  (selectWithPlan move (fun t => read t 1)).congr (fun _ => rfl)

theorem selectPlanStaged_cost_le (x : Input) : selectPlanStaged.cost x ≤ selectPlan.cost x+2 := by
  have h := selectWithPlan_cost_le move (fun t => read t 1) x
  change selectPlanStaged.cost x ≤ 2*x.1+8 at h
  change _ ≤ 1+(2*x.1+4)+1+2
  omega

namespace Forest

def selectAtPlanStaged : Algorithm selectAt :=
  (selectWithPlan moveAt (fun s => readAt s 1)).congr (fun _ => rfl)

theorem selectAtPlanStaged_cost_le (x : Request) :
    selectAtPlanStaged.cost x ≤ selectAtPlan.cost x+2 := by
  have h := selectWithPlan_cost_le moveAt (fun s => readAt s 1) x
  change selectAtPlanStaged.cost x ≤ 2*x.1+8 at h
  change _ ≤ 1+(2*x.1+4)+1+2
  omega

end Forest
end Engine.NaturalMassTree
