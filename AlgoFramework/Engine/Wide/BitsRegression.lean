import Engine.Wide.BitsMulExact
import Engine.Wide.BitsDivExact

/-! Regression checks of the actual operation regions. Small
literal encodings exercise endian order, full carry and borrow
chains, truncated intermediate arithmetic, and restoring division
including its zero-divisor convention. The assertions use each
region's certified kernel, with the corresponding source result
reduced on the concrete input. -/
namespace Engine.Wide.Bits
open Engine MachineKit.Control

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem checked {f : Pair → List Nat} (r : VerifiedRegion f)
    (x : Pair) (y : List Nat) (h : f x=y) :
    r.plan.kernel.Meets x (fun z=>z=y) (r.plan.cost x) :=
  (r.plan.correct x).weaken (fun _ hz=>hz.trans h) le_rfl

example : encode 5 21=[1,0,1,0,1] := by decide
example : decode [1,0,1,0,1]=21 := by decide

-- Carry across three consecutive set places.
example : addRegion.plan.kernel.Meets (encode 4 7,encode 4 1) (fun z=>z=[0,0,0,1])
    (addRegion.plan.cost (encode 4 7,encode 4 1)) := checked addRegion _ _ (by decide)

-- A fully set column discards its outgoing carry at the fixed radix.
example : addRegion.plan.kernel.Meets (encode 4 15,encode 4 1) (fun z=>z=encode 4 0)
    (addRegion.plan.cost (encode 4 15,encode 4 1)) := checked addRegion _ _ (by decide)

-- Borrow crosses the three low zero places.
example : subRegion.plan.kernel.Meets (encode 4 8,encode 4 1) (fun z=>z=[1,1,1,0])
    (subRegion.plan.cost (encode 4 8,encode 4 1)) := checked subRegion _ _ (by decide)

-- The same ripple used by division exposes the wrapped low column.
example : subCarryRegion.plan.kernel.Meets (encode 4 0,encode 4 1)
    (fun z=>z=([1,1,1,1],0)) (subCarryRegion.plan.cost (encode 4 0,encode 4 1)) :=
  (subCarryRegion.plan.correct _).weaken (fun _ hz=>hz.trans (by decide)) le_rfl

example : lessRegion.plan.kernel.Meets (encode 4 7,encode 4 8) (fun z=>z=[1,0,0,0])
    (lessRegion.plan.cost (encode 4 7,encode 4 8)) := checked lessRegion _ _ (by decide)

example : lessRegion.plan.kernel.Meets (encode 4 8,encode 4 8) (fun z=>z=[0,0,0,0])
    (lessRegion.plan.cost (encode 4 8,encode 4 8)) := checked lessRegion _ _ (by decide)

example : lessRegion.plan.kernel.Meets (encode 4 8,encode 4 7) (fun z=>z=[0,0,0,0])
    (lessRegion.plan.cost (encode 4 8,encode 4 7)) := checked lessRegion _ _ (by decide)

-- The product reaches the top place exactly.
example : mulRegion.plan.kernel.Meets (encode 4 3,encode 4 5) (fun z=>z=[1,1,1,1])
    (mulRegion.plan.cost (encode 4 3,encode 4 5)) := checked mulRegion _ _ (by decide)

example : mulRegion.plan.kernel.Meets (encode 4 9,encode 4 9) (fun z=>z=[1,0,0,0])
    (mulRegion.plan.cost (encode 4 9,encode 4 9)) := checked mulRegion _ _ (by decide)

example : mulRegion.plan.kernel.Meets (encode 4 0,encode 4 15) (fun z=>z=[0,0,0,0])
    (mulRegion.plan.cost (encode 4 0,encode 4 15)) := checked mulRegion _ _ (by decide)

-- Quotient with nonzero remainder, exact division, and high divisor.
example : divRegion.plan.kernel.Meets (encode 4 14,encode 4 3) (fun z=>z=[0,0,1,0])
    (divRegion.plan.cost (encode 4 14,encode 4 3)) := checked divRegion _ _ (by decide)

example : divRegion.plan.kernel.Meets (encode 4 12,encode 4 3) (fun z=>z=[0,0,1,0])
    (divRegion.plan.cost (encode 4 12,encode 4 3)) := checked divRegion _ _ (by decide)

example : divRegion.plan.kernel.Meets (encode 4 15,encode 4 8) (fun z=>z=[1,0,0,0])
    (divRegion.plan.cost (encode 4 15,encode 4 8)) := checked divRegion _ _ (by decide)

example : divRegion.plan.kernel.Meets (encode 4 3,encode 4 15) (fun z=>z=[0,0,0,0])
    (divRegion.plan.cost (encode 4 3,encode 4 15)) := checked divRegion _ _ (by decide)

example : divRegion.plan.kernel.Meets (encode 4 15,encode 4 0) (fun z=>z=[0,0,0,0])
    (divRegion.plan.cost (encode 4 15,encode 4 0)) := checked divRegion _ _ (by decide)

example : divRegion.plan.kernel.Meets (encode 1 1,encode 1 1) (fun z=>z=[1])
    (divRegion.plan.cost (encode 1 1,encode 1 1)) := checked divRegion _ _ (by decide)

-- The empty representation has no digit writes.
example : add ([],[])=[] ∧ sub ([],[])=[] ∧ less ([],[])=[] ∧ mul ([],[])=[] ∧ div ([],[])=[] := by decide

end Engine.Wide.Bits
