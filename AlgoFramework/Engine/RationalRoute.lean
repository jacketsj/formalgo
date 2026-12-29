import Engine.RationalBalanceWord
import Engine.RationalOrientedBoxWord
import Engine.RationalSweepWord
import Engine.RationalScatterFoldBounds
import Engine.DuplicateRows

/-!
# Directed box choice, residual demand and grouped sweep

The two explicitly copied columns have two readers each. One copy of
the potential array goes to the optimizer, the other to the sort.
The error copy funds the sweep while preserving the exact column
needed by a subsequent weight update.
-/

namespace Engine.RationalWords.Route

abbrev Column := List Words
abbrev Static := Nat × Nat × Nat × List (Nat × Nat) × Column × List Nat
abbrev Input := OrientedBox.Input × Static
abbrev Selected := Column × Column × Static
abbrev Keys := Rank.Sort.Input × Nat
abbrev Residual := Balance.Output × Keys
abbrev Action := Column × Column
abbrev Output := PrefixScan.State × Action

def select (x : Input) : Selected := (OrientedBox.output x.1, x.1.2, x.2)

def selectPlan : Algorithm select :=
  let dup := ((Algorithm.duplicateRows Words).second (List OrientedBox.Edge)).first Static
  dup.thenDo ((OrientedBox.plan.first (Column × Static)).prepare
    (fun z : (List OrientedBox.Edge × Column × Column) × Static =>
      ((z.1.1,z.1.2.1),z.1.2.2,z.2)))

def arrange (z : Selected) : Balance.Saved × Keys :=
  let s := z.2.2
  let p := z.2.1
  (((s.2.1,p.length,z.1.length,1,s.2.2.2.1,z.1,s.2.2.2.2.2),s.1,s.2.2.2.2.1),
    (p,s.1),s.2.2.1)

def residual (z : Selected) : Residual :=
  (Balance.output (arrange z).1,(arrange z).2)

def residualPlan : Algorithm residual := (Balance.plan.first Keys).prepare arrange

def action (z : Residual) : Action := (EndpointPack.values z.1.1,z.1.2.2)

def sweepInput (z : Residual) : Sweep.Input := (z.2.1,z.1.2.2,z.2.2)

def finish (z : Residual) : Output := (Sweep.output (sweepInput z),action z)

def finishPlan : Algorithm finish :=
  let dup := ((Algorithm.duplicateRows Words).first (Column × Keys)).prepare
    (fun z : Residual => (z.1.2.2,EndpointPack.values z.1.1,z.2))
  dup.thenDo ((Sweep.plan.first Action).prepare
    (fun z : (Column × Column) × Column × Keys =>
      ((z.2.2.1,z.1.1,z.2.2.2),z.2.1,z.1.2)))

def output (x : Input) := finish (residual (select x))

def plan : Algorithm output := (selectPlan.thenDo residualPlan).thenDo finishPlan

end Engine.RationalWords.Route
