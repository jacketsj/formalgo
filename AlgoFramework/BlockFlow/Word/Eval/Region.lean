import BlockFlow.Applications.Circuit.Precision.Ratio.Region
import Engine.Library.PublicPowerRegion

/-! # The compiled gather and evaluation of one circuit block

The call computes `2 ^ clog Q` for the magnitude cap, reads the block's
directory entry, copies its rows one index at a time, forms the packet of the
rational circuit evaluator and returns the store around its answer. -/

namespace BlockFlow.Word.Eval.Gather

open Engine Engine.Library MachineKit.Control MachineKit.Control.Layout
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.Physical
open Formalgo Formalgo.Lib.IR

set_option maxRecDepth 8192
set_option synthInstance.maxSize 65536

abbrev Store := Nat × List (Nat × Nat × Nat) × List Rational.RatRow
/-- Block, precision, scale, width, point. -/
abbrev Call := Nat × Nat × Nat × Nat × List SignedRatio.Ratio
/-- Row count, first row and the flat row table. -/
abbrev Job := Nat × Nat × List Rational.RatRow
/-- Packet header, point, and the store fields outside the row table. -/
abbrev Rest := Header × List SignedRatio.Ratio × Nat × List (Nat × Nat × Nat)

/-! ## Copying the rows -/

def entry (j : Job) (i : Nat) : Rational.RatRow := j.2.2.getD (j.2.1 + i) default

def rows (j : Job) : List Rational.RatRow := (List.range j.1).map (entry j)

def keepFn (z : Job × Nat) : (Job × Nat) × Rational.RatRow := (z, entry z.1 z.2)

noncomputable def keepRegion : VerifiedRegion (fun z : Job × Nat => (z, entry z.1 z.2)) :=
  (verified_action(keepFn)).congr (fun _ => rfl)

noncomputable def keepTree : InvariantProgram keepRegion.plan.kernel := .infer _

noncomputable def keepBound : OutputBound (fun z : Job × Nat => (z, entry z.1 z.2)) :=
  Classical.choice (keepRegion.code.outputBound (ht := keepRegion.growth) keepRegion.plan.correct)

noncomputable def copyPlan : Algorithm (fun j : Job => (j, rows j)) :=
  OwnedTabulate.plan entry keepRegion.plan Prod.fst

instance : Growth copyPlan.cost := by
  letI := keepRegion.growth
  change Growth
    (fun j : Job => j.1 + 1 + OwnedTabulate.traverseWork entry keepRegion.plan Prod.fst j)
  unfold OwnedTabulate.traverseWork
  infer_instance

noncomputable def copyTree : InvariantProgram copyPlan.kernel :=
  OwnedTabulate.tree entry keepRegion.plan Prod.fst keepRegion.code keepTree keepBound

noncomputable def copyCode := compile_invariant_region(copyTree)

noncomputable def copyRegion : VerifiedRegion (fun j : Job => (j, rows j)) :=
  VerifiedRegion.ofPlan copyPlan copyCode

theorem copy_cost (j : Job) : copyRegion.plan.cost j = 6 * j.1 + 4 := by
  change (OwnedTabulate.plan entry keepRegion.plan Prod.fst).cost j = _
  rw [OwnedTabulate.plan_cost]
  unfold OwnedTabulate.traverseWork
  have h (i : Nat) : keepRegion.plan.cost (j, i) = 1 := rfl
  simp only [h, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

/-! ## The call -/

def entryOf (x : Store × Call) : Nat × Nat × Nat := x.1.2.1.getD x.2.1 default

def count (x : Store × Call) : Nat := min (entryOf x).2.1 (x.1.2.2.length - (entryOf x).1)

/-- The magnitude cap computed from the supplied scale, with `P = 2 ^ clog Q`
and `l = clog Q`. -/
def capOf (P l : Nat) (x : Store × Call) : Nat :=
  3 * (8 * x.2.2.2.1 * P * P) + 2 * x.2.2.2.1 +
    (2 * x.2.2.2.2.1 + 1 + (entryOf x).2.1) * x.1.1 + x.2.2.1 +
    (x.2.2.1 + 2 * l + 3) + (2 * x.2.2.2.2.1 + 1) + 2

def packetOf (x : Store × Call) : Rational.Packet :=
  ((x.2.2.1, x.2.2.2.1, capOf (2 ^ Nat.clog 2 x.1.1) (Nat.clog 2 x.1.1) x, (entryOf x).2.2),
    x.2.2.2.2.2, rows (count x, (entryOf x).1, x.1.2.2))

def run (x : Store × Call) : Store × Answer := (x.1, Rational.answer (packetOf x))

def askLog (x : Store × Call) : Nat × (Store × Call) := (x.1.1, x)

def askPower (z : Nat × (Store × Call)) : (Nat × Nat) × (Nat × (Store × Call)) :=
  ((z.1, 2 * z.2.1.1 + 1), z)

def openCall (z : Nat × Nat × (Store × Call)) : Job × Rest :=
  let x := z.2.2
  let d := entryOf x
  let m := x.1.2.2.length - d.1
  ((d.2.1 - (d.2.1 - m), d.1, x.1.2.2),
    (x.2.2.1, x.2.2.2.1, capOf z.1 z.2.1 x, d.2.2), x.2.2.2.2.2, x.1.1, x.1.2.1)

def closeRows (z : (Job × List Rational.RatRow) × Rest) : Rational.Packet × Store :=
  ((z.2.1, z.2.2.1, z.1.2), (z.2.2.2.1, z.2.2.2.2, z.1.1.2.2))

def publish (z : Answer × Store) : Store × Answer := (z.2, z.1)

private theorem pow_clog_le (Q : Nat) : 2 ^ Nat.clog 2 Q ≤ 2 * Q + 1 :=
  treeDimensions_capacity Q

noncomputable def logStage :=
  (verified_action(askLog)).thenDo (ceilLogRegion.first (Store × Call))

noncomputable def powerStage :=
  (logStage.thenDo (verified_action(askPower))).thenDo
    (cappedDyadicRegion.first (Nat × (Store × Call)))

noncomputable def copyStage :=
  (powerStage.thenDo (verified_action(openCall))).thenDo (copyRegion.first Rest)

noncomputable def evalStage :=
  (copyStage.thenDo (verified_action(closeRows))).thenDo (Rational.answerRegion.first Store)

noncomputable def stages := evalStage.thenDo (verified_action(publish))

/-- What the stages compute, before the arithmetic is simplified. -/
def raw (x : Store × Call) : Store × Answer :=
  let l := Nat.clog 2 x.1.1
  let o := openCall (cappedPower l (2 * x.1.1 + 1), l, x)
  let c := closeRows ((o.1, rows o.1), o.2)
  publish (Rational.answer c.1, c.2)

theorem raw_eq (x : Store × Call) : raw x = run x := by
  have hp : cappedPower (Nat.clog 2 x.1.1) (2 * x.1.1 + 1) = 2 ^ Nat.clog 2 x.1.1 :=
    cappedPower_of_le (pow_clog_le _)
  have hm (a b : Nat) : a - (a - b) = min a b := by omega
  unfold raw run packetOf count openCall closeRows publish
  simp only [hp, hm]

noncomputable def region : VerifiedRegion run :=
  stages.congr (fun x => (show _ = raw x from rfl).trans (raw_eq x))

/-- The source work outside the evaluator is linear in `Q`. -/
theorem region_cost (x : Store × Call) (h : (entryOf x).2.1 ≤ x.1.1) :
    region.plan.cost x ≤ Rational.answerRegion.plan.cost (packetOf x) + 30 * (x.1.1 + 1) := by
  have split : region.plan.cost x =
      1 + ceilLogRegion.plan.cost x.1.1 + 1 +
        cappedDyadicRegion.plan.cost (Nat.clog 2 x.1.1, 2 * x.1.1 + 1) + 1 +
        copyRegion.plan.cost (openCall (2 ^ Nat.clog 2 x.1.1, Nat.clog 2 x.1.1, x)).1 + 1 +
        Rational.answerRegion.plan.cost (packetOf x) + 1 := by
    have hp : cappedPower (Nat.clog 2 x.1.1) (2 * x.1.1 + 1) = 2 ^ Nat.clog 2 x.1.1 :=
      cappedPower_of_le (pow_clog_le _)
    have hm (a b : Nat) : a - (a - b) = min a b := by omega
    have hk : (closeRows (((openCall (2 ^ Nat.clog 2 x.1.1, Nat.clog 2 x.1.1, x)).1,
        rows (openCall (2 ^ Nat.clog 2 x.1.1, Nat.clog 2 x.1.1, x)).1),
        (openCall (2 ^ Nat.clog 2 x.1.1, Nat.clog 2 x.1.1, x)).2)).1 = packetOf x := by
      unfold packetOf count openCall closeRows
      simp only [hm]
    rw [← hk, ← hp]
    rfl
  have hm (a b : Nat) : a - (a - b) = min a b := by omega
  have copy : copyRegion.plan.cost
      (openCall (2 ^ Nat.clog 2 x.1.1, Nat.clog 2 x.1.1, x)).1 = 6 * count x + 4 := by
    rw [copy_cost]
    unfold openCall count
    simp only [hm]
  have h1 : ceilLogRegion.plan.cost x.1.1 = 2 * x.1.1.log2 + 6 := rfl
  have h2 : cappedDyadicRegion.plan.cost (Nat.clog 2 x.1.1, 2 * x.1.1 + 1) =
      2 * ((2 * x.1.1 + 1).log2 + 1) + 3 := rfl
  have l1 : x.1.1.log2 ≤ x.1.1 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_le_self _ _
  have l2 : (2 * x.1.1 + 1).log2 ≤ 2 * x.1.1 + 1 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_le_self _ _
  have hc : count x ≤ x.1.1 := (min_le_left _ _).trans h
  omega

end BlockFlow.Word.Eval.Gather
