import Engine.FixedGridLeaves
import Engine.FixedGridBlockData
import Engine.MapCalls

/-! Sparse finite state updates after selecting a local response. The
column cache replacement is exact and the two stored sampler leaves
are recomputed from the new price and the new cache. The index is
retained for a subsequent sparse scatter operation. -/

namespace Engine.FixedGrid.Updates
open Price

/-- Column id, matrix coefficient, current price, offset, fixed summed
coefficient magnitude, and cached column totals. -/
abbrev Row := Nat × Parts × Parts × Parts × Nat × Dot.Totals
/-- Scale, inverse cap, price numerator cap, old/new primal,
represented rate, F(0). -/
abbrev Common := Nat × Nat × Nat × Parts × Parts × Parts × Parts
/-- Column id, new price, new cache, new price/column leaf numerators. -/
abbrev ColumnUpdate := Nat × Parts × Dot.Totals × Nat × Nat
abbrev BlockInput := List Row × Common
abbrev BlockOutput := List ColumnUpdate × Nat

/-- Both stored column leaves use the new state. -/
def columnUpdate (j S : Nat) (v g : Parts) (col : Nat) (z : Dot.Totals) : ColumnUpdate :=
  (j,v,z,rateRaw (S,v,g,(0,0)) z,columnLeaf S v col)

def correctionInput (h : Common) (r : Row) : CorrectionInput :=
  (h.1,h.2.1,BlockData.clip h.2.2.1 r.2.2.1,r.2.1,h.2.2.2.1,
    h.2.2.2.2.1,h.2.2.2.2.2.1)

def newCache (h : Common) (r : Row) : Dot.Totals :=
  Dot.replaceTotals h.1 r.2.2.2.2.2 (r.2.1,h.2.2.2.1,h.2.2.2.1)
    (r.2.1,h.2.2.2.2.1,h.2.2.2.2.1)

def finishRow (h : Common) (r : Row) (v : Parts) : ColumnUpdate :=
  columnUpdate r.1 h.1 v r.2.2.2.1 r.2.2.2.2.1 (newCache h r)

def blockRow (h : Common) (r : Row) : ColumnUpdate :=
  finishRow h r (correctPrice (correctionInput h r))

def blockUpdate (x : BlockInput) : BlockOutput :=
  (x.1.map (blockRow x.2),blockLeaf x.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.2)

/-- Preserve only the row and constant scalar header while evaluating
its finite correction. The cache and leaf arithmetic is one final
local action. -/
def rowPlan : Algorithm (fun z : Common × Row => blockRow z.1 z.2) :=
  let start := (correctionPlan.first (Common × Row)).prepare (fun z : Common × Row =>
    (correctionInput z.1 z.2,z))
  start.map (fun z => finishRow z.2.1 z.2.2 z.1)

def rowWork (h : Common) : Nat :=
  4 * (2 * h.2.2.1 + h.1).log2 + 2 * (h.2.1.log2 + 1) + 19

theorem rowPlan_cost_le (z : Common × Row) : rowPlan.cost z ≤ rowWork z.1 := by
  let x := correctionInput z.1 z.2
  have h := correctionPlan_cost_le x
  have hcap : x.2.2.1.1 + x.2.2.1.2 ≤ 2 * z.1.2.2.1 := by
    change min z.2.2.2.1.1 z.1.2.2.1 + min z.2.2.2.1.2 z.1.2.2.1 ≤ 2 * z.1.2.2.1
    have h₁ := Nat.min_le_right z.2.2.2.1.1 z.1.2.2.1
    have h₂ := Nat.min_le_right z.2.2.2.1.2 z.1.2.2.1
    omega
  have hlog : (x.2.2.1.1 + x.2.2.1.2 + z.1.1).log2 ≤ (2 * z.1.2.2.1 + z.1.1).log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.add_le_add_right hcap _)
  change 1 + correctionPlan.cost x + 1 ≤ _
  change correctionPlan.cost x ≤ 4 * (x.2.2.1.1 + x.2.2.1.2 + z.1.1).log2 + 9 +
    2 * (z.1.2.1.log2 + 1) + 8 at h
  unfold rowWork
  omega

private theorem sum_rowCost (h : Common) (rs : List Row) :
    (rs.map fun r => rowPlan.cost (h,r) + 3).sum ≤ rs.length * (rowWork h + 3) := by
  induction rs with
  | nil => simp
  | cons r rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have hh := rowPlan_cost_le (h,r)
    change rowPlan.cost (h,r) ≤ rowWork h at hh
    omega

def blockPlan : Algorithm blockUpdate :=
  let traversal := (Algorithm.mapCaptured blockRow rowPlan).first Common
  let init := traversal.prepare (fun x : BlockInput => (x,x.2))
  init.map (fun z => (z.1,blockLeaf z.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2.2))

def blockWork (x : BlockInput) : Nat := x.1.length * (rowWork x.2 + 3) + 4

theorem blockPlan_cost_le (x : BlockInput) : blockPlan.cost x ≤ blockWork x := by
  change 1 + ((x.1.map fun r => rowPlan.cost (x.2,r)+3).sum + 2) + 1 ≤ _
  unfold blockWork
  have h := sum_rowCost x.2 x.1
  omega

theorem blockSolves : blockPlan.kernel.Solves (fun x y => y = blockUpdate x) blockWork :=
  blockPlan.correct.bound blockPlan_cost_le

/-- Column id, cached predictor input, fixed coefficient sum. A price
step changes no primal data and therefore retains the exact cache. -/
abbrev PriceInput := Nat × CachedInput × Nat

def priceUpdate (x : PriceInput) : ColumnUpdate :=
  columnUpdate x.1 x.2.1.2.1.1 (cachedPredict x.2.1) x.2.1.2.1.2.2.1 x.2.2 x.2.1.2.2

def pricePlan : Algorithm priceUpdate :=
  (((cachedPlan.first PriceInput).prepare (fun x : PriceInput => (x.2.1,x))).map
    (fun z => columnUpdate z.2.1 z.2.2.1.2.1.1 z.1 z.2.2.1.2.1.2.2.1 z.2.2.2 z.2.2.1.2.2))

def priceWork (x : PriceInput) : Nat := cachedWork x.2.1 + 2

theorem pricePlan_cost_le (x : PriceInput) : pricePlan.cost x ≤ priceWork x := by
  change 1 + cachedPlan.cost x.2.1 + 1 ≤ _
  unfold priceWork
  have h := cachedPlan_cost_le x.2.1
  omega

theorem priceSolves : pricePlan.kernel.Solves (fun x y => y = priceUpdate x) priceWork :=
  pricePlan.correct.bound pricePlan_cost_le

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 1000000 in
-- Elaborate the nested dyadic correction for each list item.
build_word blockCompiled from blockSolves
set_option maxHeartbeats 3000000 in
-- Elaborate the cached predictor and exact stored leaf formulas.
build_word priceCompiled from priceSolves

end Engine.FixedGrid.Updates
