import Engine.FixedGridPriceCached
import Engine.IterationPlan

/-! Sparse block coefficient generation. Each supported matrix row
retains the current price, its offset and the exactly maintained
column totals. The machine evaluates the cached predictor per row and
immediately accumulates the predicted-price dot product and the
current-price rate. The public price numerator cap bounds the
per-call price on every finite input. -/

namespace Engine.FixedGrid.BlockData
open Price

/-- Matrix entry, current price, offset, cached column totals. -/
abbrev Row := Parts × Parts × Parts × Dot.Totals
/-- Scalar header and public inverse-power / price-numerator caps. -/
abbrev Input := List Row × Header × Nat × Nat

def priceCap (x : Input) : Nat := x.2.2.1

def numeratorCap (x : Input) : Nat := x.2.2.2

def baseHeader (x : Input) : Header := x.2.1

def clip (cap : Nat) (p : Parts) : Parts := (min p.1 cap,min p.2 cap)

def predictorInput (x : Input) (r : Row) : CachedInput :=
  (priceCap x,(x.2.1.1,clip (numeratorCap x) r.2.1,r.2.2.1,x.2.1.2.2.2),r.2.2.2)

def observed (x : Input) (r : Row) : Dot.Row :=
  (r.1,r.2.1,cachedPredict (predictorInput x r))

def rowAt (x : Input) (i : Nat) : Row := x.1.getD i default

def update (x : Input) (acc : Dot.Totals) (i : Nat) : Dot.Totals :=
  Dot.step (baseHeader x).1 acc (observed x (rowAt x i))

def totals (x : Input) : Dot.Totals :=
  Dot.totals (baseHeader x).1 (x.1.map (observed x))

/-- Price one cached prediction and the accumulator update. -/
def fee (x : Input) : Nat :=
  4 * (2 * numeratorCap x + (baseHeader x).1).log2 + 2 * ((priceCap x).log2 + 1) + 19

def innerPlan : Algorithm (fun z : Input × Dot.Totals × Nat => update z.1 z.2.1 z.2.2) :=
  let plan := (cachedPlan.first (Nat × Dot.Totals × Parts × Parts)).prepare
    (fun z : Input × Dot.Totals × Nat =>
      let r := rowAt z.1 z.2.2
      (predictorInput z.1 r,(baseHeader z.1).1,z.2.1,r.1,r.2.1))
  plan.map (fun z => Dot.step z.2.1 z.2.2.1 (z.2.2.2.1,z.2.2.2.2,z.1))

theorem inner_cost_le (z : Input × Dot.Totals × Nat) : innerPlan.cost z ≤ fee z.1 := by
  let x := predictorInput z.1 (rowAt z.1 z.2.2)
  have h := cachedPlan_cost_le x
  have hcap : (clip (numeratorCap z.1) (rowAt z.1 z.2.2).2.1).1 +
      (clip (numeratorCap z.1) (rowAt z.1 z.2.2).2.1).2 ≤ 2 * numeratorCap z.1 := by
    unfold clip
    omega
  have hlog : ((clip (numeratorCap z.1) (rowAt z.1 z.2.2).2.1).1 +
      (clip (numeratorCap z.1) (rowAt z.1 z.2.2).2.1).2 + (baseHeader z.1).1).log2 ≤
      (2 * numeratorCap z.1 + (baseHeader z.1).1).log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.add_le_add_right hcap _)
  change 1 + cachedPlan.cost x + 1 ≤ _
  change cachedPlan.cost x ≤ 4 * ((clip (numeratorCap z.1) (rowAt z.1 z.2.2).2.1).1 +
    (clip (numeratorCap z.1) (rowAt z.1 z.2.2).2.1).2 + (baseHeader z.1).1).log2 +
    9 + 2 * ((priceCap z.1).log2 + 1) + 8 at h
  unfold fee
  omega

private theorem fold_rows (x : Input) :
    (List.range x.1.length).foldl (update x) ((0,0),0) = Dot.rawTotals (baseHeader x).1 (x.1.map (observed x)) := by
  have h : (List.range x.1.length).map (rowAt x) = x.1 := IndexView.items_ofList x.1
  unfold Dot.rawTotals
  rw [← h, List.map_map, List.foldl_map]
  simp only [List.length_map,List.length_range]
  rfl

/-- Evaluate each cached predictor and fold its contribution in one
pass through the supported row. The accumulated price includes all
nested predictor work. -/
def totalsPlan : Algorithm totals :=
  let loop := Algorithm.rangeCallsBounded (fun x : Input => x.1.length) update innerPlan
    (fun x _ => fee x) inner_cost_le
  (((loop.prepare (fun x => (x,((0,0),0)))).map
    (fun y => (normalize y.2.1,y.2.2))).congr (by
      intro x
      change (normalize ((List.range x.1.length).foldl (update x) ((0,0),0)).1,
        ((List.range x.1.length).foldl (update x) ((0,0),0)).2) = _
      rw [fold_rows]
      rfl)).bound (fun x => x.1.length * (fee x + 3) + 5) (by
      intro x
      change 1 + (((List.range x.1.length).map (fun _ => fee x + 3)).sum + 3) + 1 ≤ _
      rw [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id]
      omega)

@[simp] theorem totalsPlan_cost (x : Input) :
    totalsPlan.cost x = x.1.length * (fee x + 3) + 5 := rfl

def prepared (x : Input) : Prepared :=
  (baseHeader x,totals x,Dyadic.forward (baseHeader x).1 (baseHeader x).2.1)

def responseData (x : Input) : Parts × Parts :=
  let p := prepared x
  (Price.rate p,Price.rhsExponent p)

def preparedPlan : Algorithm prepared :=
  let first := (totalsPlan.first Header).prepare (fun x => (x,baseHeader x))
  let second := (Dyadic.forwardPlan.first (Dot.Totals × Header)).prepare
    (fun z : Dot.Totals × Header => ((z.2.1,z.2.2.1),z))
  let plan : Algorithm prepared := (first.thenDo second).map (fun z => (z.2.2,z.2.1,z.1))
  plan.bound (fun x => x.1.length * (fee x + 3) + hWork (baseHeader x).1 (baseHeader x).2.1 + 8) (by
    intro x
    change 1 + totalsPlan.cost x + (1 + Dyadic.forwardPlan.cost ((baseHeader x).1,(baseHeader x).2.1)) + 1 ≤ _
    rw [totalsPlan_cost]
    have h := hWork_bound (baseHeader x).1 (baseHeader x).2.1
    omega)

def responsePlan : Algorithm responseData := preparedPlan.map (fun p => (Price.rate p,Price.rhsExponent p))

def responseWork (x : Input) : Nat :=
  x.1.length * (fee x + 3) + hWork (baseHeader x).1 (baseHeader x).2.1 + 9

theorem responsePlan_cost (x : Input) : responsePlan.cost x = responseWork x := by
  change (x.1.length * (fee x + 3) + hWork (baseHeader x).1 (baseHeader x).2.1 + 8) + 1 = _
  unfold responseWork
  omega

theorem responseSolves : responsePlan.kernel.Solves (fun x y => y = responseData x) responseWork :=
  responsePlan.correct.bound (fun x => (responsePlan_cost x).le)

set_option maxHeartbeats 5000000 in
-- The sparse loop contains a cached price predictor with two bounded dyadic calls.
build_word responseCompiled from responseSolves

end Engine.FixedGrid.BlockData
