import BlockFlow.Ipm.GridTrim.FinerWord
import Engine.Library.ArrayPlan
import BlockFlow.Impl.Finite.OuterArithmetic

/-!
# Represented outer IPM point

The persistent primal and dual fields are six physical vectors
on a single public grid. Primal numerators are natural; prices
are signed numerator parts. Stage coefficients and accuracy
targets remain exact rational control data. Trim reads the actual
three primal vectors.
-/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.GridBracket Engine.Library
open BlockFlow.Impl BlockFlow.Ipm.Loop BlockFlow.Ipm.GridTrim

/-- Indexed fixed-grid point and prices. -/
structure PointData (n m J : ℕ) where
  flow : Vector ℕ m
  slack : Vector ℕ m
  load : Vector ℕ J
  yBal : Vector Parts n
  yCap : Vector Parts m
  yLoad : Vector Parts J

namespace PointData

variable {n m J K L : ℕ}

/-- Read a primal numerator from its represented array. -/
def primalNum (p : PointData n m J) : (Fin m ⊕ Fin m ⊕ Fin J) → ℕ
  | .inl e => p.flow[e.val]
  | .inr (.inl e) => p.slack[e.val]
  | .inr (.inr j) => p.load[j.val]

/-- Read a signed price numerator from its represented array. -/
def priceNum (p : PointData n m J) : (Fin n ⊕ Fin m ⊕ Fin J) → Parts
  | .inl v => p.yBal[v.val]
  | .inr (.inl e) => p.yCap[e.val]
  | .inr (.inr j) => p.yLoad[j.val]

/-- Exact mathematical point decoded on the given scale. -/
noncomputable def primal (p : PointData n m J) (S : ℕ) :
    (Fin m ⊕ Fin m ⊕ Fin J) → ℝ :=
  fun i => point S (p.primalNum i)

/-- Exact mathematical prices decoded on the given scale. -/
noncomputable def prices (p : PointData n m J) (S : ℕ) :
    (Fin n ⊕ Fin m ⊕ Fin J) → ℝ :=
  fun i => value S (p.priceNum i)

variable {I : BlockInstance}

/-- Interpret the persistent point at the exact stage and accuracy
target supplied by the public driver controller. -/
noncomputable def model (p : PointData I.n I.m I.J) (S : ℕ) (st : I.Stage) (Γ : ℝ) :
    IpmState I :=
  ⟨p.primal S,p.prices S,st,Γ⟩

/-- The static integer trim input supplies graph, coefficient and
member lists. Read the actual stored primal arrays into the
trim callback; its unused scalar fields are immaterial. -/
def trimInput (p : PointData n m J) (base : IpmIn ℕ n m J L K) :
    IpmIn ℕ n m J L K :=
  { base with
    flow := fun e => p.flow[e.val]
    slack := fun e => p.slack[e.val]
    load := fun j => p.load[j.val] }

/-- A decoded stored point satisfies the exact-coordinate part of
the trim rounding contract. Static coefficient/member accuracy is
the premise inherited from the layout. -/
-- Sketch: Every supplied coordinate numerator is exactly the
-- mathematical decoded coordinate.
theorem trimInput_rounded (p : PointData I.n I.m I.J) (S : ℕ)
    (base : IpmIn ℕ I.n I.m I.J L I.K)
    (hm : Members I base.members)
    (hc : ∀ e, |point S (base.coeff e)-I.coeff e| ≤ 1/(S:ℝ)) :
    Rounded I (p.primal S) (p.trimInput base) S := by
  refine ⟨hm,hc,?_,?_,?_⟩
  · intro e
    change |point S p.flow[e.val]-point S p.flow[e.val]| ≤ _
    simp
  · intro j
    exact le_rfl
  · intro j
    change point S p.load[j.val] ≤ point S p.load[j.val]+1/(S:ℝ)
    exact le_add_of_nonneg_right (by positivity)

/-- Slack readout is exactly the stored grid value. -/
-- Sketch: Both projections read the same physical vector slot.
theorem trimInput_slack (p : PointData I.n I.m I.J) (S : ℕ)
    (base : IpmIn ℕ I.n I.m I.J L I.K) (e : Fin I.m) :
    point S ((p.trimInput base).slack e) = I.slackOf (p.primal S) e := rfl

/-- Rebuild only the primal fields from a trim result. Retain the
price vectors, freeze each returned list, and check its length. -/
def loadTrimPlan (p : PointData n m J) (out : FixedGridTrim.LowerComplete.Output) :
    Charged (Option (PointData n m J)) :=
  (freezeListPlan out.2.1).thenDo fun f =>
  (freezeListPlan out.2.2.1).thenDo fun s =>
  (freezeListPlan out.2.2.2).thenDo fun z =>
    Charged.pay 4 (if hf : f.size=m then
      if hs : s.size=m then
        if hz : z.size=J then
          some {p with flow := ⟨f,hf⟩,slack := ⟨s,hs⟩,load := ⟨z,hz⟩}
        else none
      else none
    else none)

/-- If the three returned lists have the prescribed lengths, the
charged freeze produces exactly the corresponding physical vectors. -/
-- Sketch: Erase all three array freezes and discharge the length guards.
theorem loadTrimPlan_value (p : PointData n m J) (out : FixedGridTrim.LowerComplete.Output)
    (hf : out.2.1.length=m) (hs : out.2.2.1.length=m) (hz : out.2.2.2.length=J) :
    (p.loadTrimPlan out).value =
      some { p with
        flow := ⟨out.2.1.toArray,by simpa using hf⟩
        slack := ⟨out.2.2.1.toArray,by simpa using hs⟩
        load := ⟨out.2.2.2.toArray,by simpa using hz⟩ } := by
  simp [loadTrimPlan,freezeListPlan_value,hf,hs,hz]

/-- Freezing the actual three returned lists has linear work
in their lengths, even before the length guard succeeds. -/
-- Sketch: Sum the three actual list-length and array-fill passes.
theorem loadTrimPlan_cost (p : PointData n m J) (out : FixedGridTrim.LowerComplete.Output) :
    (p.loadTrimPlan out).cost =
      5*(out.2.1.length+out.2.2.1.length+out.2.2.2.length)+10 := by
  simp only [loadTrimPlan,Charged.thenDo_cost,freezeListPlan_cost,Charged.pay_cost]
  omega

/-- Exactly double all three signed price vectors on the same
grid, with charged finite-index tabulation. -/
def doublePricesPlan (p : PointData n m J) : Charged (PointData n m J) :=
  (tabulatePlan (fun i : Fin n => Charged.pay 2 (scale 2 p.yBal[i.val]))).thenDo fun b =>
  (tabulatePlan (fun i : Fin m => Charged.pay 2 (scale 2 p.yCap[i.val]))).thenDo fun c =>
  (tabulatePlan (fun i : Fin J => Charged.pay 2 (scale 2 p.yLoad[i.val]))).thenDo fun j =>
    Charged.pay 1 {p with yBal := b,yCap := c,yLoad := j}

/-- Boundary transition retains every primal numerator. -/
-- Sketch: Only the three represented price vectors are replaced.
theorem doublePricesPlan_primal (p : PointData n m J) (i : Fin m ⊕ Fin m ⊕ Fin J) :
    (p.doublePricesPlan).value.primalNum i = p.primalNum i := by
  rcases i with e | (e | j) <;> rfl

/-- Boundary price doubling is exactly the real doubling. -/
-- Sketch: Finite vector reads recover the doubled signed numerator.
theorem doublePricesPlan_prices (p : PointData n m J) (S : ℕ) (i : Fin n ⊕ Fin m ⊕ Fin J) :
    (p.doublePricesPlan).value.prices S i = 2*p.prices S i := by
  have hd (a : Parts) : value S (scale 2 a) = 2*value S a := by
    unfold value
    rw [raw_scale]
    push_cast
    ring
  rcases i with v | (e | j) <;>
    simp only [doublePricesPlan,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,
      prices,priceNum,Vector.getElem_ofFn,hd]

/-- Price doubling visits each represented row coordinate once. -/
-- Sketch: Sum the fixed callback fees and actual finite tabulations.
theorem doublePricesPlan_cost (p : PointData n m J) :
    (p.doublePricesPlan).cost = 6*(n+m+J)+7 := by
  simp only [doublePricesPlan,Charged.thenDo_cost,tabulatePlan_cost,Charged.pay_cost,
    Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_id]
  omega

end PointData
end BlockFlow.Impl.Finite.Outer
