import BlockFlow.Impl.Finite.OuterProvider
import BlockFlow.Impl.Runtime.LayoutVolume

/-! All-path sparse-volume bounds for finite numerical inputs.
Only actual static incidence/group indices and the weighted family
volume enter the bound. No scalar reply or cut-quality guarantee
is needed to bound the number of builder records. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Sampling BlockFlow.Approx.Level BlockFlow.Impl.Runtime

variable (P : Input)

/-- Interpret the actual static rational base/index as a context
for the existing sparse-volume accounting theorem. -/
def rationalContext (b : P.Setup) : Context ℚ P.n P.redEdges P.redEdges P.redEdges :=
  ⟨P.rationalBase b,(P.rationalIndexPlan b).value⟩

/-- The cost weight of a listed split vertex is its actual
incidence-list length plus two. -/
def familyWeightAt (b : P.Setup) : Fin (P.n+P.redEdges) → ℕ :=
  (P.rationalContext b).cutWeight

/-- For every static setup the constructed layout has the sparse
incidence and member length bounds. -/
-- Sketch: Use the actual index-plan equality with the canonical
-- transpose and group-fiber layout on the retained endpoints.
theorem rationalContext_sparse (b : P.Setup) : (P.rationalContext b).Sparse := by
  unfold rationalContext rationalIndexPlan
  rw [Layout.indexPlan_value]
  exact context_sparse (P.rationalBase b) Function.surjective_id

/-- Sum of the actual split-vertex weights is linear in graph size. -/
-- Sketch: Original vertices contribute their incidence degree
-- plus two; there are two incidences per original edge at most.
theorem familyWeightAt_sum (b : P.Setup) :
    (∑ e, P.familyWeightAt b e) ≤ 2*P.n+5*P.redEdges := by
  unfold familyWeightAt
  rw [Context.cutWeight_sum]
  have h := (P.rationalContext_sparse b).1
  omega

variable (b : P.Setup) (S a : ℕ) (c : P.FiniteCursor)
variable (q : PointData P.n P.redEdges P.redEdges)
variable (f : Family (P.n+P.redEdges))

/-- The finite frame's actual cut incidence volume equals the
weighted family volume of the same ordered rows. -/
-- Sketch: Both sums visit exactly the row members and the same
-- retained original incidence lists.
theorem familyInput_volume :
    Point.volume (P.familyInput b S a c q f.rows)=familyWeight (P.familyWeightAt b) f := rfl

/-- The static incidence and group totals are independent of the
new numerical fields and retained family. -/
-- Sketch: Read the actual layout arrays, then apply sparse bounds.
theorem familyInput_staticVolume :
    Build.incidenceVolume (P.familyInput b S a c q f.rows) ≤ 2*P.redEdges ∧
    Build.memberVolume (P.familyInput b S a c q f.rows) ≤ P.redEdges :=
  P.rationalContext_sparse b

/-- A public record budget for every family of bounded weighted
input volume. -/
def familyCapacity (D : ℕ) : ℕ := 4*(D*(2*P.n+5*P.redEdges))+4*P.redEdges

/-- All replies of the hierarchy with the degree-weighted envelope
give the same capacity bound for the actual sparse builder. -/
-- Sketch: Substitute the actual weighted family volume into the
-- builder's all-reply sparse opening bound.
theorem familyInput_capacity (D : ℕ)
    (h : familyWeight (P.familyWeightAt b) f ≤ D*(2*P.n+5*P.redEdges)) :
    Build.capacity (P.familyInput b S a c q f.rows) ≤ P.familyCapacity D := by
  unfold Build.capacity familyCapacity
  rw [P.familyInput_volume b S a c q f]
  omega

/-- Structural builder reserve includes every actual incidence,
group and cut visit on any numerical input. -/
-- Sketch: Apply the builder's all-reply structural work bound,
-- and substitute the static and weighted family bounds.
theorem familyInput_buildWork (D : ℕ)
    (hv : familyWeight (P.familyWeightAt b) f ≤ D*(2*P.n+5*P.redEdges)) :
    Build.dataWorkFee (P.familyInput b S a c q f.rows) ≤
      buildReserve P.n P.redEdges P.redEdges P.redEdges f.count D := by
  have h := Build.dataWorkFee_le (P.familyInput b S a c q f.rows)
  obtain ⟨hi,hm⟩ := P.familyInput_staticVolume b S a c q f
  rw [P.familyInput_volume b S a c q f] at h
  unfold buildReserve
  omega

/-- Rational builder arithmetic count uses the same sparse
weighted envelope independently of numerical replies. -/
-- Sketch: Substitute the static totals and actual weighted
-- cut volume into the explicit scalar allowance.
theorem familyInput_arithmeticWork (D : ℕ)
    (hv : familyWeight (P.familyWeightAt b) f ≤ D*(2*P.n+5*P.redEdges)) :
    BuildRat.arithmeticFee (P.familyInput b S a c q f.rows) ≤
      buildReserve P.n P.redEdges P.redEdges P.redEdges f.count D := by
  unfold BuildRat.arithmeticFee buildReserve
  change 100*(P.n+P.redEdges+P.redEdges+P.redEdges+1) +
    20*Point.volume (P.familyInput b S a c q f.rows) +
    Build.incidenceVolume (P.familyInput b S a c q f.rows) +
    2*Build.memberVolume (P.familyInput b S a c q f.rows)+P.redEdges ≤ _
  rw [P.familyInput_volume b S a c q f]
  obtain ⟨hi,hm⟩ := P.familyInput_staticVolume b S a c q f
  omega

end BlockFlow.MaxFlow.Input
