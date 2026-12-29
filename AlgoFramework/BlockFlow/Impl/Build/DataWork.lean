import BlockFlow.Impl.Build.Data
import BlockFlow.Impl.Build.Size
import BlockFlow.Impl.Build.InputWork
import BlockFlow.Impl.Build.SweepsWork
import BlockFlow.Impl.Build.FinishWork

/-!
# Complete measured sparse solver-data builder

All scalar requests agree exactly with the indexed data builder.
The structural meter includes every residual scan, gather, sparse
cut pass, bucket close, integer row sort, prefix computation and
array freeze, even when the supplied lists or scalar replies are
outside the mathematical representation invariant.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- Complete data construction with the measured local kernels. -/
def dataWork : Method (OpRet V) (Charged
    (SysData V (m + (m + J)) (L + J) (m + (m + K)) × FCoefs V (m + (m + J)))) :=
  Method.bindWork (Method.localWork 1 (l3a_const 0)) fun zero =>
  Method.bindWork (Method.localWork 1 (l3a_const 1)) fun one =>
  Method.bindWork (Method.localWork 1 (l3a_const (-1))) fun negOne =>
  Method.bindWork (Method.localWork 1 (l3a_const 4)) fun four =>
  Method.bindWork (Method.localWork 1 (l3a_const (1/4))) fun quarter =>
  Method.bindWork (Method.localWork 2 (l3a_mul x.alpha x.h)) fun denom =>
  Method.bindWork (Method.gatherWork (resBalWork x zero) zero) fun resBal =>
  Method.bindWork (Method.gatherWork (fun e => Method.localWork 4 (l3a_resCap x e)) zero) fun resCap =>
  Method.bindWork (Method.gatherWork (resLoadWork x zero) zero) fun resLoad =>
  Method.bindWork (Method.gatherWork (fun c => Method.localWork 12 (l3a_coefAt x one denom c))
    (zero,zero,zero)) fun coefs =>
  Method.bindWork (Method.gatherWork (fun c => Method.localWork 4
    (l3a_f0Coord (coefs c).1 (coefs c).2.1 (coefs c).2.2)) zero) fun sums =>
  Method.bindWork (blocksWork (l3a_blockOfCoord x) sums zero) fun f0 =>
  Method.bindWork (sweepsWork x zero four quarter resBal resCap resLoad) fun s =>
    finishWork x zero negOne coefs f0 s

/-- Projection erases all local work without changing any numerical
request, including its dependence on preceding replies. -/
-- Sketch: Compose the projection of each measured component.
theorem dataWork_erase : Charged.value <$> dataWork x = data x := by
  simp only [dataWork, Method.bindWork_erase, Method.localWork_erase,
    Method.gatherWork_erase, resBalWork_erase, resLoadWork_erase, blocksWork_erase,
    sweepsWork_erase, finishWork_erase, data, gather]

/-- Aggregate actual incidence-list length used by the balance sweep. -/
def incidenceVolume := ∑ v : Fin n, (x.inc v).length

/-- Aggregate actual group-list length used by the load sweep. -/
def memberVolume := ∑ j : Fin J, (x.members j).length

-- Sketch: Bound the measured gather by the sum of the residual charges.
theorem balanceWork_cost (zero : V) :
    (Method.gatherWork (resBalWork x zero) zero).Ensures (fun z =>
      z.cost ≤ 7 * n + 1 + 5 * incidenceVolume x) := by
  have h := Method.gatherWork_cost (resBalWork x zero) zero
    (fun v => 5 * (x.inc v).length + 3) (resBalWork_cost x zero)
  exact h.weaken fun _ hz => by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    change _ ≤ 4 * n + 1 + (5 * incidenceVolume x + n * 3) at hz
    omega

-- Sketch: Bound the measured gather by the sum of the load residual charges.
theorem loadWork_cost (zero : V) :
    (Method.gatherWork (resLoadWork x zero) zero).Ensures (fun z =>
      z.cost ≤ 7 * J + 1 + 4 * memberVolume x) := by
  have h := Method.gatherWork_cost (resLoadWork x zero) zero
    (fun j => 4 * (x.members j).length + 3) (resLoadWork_cost x zero)
  exact h.weaken fun _ hz => by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    change _ ≤ 4 * J + 1 + (4 * memberVolume x + J * 3) at hz
    omega

-- Sketch: All callbacks are bounded fixed-size indexed arithmetic actions.
theorem fixedGatherWork_cost {N : ℕ} {A : Type} (f : Fin N → Method (OpRet V) A)
    (seed : A) (fee : ℕ) :
    (Method.gatherWork (fun i => Method.localWork fee (f i)) seed).Ensures
      (fun z => z.cost ≤ (4 + fee) * N + 1) := by
  have h := Method.gatherWork_cost (fun i => Method.localWork fee (f i)) seed
    (fun _ => fee) (fun _ => Method.localWork_cost ..)
  exact h.weaken fun z hz => by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    change z.cost ≤ 4 * N + 1 + N * fee at hz
    rw [Nat.add_mul, Nat.mul_comm fee N]
    exact hz.trans_eq (by ac_rfl)

/-- Complete structural allowance including the actual sparse storage
and all incidence and member scans. -/
def dataWorkFee :=
  7 + (7 * n + 1 + 5 * incidenceVolume x) + (8 * m + 1) +
    (7 * J + 1 + 4 * memberVolume x) + (16 * (m + (m + J)) + 1) +
    (8 * (m + (m + J)) + 1) + (6 * (m + (m + J)) + (m + (m + K))) +
    (n + 15 * m + 17 * J + 12 * L + 42 * Point.volume x + 2) +
    (10 * (m + (m + J)) + 30 * (L + J) + 4 * (m + (m + K)) + 27 * capacity x + 15)

/-- Measured data construction satisfies its complete allowance
on every opaque reply. -/
-- Sketch: Compose the initial gathers, the measured sweeps and
-- their returned payload bound, then the finish allowance.
theorem dataWork_cost :
    (dataWork x).Ensures (fun z => z.cost ≤ dataWorkFee x) := by
  let A := 7*n+1+5*incidenceVolume x
  let B := 8*m+1
  let C := 7*J+1+4*memberVolume x
  let D := 16*(m+(m+J))+1
  let E := 8*(m+(m+J))+1
  let F := 6*(m+(m+J))+(m+(m+K))
  let G := n+15*m+17*J+12*L+42*Point.volume x+2
  let H := 10*(m+(m+J))+30*(L+J)+4*(m+(m+K))+27*capacity x+15
  have he : dataWorkFee x = 1+(1+(1+(1+(1+(2+(A+(B+(C+(D+(E+(F+(G+H)))))))))))) := by
    dsimp [dataWorkFee, A,B,C,D,E,F,G,H]
    omega
  rw [he, dataWork]
  refine Method.bindWork_cost _ _ 1 _ (Method.localWork_cost ..) fun zero => ?_
  refine Method.bindWork_cost _ _ 1 _ (Method.localWork_cost ..) fun one => ?_
  refine Method.bindWork_cost _ _ 1 _ (Method.localWork_cost ..) fun negOne => ?_
  refine Method.bindWork_cost _ _ 1 _ (Method.localWork_cost ..) fun four => ?_
  refine Method.bindWork_cost _ _ 1 _ (Method.localWork_cost ..) fun quarter => ?_
  refine Method.bindWork_cost _ _ 2 _ (Method.localWork_cost ..) fun denom => ?_
  refine Method.bindWork_cost _ _ A _ (balanceWork_cost x zero) fun resBal => ?_
  refine Method.bindWork_cost _ _ B _ (fixedGatherWork_cost (l3a_resCap x) zero 4) fun resCap => ?_
  refine Method.bindWork_cost _ _ C _ (loadWork_cost x zero) fun resLoad => ?_
  refine Method.bindWork_cost _ _ D _
    (fixedGatherWork_cost (l3a_coefAt x one denom) (zero,zero,zero) 12) fun coefs => ?_
  refine Method.bindWork_cost _ _ E _ (fixedGatherWork_cost
    (fun c => l3a_f0Coord (coefs c).1 (coefs c).2.1 (coefs c).2.2) zero 4) fun sums => ?_
  refine Method.bindWork_cost _ _ F _ (blocksWork_cost (l3a_blockOfCoord x) sums zero) fun f0 => ?_
  refine Method.bindWork_cost_of _ _ G H (fun s => payload s ≤ capacity x)
    (Method.ensures_both (sweepsWork_cost x zero four quarter resBal resCap resLoad)
      (sweepsWork_size x zero four quarter resBal resCap resLoad)) ?_
  intro s hs
  exact (finishWork_cost x zero negOne coefs f0 s).weaken fun _ hz => by
    dsimp [H]
    omega

/-- The combined allowance is linear in the layout dimensions,
input list volumes and actual cut incidence volume. -/
-- Sketch: Expand the sparse payload bound into the cut-volume bound.
theorem dataWorkFee_le :
    dataWorkFee x ≤ 500 * (n + m + J + L + K + 1 +
      incidenceVolume x + memberVolume x + Point.volume x) := by
  unfold dataWorkFee capacity
  omega

/-- Measured data also retains the original all-reply sparse-size guarantee. -/
-- Sketch: Apply the original size theorem through value projection.
theorem dataWork_size :
    (dataWork x).Ensures (fun z => records z.value.1 ≤ capacity x) := by
  rw [← Method.ensures_map Charged.value (dataWork x) (fun z => records z.1 ≤ capacity x),
    dataWork_erase]
  exact data_size x

end BlockFlow.Impl.Build
