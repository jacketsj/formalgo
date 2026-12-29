import BlockFlow.Impl.Build.CutWork
import BlockFlow.Impl.Build.Payload

/-!
# Measured complete sparse matrix sweeps

Allocate the bucket heads, gradient vector and scratch table once.
After the marked cut sweeps, the two fixed-size loops each charge
one local insertion pair per edge or group. The returned payload
remains bounded by the exact previously verified capacity.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
variable (zero four quarter : V) (resBal : Fin n → V) (resCap : Fin m → V)
  (resLoad : Fin J → V)

/-- Execute all three actual builder sweeps, retaining a meter. -/
def sweepsWork : Method (OpRet V) (Charged (State V m J L K)) := do
  let init := Charged.pay (n + m + (m + (m + J)) + 2 * (L + J) + L)
    (Tables.empty, Vector.replicate (L + J) zero)
  let s ← cutsWork x resBal resCap zero (List.finRange L) (Vector.replicate (n + m) false)
    init.value
  let a ← Method.foldWork (fun t e => Method.localWork 10 (flowLoad x zero four t e))
    (List.finRange m) (Charged.pay m s.value.1)
  let b ← Method.foldWork (fun t j => Method.localWork 12 (load x four quarter resLoad t j))
    (List.finRange J) (Charged.pay J (a.value,s.value.2))
  pure ⟨b.value, init.cost + s.cost + a.cost + b.cost + 2⟩

/-- The measured sweeps preserve the exact scalar request sequence. -/
-- Sketch: Project the cut pass and then the measured edge and
-- group loops at their actual accumulators.
theorem sweepsWork_erase :
    Charged.value <$> sweepsWork x zero four quarter resBal resCap resLoad =
      sweeps x zero four quarter resBal resCap resLoad := by
  simp only [sweepsWork, sweeps, Charged.pay_value, ← bind_pure_comp, bind_assoc, pure_bind]
  rw [← cutsWork_erase x resBal resCap zero]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext s
  have he := Method.foldWork_erase (fun t e => Method.localWork 10 (flowLoad x zero four t e))
    (List.finRange m) (Charged.pay m s.value.1)
  simp only [Method.localWork_erase, Charged.pay_value] at he
  rw [← he]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext a
  have h := Method.foldWork_erase (fun t j =>
    Method.localWork 12 (load x four quarter resLoad t j))
    (List.finRange J) (Charged.pay J (a.value,s.value.2))
  simp only [Method.localWork_erase, Charged.pay_value] at h
  rw [bind_pure_comp]
  exact h

/-- The complete sweeps have linear work in the dimension ranges
and the actual input incidence volume. -/
-- Sketch: Bound the cut fold by the row sum, then add the two
-- fixed-size traversal allowances and initial allocation.
theorem sweepsWork_cost :
    (sweepsWork x zero four quarter resBal resCap resLoad).Ensures (fun z =>
      z.cost ≤ n + 15 * m + 17 * J + 12 * L + 42 * Point.volume x + 2) := by
  unfold sweepsWork
  rw [Method.ensures_bind]
  have h := cutsWork_cost x resBal resCap zero (List.finRange L)
    (Vector.replicate (n + m) false) (Tables.empty,Vector.replicate (L + J) zero)
  rw [Buckets.sum_finRange, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  change (cutsWork x resBal resCap zero (List.finRange L)
    (Vector.replicate (n + m) false) (Tables.empty,Vector.replicate (L + J) zero)).Ensures
      (fun s => s.cost ≤ 42 * Point.volume x + L * 9) at h
  refine h.weaken ?_
  intro s hs
  rw [Method.ensures_bind]
  have h₁ := Method.foldWork_cost (fun t e => Method.localWork 10 (flowLoad x zero four t e))
    (List.finRange m) (Charged.pay m s.value.1) (fun _ => 10)
    (fun _ _ => Method.localWork_cost ..)
  refine h₁.weaken ?_
  intro a ha
  rw [Method.ensures_bind]
  have h₂ := Method.foldWork_cost (fun t j =>
    Method.localWork 12 (load x four quarter resLoad t j))
    (List.finRange J) (Charged.pay J (a.value,s.value.2)) (fun _ => 12)
    (fun _ _ => Method.localWork_cost ..)
  refine h₂.weaken ?_
  intro b hb
  simp only [Method.ensures_pure, Charged.pay_cost]
  simp at ha hb
  omega

/-- The returned sparse record count obeys the old unconditional
capacity estimate. -/
-- Sketch: Correct value erasure transports the completed-path property.
theorem sweepsWork_size :
    (sweepsWork x zero four quarter resBal resCap resLoad).Ensures (fun z =>
      payload z.value ≤ capacity x) := by
  rw [← Method.ensures_map Charged.value (sweepsWork x zero four quarter resBal resCap resLoad)
    (fun s => payload s ≤ capacity x), sweepsWork_erase]
  exact sweeps_size x resBal resCap zero four quarter resLoad

end BlockFlow.Impl.Build
