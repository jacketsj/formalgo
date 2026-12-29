import BlockFlow.Impl.Point.SumsWork
import BlockFlow.Impl.Build.DataWork

/-!
# Complete measured sparse point update

The four actual charged schedule tables feed the measured scalar
consumers. All output scalars are gathered into physical vectors;
each price row is traversed only through its supplied sparse records.
Erasure preserves the original method exactly.
-/

namespace BlockFlow.Impl.Point

open Engine BlockFlow.Spec

variable {V : Type} [Inhabited V] {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- Measured arithmetic using the prepared sparse row tables. -/
def runWork (a : Plan n m L) (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) :
    Method (OpRet V) (Charged (IpmPoint V n m J)) :=
  Method.bindWork (Method.gatherWork (fun e => Method.localWork 8
    (moveNumeric x (r (l3a_cFlow e)) (x.flow e))) default) fun f' =>
  Method.bindWork (Method.gatherWork (fun e => Method.localWork 8
    (moveNumeric x (r (l3a_cSlack e)) (x.slack e))) default) fun s' =>
  Method.bindWork (Method.gatherWork (fun j => Method.localWork 8
    (moveNumeric x (r (l3a_cLoad j)) (x.load j))) default) fun z' =>
  Method.bindWork (Method.gatherWork (coefficientWork x a v) default) fun q =>
  Method.bindWork (Method.localWork 2 (l3a_mul x.alpha x.h)) fun ah =>
  Method.bindWork (Method.gatherWork (balanceWork x a q ah) default) fun yBal' =>
  Method.bindWork (Method.gatherWork (capWork x a q ah) default) fun yCap' =>
  Method.bindWork (Method.localWork 1 (l3a_const (V := V) 4)) fun four =>
  Method.bindWork (Method.gatherWork (fun j => Method.localWork 6 (do
    let den ← l3a_mul four (x.load j)
    let ql ← l3a_div (v (l3a_pLoad j)) den
    let t ← l3a_mul ah ql
    l3a_add (x.yLoad j) t)) default) fun yLoad' =>
  pure (Charged.pay 2 (f',s',z',yBal',yCap',yLoad'))

/-- The measured arithmetic has the original update query tree. -/
-- Sketch: Project the measured gathers and sparse sums, and
-- identify the singleton arithmetic callbacks.
theorem runWork_erase (a : Plan n m L)
    (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) :
    Charged.value <$> runWork x a r v = run x (indexed a) r v := by
  simp only [runWork, Method.bindWork_erase, Method.gatherWork_default_erase,
    Method.localWork_erase, coefficientWork_erase, balanceWork_erase, capWork_erase, run]
  simp only [move_characterization, moveNumeric, total_characterization, indexed,
    ← bind_pure_comp, pure_bind, Charged.pay_value]
  congr 1
  funext f
  congr 1
  funext s
  congr 1
  funext z
  congr 1
  congr 1
  funext k
  rw [coefficient_characterization]
  simp only [total_characterization]
  cases h : x.cuts k
  · rfl
  · congr 1

/-- Total number of stored records in all four update schedules. -/
def updateRecords (a : Plan n m L) : ℕ :=
  Buckets.size a.boundary + Buckets.size a.balance + Buckets.size a.plus + Buckets.size a.minus

/-- The coefficient gather sums actual boundary visits. -/
-- Sketch: Sum its per-row allowance using the stored row lengths.
theorem coefficientGather_cost (a : Plan n m L) (v : Fin (L + J) → V) :
    (Method.gatherWork (coefficientWork x a v) default).Ensures (fun z =>
      z.cost ≤ 9 * L + 1 + 4 * Buckets.size a.boundary) := by
  have h := Method.gatherWork_cost (coefficientWork x a v) default
    (fun k => 5+4*(Buckets.row a.boundary k).length) (coefficientWork_cost x a v)
  exact h.weaken fun _ hz => by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hz
    change _ ≤ 4*L+1+(L*5+4*Buckets.size a.boundary) at hz
    omega

/-- The balance gather sums actual sparse balance rows. -/
-- Sketch: Sum its local row allowances.
theorem balanceGather_cost (a : Plan n m L) (q : Fin L → V) (ah : V) :
    (Method.gatherWork (balanceWork x a q ah) default).Ensures (fun z =>
      z.cost ≤ 9 * n + 1 + 4 * Buckets.size a.balance) := by
  have h := Method.gatherWork_cost (balanceWork x a q ah) default
    (fun k => 5+4*(Buckets.row a.balance k).length) (balanceWork_cost x a q ah)
  exact h.weaken fun _ hz => by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hz
    change _ ≤ 4*n+1+(n*5+4*Buckets.size a.balance) at hz
    omega

/-- Capacity-price rows visit the actual positive and negative records. -/
-- Sketch: Sum the two row lengths at each edge.
theorem capGather_cost (a : Plan n m L) (q : Fin L → V) (ah : V) :
    (Method.gatherWork (capWork x a q ah) default).Ensures (fun z =>
      z.cost ≤ 11 * m + 1 + 4 * (Buckets.size a.plus + Buckets.size a.minus)) := by
  have h := Method.gatherWork_cost (capWork x a q ah) default
    (fun k => 7+4*((Buckets.row a.plus k).length+(Buckets.row a.minus k).length))
    (capWork_cost x a q ah)
  exact h.weaken fun _ hz => by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hz
    change _ ≤ 4*m+1+(m*7+4*(Buckets.size a.plus+Buckets.size a.minus)) at hz
    omega

/-- The arithmetic part costs only the dimension ranges and the
actual sparse schedule payload. -/
-- Sketch: Compose the three primal gathers, four sparse sums,
-- and final price gathers with their checked local budgets.
theorem runWork_cost (a : Plan n m L)
    (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) :
    (runWork x a r v).Ensures (fun z =>
      z.cost ≤ 9*n+35*m+22*J+9*L+12+4*updateRecords a) := by
  let A := 12*m+1
  let B := 12*J+1
  let C := 9*L+1+4*Buckets.size a.boundary
  let D := 9*n+1+4*Buckets.size a.balance
  let E := 11*m+1+4*(Buckets.size a.plus+Buckets.size a.minus)
  let F := 10*J+1
  have he : 9*n+35*m+22*J+9*L+12+4*updateRecords a =
      A+(A+(B+(C+(2+(D+(E+(1+(F+2)))))))) := by
    dsimp [A,B,C,D,E,F,updateRecords]
    omega
  rw [he, runWork]
  refine Method.bindWork_cost _ _ A _ (Build.fixedGatherWork_cost _ default 8) fun f' => ?_
  refine Method.bindWork_cost _ _ A _ (Build.fixedGatherWork_cost _ default 8) fun s' => ?_
  refine Method.bindWork_cost _ _ B _ (Build.fixedGatherWork_cost _ default 8) fun z' => ?_
  refine Method.bindWork_cost _ _ C _ (coefficientGather_cost x a v) fun q => ?_
  refine Method.bindWork_cost _ _ 2 _ (Method.localWork_cost ..) fun ah => ?_
  refine Method.bindWork_cost _ _ D _ (balanceGather_cost x a q ah) fun yBal' => ?_
  refine Method.bindWork_cost _ _ E _ (capGather_cost x a q ah) fun yCap' => ?_
  refine Method.bindWork_cost _ _ 1 _ (Method.localWork_cost ..) fun four => ?_
  refine Method.bindWork_cost _ _ F 2 (Build.fixedGatherWork_cost _ default 6) ?_
  intro yLoad'
  exact le_rfl

/-- Complete update with the actual charged preparation and consumers. -/
def updateWork (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) :
    Method (OpRet V) (Charged (IpmPoint V n m J)) :=
  let p := preparePlan x
  Method.addWork p.cost (runWork x p.value r v)

/-- Projection gives the existing represented point update. -/
-- Sketch: Substitute the charged schedule value and consumer projection.
theorem updateWork_erase (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) :
    Charged.value <$> updateWork x r v = update x r v := by
  simp only [updateWork, Method.addWork_erase, runWork_erase, preparePlan_value, update]

set_option maxHeartbeats 1000000 in
/-- The full point-update work, including all sparse preparation,
is linear in the actual incidence volume and dimensions. -/
-- Sketch: The four sparse tables have aggregate size at most
-- five times the cut incidence volume.
theorem updateWork_cost (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) :
    (updateWork x r v).Ensures (fun z =>
      z.cost ≤ 200 * (n + m + J + L + Point.volume x + 1)) := by
  have hp := preparePlan_cost x
  have hs := size_prepare_le x
  change updateRecords (prepare x) ≤ 5 * Point.volume x at hs
  have hr : updateRecords (preparePlan x).value ≤ 5 * Point.volume x := by
    rw [preparePlan_value]
    exact hs
  unfold updateWork
  have h := Method.addWork_cost (preparePlan x).cost _
    (runWork x (preparePlan x).value r v) (runWork_cost x (preparePlan x).value r v)
  exact h.weaken fun _ hz => by omega

end BlockFlow.Impl.Point
