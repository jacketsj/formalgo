import BlockFlow.Impl.Shortcut.DecomposeBudget
import BlockFlow.Impl.CMGPrep.Matching

/-!
# Eager measured round matching

The actual raw-flow and supply scans prepare an opaque decomposition.
Use its eager measured implementation, then the same bounded endpoint
prune. Charge the fixed linear preparation/prune visits and the actual
shortcut structural meter, including unsuccessful decomposition paths.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Impl.Shortcut BlockFlow.Approx.Level

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Structural allowance of the raw-flow and two incidence/supply
scans, including finite gathers and indexed vector writes. -/
def rawBudget (n m : ℕ) : ℕ := 32 * (n + m + 1)

/-- Structural allowance for the bounded list prefix extraction
and the actual prune traversal. -/
def pruneBudget (n m : ℕ) : ℕ := 16 * (m + 2 * n + 1)

/-- Actual eager matching with measured shortcut and local scans. -/
def roundMatchingMeasured (φ : V) (f : Fin (m + (n + (n + n))) → V)
    (blocked left : Fin n → Bool) (d : Fin n → V) :
    Method (OpRet V) (Charged (Option (DecompositionReply V n))) := do
  let raw ← rawM G φ f blocked
  let dec ← decomposeMeasured G raw.flow raw.source raw.sink
  match dec.value with
  | none => pure ⟨none, rawBudget n m + dec.cost⟩
  | some out =>
    let records ← pruneM d raw.source left (out.records.take (m + 2 * n))
    pure ⟨some {out with records := records}, rawBudget n m + dec.cost + pruneBudget n m⟩

-- Sketch: The same raw-flow input is supplied to the eager
-- decomposition, whose erased output equals the old decomposition.
-- The prune receives exactly the same bounded endpoint list.
theorem roundMatchingMeasured_value (φ : V) (f : Fin (m + (n + (n + n))) → V)
    (blocked left : Fin n → Bool) (d : Fin n → V) :
    Charged.value <$> roundMatchingMeasured G φ f blocked left d =
      roundMatchingM G φ f blocked left d := by
  unfold roundMatchingMeasured roundMatchingM
  rw [← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => rawM G φ f blocked >>= h)
  funext raw
  rw [bind_assoc]
  conv_rhs => rw [← decomposeMeasured_value, ← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => decomposeMeasured G raw.flow raw.source raw.sink >>= h)
  funext dec
  simp only [pure_bind]
  cases h : dec.value with
  | none => rfl
  | some out =>
    rw [bind_assoc]
    simp only [pure_bind]

/-- Full local structural allowance for one successful or failed
matching on represented dimensions n,m. -/
def matchingBudget (n m : ℕ) : ℕ :=
  rawBudget n m + decomposeBudget n m + pruneBudget n m

-- Sketch: Sum the measured shortcut allowance with the bounded
-- raw-flow/preparation and endpoint-list prune passes.
theorem roundMatchingMeasured_work (φ : V) (f : Fin (m + (n + (n + n))) → V)
    (blocked left : Fin n → Bool) (d : Fin n → V) :
    (roundMatchingMeasured G φ f blocked left d).Ensures (fun out =>
      out.cost ≤ matchingBudget n m) := by
  unfold roundMatchingMeasured
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro raw
  rw [Method.ensures_bind]
  refine (decomposeMeasured_work G raw.flow raw.source raw.sink).weaken ?_
  intro dec hdec
  cases h : dec.value with
  | none =>
    apply (Method.ensures_pure _ _).mpr
    change rawBudget n m + dec.cost ≤ matchingBudget n m
    unfold matchingBudget
    omega
  | some out =>
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro rs
    apply (Method.ensures_pure _ _).mpr
    change rawBudget n m + dec.cost + pruneBudget n m ≤ matchingBudget n m
    unfold matchingBudget
    omega

-- Sketch: Substitute the harmonic shortcut polynomial coefficient;
-- both remaining local scans are linear and fit its logarithmic
-- size factor.
theorem matchingBudget_le (B n m : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    matchingBudget n m ≤ 3072 * logCount B ^ 2 * (n + m + 1) := by
  let w := n + m + 1
  let J := logCount B
  have hJ : 1 ≤ J := logCount_pos B
  have hw : w ≤ J ^ 2 * w := by
    simpa using Nat.mul_le_mul_right w (Nat.one_le_pow _ _ hJ)
  have hd := decomposeBudget_le B n m hn hm
  unfold matchingBudget rawBudget pruneBudget
  change 32 * w + decomposeBudget n m + 16 * (m + 2 * n + 1) ≤ 3072 * J ^ 2 * w
  change decomposeBudget n m ≤ 3000 * J ^ 2 * w at hd
  have he : m + 2 * n + 1 ≤ 2 * w := by unfold w; omega
  rw [show 3072 * J ^ 2 * w = 3072 * (J ^ 2 * w) by ring]
  rw [show 3000 * J ^ 2 * w = 3000 * (J ^ 2 * w) by ring] at hd
  omega

end BlockFlow.Impl.CMGPrep
