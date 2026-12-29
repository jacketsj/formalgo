import BlockFlow.Impl.Shortcut.GlobalMeasureWork

/-!
# Complete all-reply shortcut resource envelope

Initialize the eager store and heap once. The harmonic
pairing budget fixes the maximum heap population and newly allocated
slots even for failed or inconsistent opaque replies. Combine the
initialized resource identities with the amortized global-loop meter.
-/

namespace BlockFlow.Impl.Shortcut.GlobalState

open Engine Engine.Priority BlockFlow.Gen.Shortcut

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Full structural allowance before endpoint-record extraction. -/
def eliminationBudget (k vertices records : ℕ) : ℕ :=
  let P := GlobalStore.pairingBudget vertices records
  let cap := vertices + 2 * P
  16 * (k + records + vertices + 1) + heapUnit cap * vertices +
    (2 * records + heapUnit cap * vertices + surgeryUnit cap * P + 24 * (vertices + 1))

-- Sketch: The initial incidence credit is two records per supplied
-- edge, and the initial queue has one snapshot per designated vertex.
-- The maximum heap cap permits two insertions per available pair.
-- Pay initialization and the global-loop meter, dropping any
-- nonnegative credit retained by a successful output.
theorem runMeasured_work (idx : V ↪ Fin k) (vs : List V) (es : List (Record A V)) :
    (runMeasured idx vs es).Ensures (fun out =>
      out.cost ≤ eliminationBudget k vs.length es.length ∧
      ∀ t, out.value = some t → t.store.slots.size ≤
        es.length + 2 * GlobalStore.pairingBudget vs.length es.length) := by
  let P := GlobalStore.pairingBudget vs.length es.length
  let cap := vs.length + 2 * P
  let init := startMeasured idx vs es
  have hinit := startMeasured_work idx vs es cap (by unfold cap; omega)
  have hcap : init.value.queueLen + 2 * P ≤ cap := by
    rw [hinit.2.2.1]
  have hrun := runFuelMeasured_work idx init.value vs.length P cap hinit.2.2.2.1
    hinit.2.2.2.2.1 hcap
  unfold runMeasured
  rw [Method.ensures_bind]
  refine hrun.weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  refine ⟨?_, ?_⟩
  · have hrec := hout.1
    change out.cost + returnedCredit cap out.value ≤ remainingWork init.value cap vs.length P at hrec
    unfold remainingWork resourceCredit at hrec
    rw [hinit.1, hinit.2.2.1] at hrec
    change init.cost + out.cost ≤ _
    change _ ≤ 16 * (k + es.length + vs.length + 1) + heapUnit cap * vs.length +
      (2 * es.length + heapUnit cap * vs.length + surgeryUnit cap * P + 24 * (vs.length + 1))
    have hi := hinit.2.2.2.2.2
    change init.cost ≤ 16 * (k + es.length + vs.length + 1) + heapUnit cap * vs.length at hi
    omega
  · intro t ht
    have h := hout.2 t ht
    rw [hinit.2.1] at h
    exact h

-- Sketch: A larger record budget gives a larger harmonic count,
-- which increases the heap population cap and its logarithmic fee.
theorem heapUnit_mono {a b : ℕ} (h : a ≤ b) : heapUnit a ≤ heapUnit b := by
  unfold heapUnit
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Queue.log2_succ_le h) _)

-- Sketch: All budget terms have nonnegative coefficients and depend
-- monotonically on the initial number of records.
theorem eliminationBudget_mono (k vertices : ℕ) {a b : ℕ} (h : a ≤ b) :
    eliminationBudget k vertices a ≤ eliminationBudget k vertices b := by
  have hp : GlobalStore.pairingBudget vertices a ≤ GlobalStore.pairingBudget vertices b :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)
  have hc := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hp) vertices
  have hu := heapUnit_mono hc
  let Pa := GlobalStore.pairingBudget vertices a
  let Pb := GlobalStore.pairingBudget vertices b
  let Ua := heapUnit (vertices + 2 * Pa)
  let Ub := heapUnit (vertices + 2 * Pb)
  have hp' : Pa ≤ Pb := hp
  have hu' : Ua ≤ Ub := hu
  change 16 * (k + a + vertices + 1) + Ua * vertices +
      (2 * a + Ua * vertices + (80 + 4 * Ua) * Pa + 24 * (vertices + 1)) ≤
    16 * (k + b + vertices + 1) + Ub * vertices +
      (2 * b + Ub * vertices + (80 + 4 * Ub) * Pb + 24 * (vertices + 1))
  gcongr

end BlockFlow.Impl.Shortcut.GlobalState
