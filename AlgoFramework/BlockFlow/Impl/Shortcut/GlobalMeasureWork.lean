import BlockFlow.Impl.Shortcut.GlobalMeasure

/-!
# All-reply amortized work of global shortcut elimination

Incidence-stack length pays lazy dead-record cleanup. The live heap
population, multiplied by its per-operation size-cap fee, pays stale
pops. A completed pair can add at most four incidence records and two
heap notifications. The remaining pairing budget pays both the
immediate operations and these increases in credit. No balance or
positivity assumption is needed for this bounded implementation.
-/

namespace BlockFlow.Impl.Shortcut.GlobalState

open Engine Engine.Priority BlockFlow.Gen.Shortcut BlockFlow.Spec

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Retained stack and heap resource credit. -/
def resourceCredit (s : GlobalState A V k) (cap : ℕ) : ℕ :=
  s.store.credit + heapUnit cap * s.queueLen

/-- Per-pair structural allowance including potential growth
from its at most two endpoint notifications. -/
def surgeryUnit (cap : ℕ) : ℕ := 80 + 4 * heapUnit cap

/-- Total remaining credit and allowances, including one fixed
control block per remaining vertex iteration. -/
def remainingWork (s : GlobalState A V k) (cap fuel budget : ℕ) : ℕ :=
  resourceCredit s cap + surgeryUnit cap * budget + 24 * (fuel + 1)

/-- Credit of a successful returned state. Failure consumes
the work already performed but retains no further state. -/
def returnedCredit (cap : ℕ) : Option (GlobalState A V k) → ℕ
  | none => 0
  | some s => resourceCredit s cap

/-- Structural meter and allocated extent postcondition. -/
def RunMeasuredBound (s : GlobalState A V k) (cap fuel budget : ℕ)
    (out : Charged (Option (GlobalState A V k))) : Prop :=
  out.cost + returnedCredit cap out.value ≤ remainingWork s cap fuel budget ∧
    ∀ t, out.value = some t → t.store.slots.size ≤ s.store.slots.size + 2 * budget

-- Sketch: One global successful step pays the measured selection
-- by its decreased heap length, local elimination by incidence
-- credit and the pair coefficient, and commit by its notifications.
-- The shared pairing allowance decreases by the actual count.
theorem runFuelMeasured_work (idx : V ↪ Fin k) (s : GlobalState A V k)
    (fuel budget cap : ℕ) (hq : (heapQ V).Valid s.heap)
    (hlen : ((heapQ V).contents s.heap).length = s.queueLen)
    (hcap : s.queueLen + 2 * budget ≤ cap) :
    (runFuelMeasured idx s fuel budget).Ensures (RunMeasuredBound s cap fuel budget) := by
  induction fuel generalizing s budget with
  | zero =>
    by_cases hz : s.remainingCount = 0
    · simp [runFuelMeasured, hz, RunMeasuredBound, returnedCredit, remainingWork, resourceCredit]
      omega
    · simp [runFuelMeasured, hz, RunMeasuredBound, returnedCredit, remainingWork, resourceCredit]
  | succ fuel ih =>
    by_cases hz : s.remainingCount = 0
    · simp [runFuelMeasured, hz, RunMeasuredBound, returnedCredit, remainingWork, resourceCredit]
      omega
    simp only [runFuelMeasured, hz, if_false]
    let U := heapUnit cap
    let C := surgeryUnit cap
    let sel := selectMeasured (readCell idx s.active) (s.store.degree idx) s.queueLen s.heap
    have hsel := selectMeasured_work (readCell idx s.active) (s.store.degree idx) s.queueLen cap
      s.heap hq (by omega)
    change SelectMeasuredBound s.heap cap sel at hsel
    cases he : sel.value with
    | none =>
      simp only [SelectMeasuredBound, he, hlen] at hsel
      change (pure (⟨none, sel.cost + 4⟩ : Charged (Option (GlobalState A V k))) :
        Method (OpRet A) _).Ensures _
      apply (Method.ensures_pure _ _).mpr
      simp [RunMeasuredBound, returnedCredit]
      unfold remainingWork resourceCredit
      omega
    | some r =>
      simp only [SelectMeasuredBound, he, hlen] at hsel
      have hpop : ((heapQ V).contents r.queue).length + r.pops = s.queueLen := hsel.2.1
      have hpay : sel.cost + U * ((heapQ V).contents r.queue).length ≤ U * s.queueLen := by
        rw [← hpop, Nat.mul_add]
        exact (Nat.add_le_add_right hsel.2.2 _).trans_eq (by rw [add_comm])
      change (localMeasured idx r.vertex s.store budget >>= _).Ensures _
      rw [Method.ensures_bind]
      refine (localMeasured_work idx r.vertex s.store budget).weaken ?_
      intro loc hloc
      cases hl : loc.value with
      | none =>
        simp only [LocalMeasuredBound, hl] at hloc
        apply (Method.ensures_pure _ _).mpr
        simp [RunMeasuredBound, returnedCredit]
        change sel.cost + loc.cost + 4 ≤ _
        unfold remainingWork resourceCredit
        change _ ≤ s.store.credit + U * s.queueLen + C * budget + 24 * (fuel + 1 + 1)
        have hp : 72 * budget ≤ C * budget :=
          Nat.mul_le_mul_right _ (by dsimp [C, surgeryUnit]; omega)
        omega
      | some lr =>
        simp only [LocalMeasuredBound, hl] at hloc
        let com := commitMeasured idx s r lr
        let next := com.value
        have hcb : ((heapQ V).contents r.queue).length + 2 * lr.pairs ≤ cap := by omega
        have hc := commitMeasured_work idx s r lr cap hsel.1 hpop hloc.2.2.2 hcb
        have hnCap : next.queueLen + 2 * (budget - lr.pairs) ≤ cap := by
          have hqLen : next.queueLen ≤ ((heapQ V).contents r.queue).length + 2 * lr.pairs := hc.2.2.1
          omega
        have hnStore : next.store = lr.store := rfl
        have hstep : sel.cost + loc.cost + com.cost + resourceCredit next cap + 4 ≤
            resourceCredit s cap + C * lr.pairs + 20 := by
          have hp : loc.cost + lr.store.credit ≤ s.store.credit + 72 * lr.pairs + 4 := hloc.2.1
          have hcom : com.cost + U * next.queueLen ≤
              U * ((heapQ V).contents r.queue).length + (4 * U + 8) * lr.pairs + 12 := hc.2.2.2
          unfold resourceCredit
          rw [hnStore]
          change _ ≤ s.store.credit + U * s.queueLen + C * lr.pairs + 20
          have he : C * lr.pairs = 72 * lr.pairs + (4 * U + 8) * lr.pairs := by
            unfold C U surgeryUnit
            ring
          rw [he]
          change sel.cost + loc.cost + com.cost + (lr.store.credit + U * next.queueLen) + 4 ≤ _
          omega
        change (runFuelMeasured idx next fuel (budget - lr.pairs) >>= _).Ensures _
        rw [Method.ensures_bind]
        refine (ih next (budget - lr.pairs) hc.1 hc.2.1 hnCap).weaken ?_
        intro rest hrest
        apply (Method.ensures_pure _ _).mpr
        refine ⟨?_, ?_⟩
        · have hrest' := hrest.1
          change rest.cost + returnedCredit cap rest.value ≤
            resourceCredit next cap + C * (budget - lr.pairs) + 24 * (fuel + 1) at hrest'
          change sel.cost + loc.cost + com.cost + rest.cost + 4 + returnedCredit cap rest.value ≤
            resourceCredit s cap + C * budget + 24 * (fuel + 1 + 1)
          have heq : C * budget = C * lr.pairs + C * (budget - lr.pairs) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hloc.1]
          rw [heq]
          omega
        · intro t ht
          have hslots := hrest.2 t ht
          rw [hnStore] at hslots
          have hlocSlots := hloc.2.2.1
          omega

end BlockFlow.Impl.Shortcut.GlobalState
