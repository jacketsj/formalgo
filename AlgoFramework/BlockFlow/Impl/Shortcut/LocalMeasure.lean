import BlockFlow.Impl.Shortcut.PairMeasure
import BlockFlow.Impl.Shortcut.Local

/-!
# Measured local elimination under arbitrary replies

Use the eager measured pair at every iteration of the bounded local
loop. A failed pair or exhausted fuel retains the accumulated work
meter. The incidence credit is consumed by cleanup and grows by at
most four per completed pair. A successful local result also reports
a bounded notification list and allocated extent.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec

variable {A V : Type} [DecidableEq V] {k : ℕ}

/-- Actual local loop with eager storage and structural measurement.
The fixed four-unit control term covers the degree/fuel check and
the constant-length notification append for a completed pair. -/
def localMeasured (idx : V ↪ Fin k) (v : V) (s : Store A V k) (budget : ℕ) :
    Method (OpRet A) (Charged (Option (LocalReply A V k))) :=
  if s.degree idx v = 0 then pure ⟨some ⟨s, 0, 0, []⟩, 4⟩
  else match budget with
    | 0 => pure ⟨none, 4⟩
    | b + 1 => do
      let r ← pairMeasured idx s v
      match r.value with
      | none => pure ⟨none, r.cost + 4⟩
      | some pair =>
        let rest ← localMeasured idx v pair.store b
        pure ⟨rest.value.map (fun out => ⟨out.store, 1 + out.pairs,
          pair.skipped + out.skipped, pair.touched ++ out.touched⟩),
          r.cost + rest.cost + 4⟩

-- Sketch: Both loops have identical degree/fuel control. Erase the
-- eager pair's meter, then the recursive local meter, using their
-- projection equalities on the same returned stores.
theorem localMeasured_value (idx : V ↪ Fin k) (v : V) (s : Store A V k) (budget : ℕ) :
    Charged.value <$> localMeasured idx v s budget = localRun idx v s budget := by
  induction budget generalizing s with
  | zero => by_cases hz : s.degree idx v = 0 <;> simp [localMeasured, localRun, hz]
  | succ budget ih =>
    by_cases hz : s.degree idx v = 0
    · simp [localMeasured, localRun, hz]
    simp only [localMeasured, localRun, hz, if_false]
    rw [← bind_pure_comp, bind_assoc]
    conv_rhs => rw [← pairMeasured_value, ← bind_pure_comp, bind_assoc]
    apply congrArg (fun f => pairMeasured idx s v >>= f)
    funext r
    simp only [pure_bind]
    cases h : r.value with
    | none => rfl
    | some pair =>
      rw [bind_assoc]
      simp only [pure_bind]
      rw [← ih pair.store, ← bind_pure_comp, bind_assoc]
      congr 1

/-- On success, retain the remaining incidence credit, actual pair
count and bounded structural changes. On failure, the whole remaining
budget is available to pay the accumulated attempted work. -/
def LocalMeasuredBound (s : Store A V k) (budget : ℕ)
    (out : Charged (Option (LocalReply A V k))) : Prop :=
  match out.value with
  | none => out.cost ≤ s.credit + 72 * budget + 4
  | some r => r.pairs ≤ budget ∧ out.cost + r.store.credit ≤ s.credit + 72 * r.pairs + 4 ∧
      r.store.slots.size ≤ s.slots.size + 2 * r.pairs ∧ r.touched.length ≤ 2 * r.pairs

-- Sketch: Induct over the pairing allowance. A successful pair
-- pays its cleanup by lost incidence credit and contributes its
-- constant block and at most four new incidence records. A local
-- failure is paid by the remaining budget and current credit.
theorem localMeasured_work (idx : V ↪ Fin k) (v : V) (s : Store A V k) (budget : ℕ) :
    (localMeasured idx v s budget).Ensures (LocalMeasuredBound s budget) := by
  induction budget generalizing s with
  | zero =>
    by_cases hz : s.degree idx v = 0
    · simp [localMeasured, hz, LocalMeasuredBound, Nat.add_comm]
    · simp [localMeasured, hz, LocalMeasuredBound, Nat.add_comm]
  | succ b ih =>
    by_cases hz : s.degree idx v = 0
    · simp [localMeasured, hz, LocalMeasuredBound, Nat.add_comm]
    simp only [localMeasured, hz, if_false, Method.ensures_bind]
    refine (pairMeasured_work idx s v).weaken ?_
    intro out hout
    cases h : out.value with
    | none =>
      simp only [Method.ensures_pure]
      change out.cost + 4 ≤ s.credit + 72 * (b + 1) + 4
      simp only [PairMeasuredBound, h] at hout
      omega
    | some pair =>
      simp only [Method.ensures_bind]
      simp only [PairMeasuredBound, h] at hout
      refine (ih pair.store).weaken ?_
      intro rest hrest
      apply (Method.ensures_pure _ _).mpr
      cases hr : rest.value with
      | none =>
        simp only [LocalMeasuredBound, hr, Option.map_none] at hrest ⊢
        omega
      | some r =>
        simp only [LocalMeasuredBound, hr, Option.map_some, List.length_append] at hrest ⊢
        exact ⟨by omega, by omega, by omega, by omega⟩

end BlockFlow.Impl.Shortcut
