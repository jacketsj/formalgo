import BlockFlow.Impl.Services.Replay
import Engine.Charged
import Engine.AllowancePost
import Engine.MethodPostprocess

/-!
# Measured finite-tape replay

The scalar evaluator retains the underlying structural meter and
adds a fixed local allowance for each visited bit or scalar
continuation. Only the consumed tape prefix is accessed. The
positive scalar-request fee bounds this additional replay charge.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec

variable {V A : Type}

/-- Replay the actual measured method and charge each visited request
record. Unused tape suffixes are never traversed. -/
def replayMeasured : Method (Reply V) (Charged A) → List (Fin 2) →
    Method (OpRet V) (Charged A)
  | .done z, _ => pure z
  | .call .bit k, xs => do
    let out ← replayMeasured (k (xs.headD 0)) xs.tail
    pure ⟨out.value, out.cost + 4⟩
  | .call (.scalar q) k, xs => do
    let x ← Method.ask (R := OpRet V) q
    let out ← replayMeasured (k x) xs
    pure ⟨out.value, out.cost + 4⟩

-- Sketch: Each request takes the original scalar or tape reply,
-- and the recursive erasure leaves the same terminal answer.
theorem replayMeasured_value (p : Method (Reply V) (Charged A)) (xs : List (Fin 2)) :
    Charged.value <$> replayMeasured p xs = replay (Charged.value <$> p) xs := by
  induction p generalizing xs with
  | done z => rfl
  | call q k ih =>
    cases q with
    | bit =>
      unfold replayMeasured
      change _ = replay (Charged.value <$> k (xs.headD 0)) xs.tail
      rw [← bind_pure_comp, bind_assoc]
      simp only [pure_bind]
      rw [bind_pure_comp, ih]
    | scalar q =>
      unfold replayMeasured
      change _ = Method.call q (fun x => replay (Charged.value <$> k x) xs)
      rw [← bind_pure_comp, bind_assoc]
      change Method.call q (fun x =>
        ((replayMeasured (k x) xs >>= fun out => pure (⟨out.value, out.cost + 4⟩ : Charged A)) >>=
          fun a => pure a.value)) = _
      apply congrArg (Method.call q)
      funext x
      rw [bind_assoc]
      simp only [pure_bind]
      rw [bind_pure_comp, ih]

-- Sketch: Every scalar question has fee one or hCost; each bit
-- has fee one. At positive hCost each visited continuation can
-- be charged by four times the original combined fee.
theorem fee_pos (hCost : ℕ) (hc : 1 ≤ hCost) (q : Ask V) : 1 ≤ fee hCost q := by
  cases q with
  | bit => exact le_rfl
  | scalar q => cases q <;> first | exact le_rfl | exact hc

-- Sketch: Induction retains the underlying actual terminal meter
-- and original path fee as witnesses. Each visited request adds
-- at most four units per original fee.
theorem replayMeasured_accounts (p : Method (Reply V) (Charged A)) (xs : List (Fin 2))
    (hCost : ℕ) (hc : 1 ≤ hCost) (P : Charged A → ℕ → Prop)
    (h : p.Accounts (fee hCost) P) :
    (replayMeasured p xs).Ensures (fun out =>
      ∃ z u, out.value = z.value ∧ out.cost ≤ z.cost + 4 * u ∧ P z u) := by
  induction p generalizing xs P with
  | done z => exact ⟨z, 0, rfl, by simp, h⟩
  | call q k ih =>
    have hf := fee_pos hCost hc q
    cases q with
    | bit =>
      rw [replayMeasured, Method.ensures_bind]
      refine (ih (xs.headD 0) xs.tail (fun z u => P z (fee hCost .bit + u)) (h _)).weaken ?_
      rintro out ⟨z, u, hv, hu, hP⟩
      apply (Method.ensures_pure _ _).mpr
      refine ⟨z, 1 + u, hv, ?_, hP⟩
      change out.cost + 4 ≤ z.cost + 4 * (1 + u)
      omega
    | scalar q =>
      rw [replayMeasured, Method.ensures_bind]
      apply Method.any_reply
      intro x
      rw [Method.ensures_bind]
      refine (ih x xs (fun z u => P z (fee hCost (.scalar q) + u)) (h x)).weaken ?_
      rintro out ⟨z, u, hv, hu, hP⟩
      apply (Method.ensures_pure _ _).mpr
      refine ⟨z, fee hCost (.scalar q) + u, hv, ?_, hP⟩
      change out.cost + 4 ≤ z.cost + 4 * (fee hCost (.scalar q) + u)
      rw [Nat.mul_add]
      omega

-- Sketch: The measured original terminal fee and structural
-- allowance give a combined ceiling for replay on any tape.
theorem replayMeasured_work (p : Method (Reply V) (Charged A)) (xs : List (Fin 2))
    (hCost : ℕ) (hc : 1 ≤ hCost) (B C : ℕ)
    (hp : p.Within (fee hCost) C) (hw : p.Ensures (fun out => out.cost ≤ B)) :
    (replayMeasured p xs).Ensures (fun out => out.cost ≤ B + 4 * C) := by
  refine (replayMeasured_accounts p xs hCost hc _ (hp.and_ensures hw)).weaken ?_
  rintro out ⟨z, u, hv, hu, hB⟩
  exact hu.trans (Nat.add_le_add hB.2 (Nat.mul_le_mul_left _ hB.1))

-- Sketch: Erasing the meter commutes with the scalar replay and
-- does not affect the scalar request fee.
theorem replayMeasured_within (p : Method (Reply V) (Charged A)) (xs : List (Fin 2))
    (hCost C : ℕ) (hp : p.Within (fee hCost) C) :
    (replayMeasured p xs).Within (opFee hCost) C := by
  rw [← Method.within_map_iff _ Charged.value, replayMeasured_value]
  apply replay_within _ xs
  exact (Method.within_map_iff _ _ _ _).mpr hp

end BlockFlow.Impl.Services
