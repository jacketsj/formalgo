import Engine.FiniteExtrema

/-! Optimize a score over a family of verifiable answers. Correctness
of the selection only needs an implication from the exact specification
to passing a check, and another from passing to the returned guarantee. -/
namespace Engine.IndexFold

variable {n : Nat} (hn : 0 < n)
  (score : Fin n → Nat) (pass : Fin n → Prop) [DecidablePred pass]

/-- The score of a rejected answer is below every accepted one. -/
def select (hn : 0 < n) (score : Fin n → Nat) (pass : Fin n → Prop)
    [DecidablePred pass] : Fin n :=
  argmax hn (fun i => if pass i then score i + 1 else 0)

theorem select_spec {j : Fin n} (hj : pass j) :
    pass (select hn score pass) ∧ score j ≤ score (select hn score pass) := by
  have h := le_argmax hn (fun i => if pass i then score i + 1 else 0) j
  change (if pass j then score j + 1 else 0) ≤
    if pass (select hn score pass) then score (select hn score pass) + 1 else 0 at h
  rw [if_pos hj] at h
  split at h
  · exact ⟨by assumption, Nat.le_of_succ_le_succ h⟩
  · omega

/-- Use a gap between what guarantees acceptance and what a successful
check guarantees. No monotonicity, uniqueness, or promise about
unsuccessful attempts is required. -/
theorem select_gap {exactly relaxed : Fin n → Prop}
    (accept : ∀ j, exactly j → pass j)
    (sound : ∀ j, pass j → relaxed j) {j : Fin n} (hj : exactly j) :
    relaxed (select hn score pass) ∧ score j ≤ score (select hn score pass) := by
  obtain ⟨h, le⟩ := select_spec hn score pass (accept j hj)
  exact ⟨sound _ h, le⟩

end Engine.IndexFold
