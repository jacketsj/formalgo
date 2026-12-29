import Engine.MethodPostprocess
import BlockFlow.Gen.DyadicTape

/-!
# Sign tapes generated from individual binary requests

Draw one unbiased bit for each sign. A row is indexed by the
vertices of the current local graph. Independent repetitions supply
the tape used by the cut-matching projection.
-/

namespace BlockFlow.Gen

open Engine Engine.Independent

variable {Q : Type} {R : Q → Type} (bit : Method R (Fin 2))

/-- Each row has one sign per local vertex. -/
def signTape (n t : ℕ) : Method R (List (Fin n → Bool)) :=
  repeatDraw (Coin.table (finTwoEquiv <$> bit) n) t

-- Sketch: Every draw writes exactly one cell of one row.
theorem signTape_within {fee : Q → ℕ} (hb : bit.Within fee 1) (n t : ℕ) :
    (signTape bit n t).Within fee (n * t) := by
  simpa only [signTape, Nat.mul_one, Nat.mul_comm t] using
    repeatDraw_within _ (Coin.table_within _ (hb.map finTwoEquiv) n) t

-- Sketch: Each Boolean outcome has one preimage of mass one half.
theorem bool_uniform :
    (PMF.uniformOfFintype (Fin 2)).map finTwoEquiv = PMF.uniformOfFintype Bool := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (finTwoEquiv.symm b)]
  · simp [PMF.uniformOfFintype_apply]
  · intro i hi
    simp [Ne.symm (mt finTwoEquiv.apply_eq_iff_eq_symm_apply.mp hi)]

-- Sketch: A tuple of fresh signs is uniform, then iterating the
-- tuple method gives the independent tape law.
theorem signTape_law (serve : ∀ q, PMF (R q))
    (hb : bit.interpret serve = PMF.uniformOfFintype (Fin 2)) (n t : ℕ) :
    (signTape bit n t).interpret serve = tapePMF (Law.uniform (Fin n → Bool)) t := by
  apply repeatDraw_law
  apply Coin.table_uniform
  rw [Method.interpret_pmf_map, hb, bool_uniform]

end BlockFlow.Gen
