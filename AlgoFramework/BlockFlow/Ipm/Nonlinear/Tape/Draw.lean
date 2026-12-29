import BlockFlow.Gen.BinaryReplayCursor
import BlockFlow.Gen.DyadicTape
import Engine.BitWordsPairs
import Engine.MethodPostprocess

/-! # Fixed-width fair-bit trial source

Each trial reserves K consecutive paired words of b bits each.
Their indexing is the same bijection used by the compiled
BitWords loader. The method asks precisely that many bits and
can reject a budget before making any request.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine Engine.Independent BlockFlow.Gen BinaryReplay

abbrev Trial (b K : ℕ) := Fin K → Fin (2 ^ b) × Fin (2 ^ b)

abbrev trialBits (b K : ℕ) : ℕ := K * 2 * b

abbrev retryBits (b K t : ℕ) : ℕ := t * trialBits b K

/-- This is the existing machine's one-digit request. -/
def bitDraw : Method Ret (Fin 2) := Method.ask (R := Ret) ()

def trialM (b K : ℕ) : Method Ret (Trial b K) :=
  BitWords.draws K b <$> Coin.table bitDraw (trialBits b K)

def trialsM (b K t : ℕ) : Method Ret (List (Trial b K)) :=
  repeatDraw (trialM b K) t

def guardedTrialsM (budget b K t : ℕ) : Method Ret (Option (List (Trial b K))) :=
  if retryBits b K t ≤ budget then some <$> trialsM b K t else pure none

theorem trialM_within (b K : ℕ) :
    (trialM b K).Within (fun _ => 1) (trialBits b K) := by
  have h : bitDraw.Within (fun _ => 1) 1 := Method.within_ask _ _
  exact (Coin.table_within bitDraw h _).map _ |>.mono (by simp)

theorem trialsM_within (b K t : ℕ) :
    (trialsM b K t).Within (fun _ => 1) (retryBits b K t) :=
  repeatDraw_within _ (trialM_within b K) t

theorem guardedTrialsM_within (budget b K t : ℕ) :
    (guardedTrialsM budget b K t).Within (fun _ => 1) budget := by
  unfold guardedTrialsM
  split
  · exact ((trialsM_within b K t).map some).mono (by assumption)
  · exact Method.within_pure _ _

-- Sketch: The map through any bijection of finite alphabets has
-- one preimage at each point and reciprocal cardinality mass.
theorem uniform_equiv {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) :
    (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := by
  ext x
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro a ha
    simp [Ne.symm (mt e.apply_eq_iff_eq_symm_apply.mp ha)]

theorem trialM_law (b K : ℕ) :
    (trialM b K).interpret (fun _ => PMF.uniformOfFintype (Fin 2)) =
      PMF.uniformOfFintype (Trial b K) := by
  unfold trialM
  rw [Method.interpret_pmf_map]
  have h : bitDraw.interpret (fun _ => PMF.uniformOfFintype (Fin 2)) =
      PMF.uniformOfFintype (Fin 2) := Method.interpret_ask (R := Ret) () _
  rw [Coin.table_uniform _ _ h]
  exact uniform_equiv (BitWords.draws K b)

theorem trialsM_law (b K t : ℕ) :
    (trialsM b K t).interpret (fun _ => PMF.uniformOfFintype (Fin 2)) =
      tapePMF (Law.uniform (Trial b K)) t :=
  repeatDraw_law _ _ (trialM_law b K) t

end BlockFlow.Ipm.Nonlinear.Tape
