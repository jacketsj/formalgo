import Engine.Chance

/-!
# A block of independent draws as one draw, task G13 (generic)

`K` independent uniform draws from `Fin D` have the same law as one uniform draw of a
function `Fin K → Fin D` (read as the list `List.ofFn g`). This lets a whole trial of the
randomized solver count as a single attempt for the framework's retry laws
(`Process.retry_none`: `t` independent failing attempts have probability `q^t`).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Gen.UniformFun

open Engine.Independent

-- Sketch: induction on K. K = 0: both sides are the indicator of P [] (`Fin 0 → Fin D` has one
-- element; `List.ofFn` of it is []). Step: `Law.probability_succ` splits the first draw with mass
-- 1/D; on the function side use the equivalence `(Fin (K+1) → Fin D) ≃ Fin D × (Fin K → Fin D)`
-- (`Fin.consEquiv` / `Fin.cons`), `List.ofFn_succ`, and the cardinality formula of
-- `Law.uniform_event` (favorable / total, total = D^(K+1)); `Fintype.card_fun`, `Fintype.card_fin`.
/-- `K` uniform draws from `Fin D` = one uniform function `Fin K → Fin D`. -/
theorem event_uniform_fun (D K : ℕ) [NeZero D] (P : List (Fin D) → Prop) [DecidablePred P] :
    (Law.uniform (Fin K → Fin D)).event (fun g => P (List.ofFn g)) =
      (Law.uniform (Fin D)).probability K P := by
  revert P
  induction K with
  | zero =>
    intro P _
    rw [Law.uniform_event, Law.probability_zero]
    by_cases h : P []
    · simp [h, Law.indicator, List.ofFn_zero]
    · simp [h, Law.indicator, List.ofFn_zero]
  | succ K ih =>
    intro P _
    rw [Law.uniform_event, Law.probability_succ]
    let e : (Fin D × (Fin K → Fin D)) ≃ (Fin (K + 1) → Fin D) :=
      Fin.consEquiv (fun _ : Fin (K + 1) => Fin D)
    have hcard : (Finset.univ.filter fun g : Fin (K + 1) → Fin D => P (List.ofFn g)).card =
        ∑ x : Fin D, (Finset.univ.filter fun g : Fin K → Fin D =>
          P (x :: List.ofFn g)).card := by
      have hleft : (Finset.univ.filter fun g : Fin (K + 1) → Fin D => P (List.ofFn g)).card =
          ∑ g : Fin (K + 1) → Fin D, (if P (List.ofFn g) then (1 : ℕ) else 0) := by
        rw [Finset.card_filter]
      rw [hleft]
      calc
        ∑ g : Fin (K + 1) → Fin D, (if P (List.ofFn g) then (1 : ℕ) else 0)
            = ∑ z : Fin D × (Fin K → Fin D),
                (if P (List.ofFn (e z)) then (1 : ℕ) else 0) := by
              rw [← Equiv.sum_comp e]
        _ = ∑ x : Fin D, ∑ g : Fin K → Fin D, (if P (x :: List.ofFn g) then (1 : ℕ) else 0) := by
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl
              intro x _
              apply Finset.sum_congr rfl
              intro g _
              congr 1
              simp [e]
        _ = ∑ x : Fin D, (Finset.univ.filter fun g : Fin K → Fin D =>
              P (x :: List.ofFn g)).card := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.card_filter]
    have hcardD : (Fintype.card (Fin D) : ℚ) = (D : ℚ) := by simp
    have hcardFun : (Fintype.card (Fin K → Fin D) : ℚ) = (D : ℚ) ^ K := by
      simp
    have hcardFun' : (Fintype.card (Fin (K + 1) → Fin D) : ℚ) = (D : ℚ) ^ (K + 1) := by
      simp [pow_succ]
    have hsum : ((Finset.univ.filter fun g : Fin (K + 1) → Fin D => P (List.ofFn g)).card : ℚ) =
        ∑ x : Fin D, ((Finset.univ.filter fun g : Fin K → Fin D =>
          P (x :: List.ofFn g)).card : ℚ) := by
      exact_mod_cast hcard
    have hDne : (D : ℚ) ≠ 0 := by
      exact_mod_cast (NeZero.ne D)
    rw [hcardFun']
    simp only [Law.uniform_mass, hcardD]
    rw [hsum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    have hx := ih (fun xs => P (x :: xs))
    rw [Law.uniform_event, hcardFun] at hx
    rw [← hx]
    rw [pow_succ]
    field_simp [hDne]

end BlockFlow.Gen.UniformFun
