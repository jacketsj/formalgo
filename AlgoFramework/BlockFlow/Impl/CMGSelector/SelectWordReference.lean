import BlockFlow.Impl.CMGSelector.PrefixWordExact
import BlockFlow.Impl.CMGSelector.ThresholdAssembleExact
import BlockFlow.Impl.CMGSelector.Method
import BlockFlow.Spec.RationalLink

/-! # Ordered rational interpretation of the RST selector

The finite scalar method and physical selector use the same
exact weighted sums and squared thresholds. The reference
uses the cons-built order, represented as reversed filters.
This is a mathematical interpretation of the actual rational
method; no source lists are evaluated by the compiler.
-/

namespace BlockFlow.Impl.CMGSelector.SelectWords

open Engine BlockFlow.Spec

open PrefixWords (mass moment center energySum negativeSum)
open ThresholdWords (near far oriented)
open ThresholdAssemble (nearMass massTerm)

variable {n : Nat}

def chosen (d p : Fin n → ℚ) (active : List (Fin n)) : CutLists n :=
  let S := mass d active
  let μ := center d p active
  let Q := energySum d p μ active
  let neg := negativeSum d p μ active
  if Q ≤ 0 then ⟨[],active⟩ else
  let reflect := decide (¬ Q/2 ≤ neg)
  let r := Q/(9*S)
  let t := (9/4)*r
  let q (v : Fin n) := oriented (p v-μ) reflect
  let b := decide (S/2 ≤ nearMass d p μ r reflect active)
  ⟨(active.filter fun v => decide (if b then far t (q v) else 0 < q v)).reverse,
    (active.filter fun v => decide (if b then near r (q v) else q v ≤ 0)).reverse⟩

-- Sketch: The two scalar accumulators add independent
-- contributions in source order.
theorem moment_eval (d p : Fin n → ℚ) (xs : List (Fin n)) (a : ℚ × ℚ) :
    evalRat (xs.foldlM (momentStep d p) a) = some (a.1+mass d xs,a.2+moment d p xs) := by
  induction xs generalizing a with
  | nil => simp [mass,moment]
  | cons v xs ih =>
    rw [List.foldlM_cons,evalRat_bind]
    change (some (a.1+d v,a.2+d v*p v)).bind _ = _
    rw [Option.bind_some,ih]
    simp [mass,moment,add_assoc]

-- Sketch: Each total-energy term is a weighted square,
-- and the negative-energy accumulator includes it only
-- when the centered coordinate is negative.
theorem energy_eval (d p : Fin n → ℚ) (μ : ℚ) (xs : List (Fin n)) (a : ℚ × ℚ) :
    evalRat (xs.foldlM (energyStep d p μ 0) a) = some (a.1+energySum d p μ xs,a.2+negativeSum d p μ xs) := by
  induction xs generalizing a with
  | nil => simp [energySum,negativeSum]
  | cons v xs ih =>
    rw [List.foldlM_cons,evalRat_bind]
    simp only [energyStep,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,evalRat_pure]
    by_cases hv : 0 ≤ p v-μ
    · simp only [decide_eq_true hv,if_true,evalRat_pure,Option.bind_some]
      rw [ih]
      simp [energySum,negativeSum,not_lt_of_ge hv,not_lt_of_ge (sub_nonneg.mp hv),pow_two,add_assoc]
    · simp only [decide_eq_false hv,Bool.false_eq_true,if_false,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,evalRat_pure]
      rw [ih]
      simp [energySum,negativeSum,lt_of_not_ge hv,sub_neg.mp (lt_of_not_ge hv),pow_two,add_assoc]

-- Sketch: The reflected subtraction has the exact oriented
-- rational value, including the unreflected branch.
theorem centered_eval (p : Fin n → ℚ) (μ : ℚ) (reflect : Bool) (v : Fin n) :
    evalRat (centered p μ 0 reflect v) = some (oriented (p v-μ) reflect) := by
  cases reflect <;> simp [centered,oriented,evalRat_bind,evalRat_ask,replyRat]
  change some (0-(p v-μ)) = some (μ-p v)
  congr 1
  ring

-- Sketch: A selected near vertex adds its degree to the
-- scalar accumulator and conses itself to the list. The
-- ordered result is the reversed selected input followed
-- by the original accumulator list.
theorem near_eval (d p : Fin n → ℚ) (μ r : ℚ) (reflect : Bool) (xs : List (Fin n))
    (a : ℚ × List (Fin n)) :
    evalRat (xs.foldlM (nearStep d p μ 0 r reflect) a) =
      some (a.1+nearMass d p μ r reflect xs,(xs.filter fun v => decide (near r (oriented (p v-μ) reflect))).reverse++a.2) := by
  induction xs generalizing a with
  | nil => simp [nearMass]
  | cons v xs ih =>
    rw [List.foldlM_cons,evalRat_bind]
    simp only [nearStep,evalRat_bind,centered_eval,Option.bind_some,evalRat_ask,replyRat]
    by_cases h₁ : 0 ≤ oriented (p v-μ) reflect <;> by_cases h₂ : (oriented (p v-μ) reflect)^2 ≤ r <;>
      simp only [← pow_two,h₁,h₂,decide_true,decide_false,Bool.true_or,Bool.false_or,Bool.false_eq_true,if_true,if_false,
        evalRat_bind,evalRat_ask,replyRat,Option.bind_some,evalRat_pure] <;>
      rw [ih] <;> simp [nearMass,massTerm,near,h₁,h₂,add_assoc,List.reverse_cons,List.append_assoc]

-- Sketch: Each far vertex is selected by the negative sign
-- and squared threshold. The cons traversal reverses that
-- filtered subsequence.
theorem far_eval (p : Fin n → ℚ) (μ t : ℚ) (reflect : Bool) (xs a : List (Fin n)) :
    evalRat (xs.foldlM (farStep p μ 0 t reflect) a) =
      some ((xs.filter fun v => decide (far t (oriented (p v-μ) reflect))).reverse++a) := by
  induction xs generalizing a with
  | nil => simp
  | cons v xs ih =>
    rw [List.foldlM_cons,evalRat_bind]
    simp only [farStep,evalRat_bind,centered_eval,Option.bind_some,evalRat_ask,replyRat]
    by_cases h₁ : 0 ≤ oriented (p v-μ) reflect <;> by_cases h₂ : t ≤ (oriented (p v-μ) reflect)^2 <;>
      simp only [← pow_two,h₁,h₂,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and,
        if_true,if_false,evalRat_pure,Option.bind_some] <;>
      rw [ih] <;> simp [far,h₁,h₂,not_lt_of_ge,lt_of_not_ge,List.reverse_cons,List.append_assoc]

-- Sketch: The sign branch partitions the active list by
-- the exact nonpositive test, consing to the chosen side.
theorem sign_eval (p : Fin n → ℚ) (μ : ℚ) (reflect : Bool) (xs : List (Fin n)) (a : CutLists n) :
    evalRat (xs.foldlM (signStep p μ 0 reflect) a) = some
      ⟨(xs.filter fun v => decide (0 < oriented (p v-μ) reflect)).reverse++a.left,
        (xs.filter fun v => decide (oriented (p v-μ) reflect ≤ 0)).reverse++a.right⟩ := by
  induction xs generalizing a with
  | nil => cases a; simp
  | cons v xs ih =>
    rw [List.foldlM_cons,evalRat_bind]
    simp only [signStep,evalRat_bind,centered_eval,Option.bind_some,evalRat_ask,replyRat]
    by_cases hv : oriented (p v-μ) reflect ≤ 0 <;>
      simp only [hv,decide_true,decide_false,if_true,if_false,evalRat_pure,Option.bind_some] <;>
      rw [ih] <;> simp [hv,not_lt_of_ge,lt_of_not_ge,List.reverse_cons,List.append_assoc]

-- Sketch: Follow the exact scalar method through the two
-- accumulations and comparisons, then the selected ordered
-- threshold or sign traversal.
theorem select_eval (d p : Fin n → ℚ) (active : List (Fin n)) :
    evalRat (select d p active) = some (chosen d p active) := by
  unfold select chosen
  simp only [evalRat_bind,evalRat_ask,replyRat,Option.bind_some,moment_eval,zero_add]
  simp only [center,energy_eval,zero_add,evalRat_bind,evalRat_ask,replyRat,Option.bind_some]
  by_cases hQ : energySum d p (moment d p active / mass d active) active ≤ 0
  · simp [hQ]
  · simp only [hQ,decide_false,Bool.false_eq_true,if_false]
    unfold thresholdPhase
    simp only [evalRat_bind,evalRat_ask,replyRat,Option.bind_some,near_eval,zero_add,List.append_nil]
    have he (a b : ℚ) : (!(decide (a ≤ b))) = decide (¬a ≤ b) := by by_cases h : a ≤ b <;> simp [h]
    simp only [he]
    split <;> simp_all [← bind_pure_comp,evalRat_bind,evalRat_ask,replyRat,evalRat_pure,far_eval,sign_eval]

end BlockFlow.Impl.CMGSelector.SelectWords
