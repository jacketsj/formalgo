import BlockFlow.Impl.CMGSelector.EnergyWords
import Engine.RationalRegisterTableTrace

/-! Exact centered-energy contribution rows, including the
negative-energy branch from the sign of the centered word.
The guarded circuit consumes the same actual intermediate
operands as the represented energy scan. -/

namespace BlockFlow.Impl.CMGSelector.EnergyWords

open Engine Engine.RationalWords

variable {n : Nat}

def source (C : Nat) (d p : Fin n → ℚ) (μ : ℚ) (active : List (Fin n)) : Input :=
  (C,(List.ofFn (encode ∘ d),List.ofFn (encode ∘ p),encode μ),active.length,active.map Fin.val)

def values (d p : Fin n → ℚ) (μ : ℚ) (active : List (Fin n)) : List (ℚ × ℚ) :=
  active.map (fun v => (d v*(p v-μ)^2,if p v-μ < 0 then d v*(p v-μ)^2 else 0))

-- Sketch: Exact rational comparison against zero reduces to
-- the comparison of the two signed numerator parts, because
-- the canonical zero and the source denominator are positive.
theorem negative_encode (q : ℚ) : (encode q).1.1 < (encode q).1.2 ↔ q < 0 := by
  have h := le_encode 0 q
  change le (zero,encode q) = decide (0 ≤ q) at h
  unfold le Engine.FixedGrid.le Engine.FixedGrid.scale zero at h
  simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul] at h
  have hh : (encode q).1.2 ≤ (encode q).1.1 ↔ 0 ≤ q := by
    have he := congrArg (· = true) h
    simpa [decide_eq_true_eq] using he
  exact (lt_iff_not_ge.trans (not_congr hh)).trans not_le

-- Sketch: The actual tape performs subtraction, squaring
-- and one weighted product, with the verified width bound at
-- each intermediate. The observation uses the exact sign.
theorem rows_exact (C : Nat) (d p : Fin n → ℚ) (μ : ℚ) (active : List (Fin n))
    (hd : ∀ v ∈ active, Guard.within C (encode (d v)))
    (hp : ∀ v ∈ active, Guard.within C (encode (p v)))
    (hμ : Guard.within C (encode μ))
    (hq : ∀ v ∈ active, Guard.within C (encode (p v-μ)))
    (hs : ∀ v ∈ active, Guard.within C (encode ((p v-μ)^2)))
    (he : ∀ v ∈ active, Guard.within C (encode (d v*(p v-μ)^2))) :
    (build (source C d p μ active)).2.2 = (values d p μ active).map (fun a => (1,encode a.1,encode a.2)) := by
  let regs (i : Fin active.length) : List ℚ := [d (active.get i),p (active.get i),μ,0,0,0]
  let y (i : Fin active.length) : PairSum.Row :=
    (1,encode (d (active.get i)*(p (active.get i)-μ)^2),
      encode (if p (active.get i)-μ < 0 then d (active.get i)*(p (active.get i)-μ)^2 else 0))
  have hlist : List.ofFn y = (values d p μ active).map (fun a => (1,encode a.1,encode a.2)) := by
    apply List.ext_getElem
    · simp [values]
    · intro i hi hj
      simp [y,values]
  rw [← hlist]
  apply RegisterBatch.table_exact_steps 3 6 field observe instruction (source C d p μ active) regs y rfl
    (by intro i; rfl)
  · intro i j hj
    have hv := List.get_mem active i
    interval_cases j <;> constructor <;> simp [Registers.instruction,RegisterBatch.params,source,instruction,
      Registers.partialRegs,Registers.ratStep,regs,Coordinates.read,Registers.operation,List.range_succ,
      ← pow_two] <;> first | exact hd _ hv | exact hp _ hv | exact hμ | exact hq _ hv | exact hs _ hv | exact he _ hv
  · intro i
    have hi : i.val < (active.map Fin.val).length := by simpa using i.isLt
    have h := (active.get i).isLt
    simp [field,source,RegisterBatch.header,Coordinates.read,List.getElem?_eq_getElem hi,
      h,List.range_succ,regs,Function.comp_apply,zero,encode,MachineKit.Signed.domain_encode,
      MachineKit.Signed.pos,MachineKit.Signed.neg]
  · intro i
    simp [observe,Registers.partialRegs,Registers.ratStep,Registers.instruction,RegisterBatch.params,
      source,instruction,regs,y,Registers.operation,Coordinates.read,List.range_succ,← pow_two,negative_encode]
    split <;> rfl

end BlockFlow.Impl.CMGSelector.EnergyWords
