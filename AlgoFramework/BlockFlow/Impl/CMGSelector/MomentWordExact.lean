import BlockFlow.Impl.CMGSelector.MomentWords
import Engine.RationalRegisterTableTrace

/-! Exact contribution rows of the first-moment word circuit.
The common cap only needs to cover the actual input weights,
projections, and their products. -/

namespace BlockFlow.Impl.CMGSelector.MomentWords

open Engine Engine.RationalWords

variable {n : Nat}

def source (C : Nat) (d p : Fin n → ℚ) (active : List (Fin n)) : Input :=
  (C,(List.ofFn (encode ∘ d),List.ofFn (encode ∘ p)),active.length,active.map Fin.val)

def values (d p : Fin n → ℚ) (active : List (Fin n)) : List (ℚ × ℚ) :=
  active.map (fun v => (d v,d v*p v))

-- Sketch: At every active position the scratch register fields
-- contain the two represented source operands and zero. The
-- single multiplication preserves the first operand and computes
-- the exact second contribution.
theorem rows_exact (C : Nat) (d p : Fin n → ℚ) (active : List (Fin n))
    (hd : ∀ v ∈ active, Guard.within C (encode (d v)))
    (hp : ∀ v ∈ active, Guard.within C (encode (p v)))
    (hm : ∀ v ∈ active, Guard.within C (encode (d v*p v))) :
    (build (source C d p active)).2.2 = (values d p active).map (fun a => (1,encode a.1,encode a.2)) := by
  let regs (i : Fin active.length) : List ℚ := [d (active.get i),p (active.get i),0]
  let y (i : Fin active.length) : PairSum.Row := (1,encode (d (active.get i)),encode (d (active.get i)*p (active.get i)))
  have he : List.ofFn y = (values d p active).map (fun a => (1,encode a.1,encode a.2)) := by
    apply List.ext_getElem
    · simp [values]
    · intro i hi hj
      simp [y,values]
  rw [← he]
  apply RegisterBatch.table_exact_steps 1 3 field observe instruction (source C d p active) regs y rfl
    (by intro i; rfl)
  · intro i j hj
    obtain rfl : j = 0 := by omega
    have hv := List.get_mem active i
    constructor <;> simp [Registers.instruction,RegisterBatch.params,source,instruction,
      Registers.partialRegs,regs,Coordinates.read,Registers.operation] <;> first | exact hd _ hv | exact hp _ hv | exact hm _ hv
  · intro i
    have hi : i.val < (active.map Fin.val).length := by simpa using i.isLt
    have h := (active.get i).isLt
    simp [field,source,RegisterBatch.header,Coordinates.read,List.getElem?_eq_getElem hi,
      h,List.range_succ,regs,Function.comp_apply,zero,encode]
    rfl
  · intro i
    simp [observe,Registers.partialRegs,Registers.ratStep,Registers.instruction,RegisterBatch.params,
      source,instruction,regs,y,Registers.operation,Coordinates.read,List.range_succ]

end BlockFlow.Impl.CMGSelector.MomentWords
