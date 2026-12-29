import Engine.RationalRegisterTable

/-! A row circuit can use the at-operation width proof supplied
by its application. The shared register table then gives exact
row results without widening each source operand by a generic
worst-case circuit depth factor. -/

namespace Engine.RationalWords.RegisterBatch

open Registers (StepFits partialRegs)
variable {P R B : Type} [Inhabited R] [Inhabited B]
variable {n : Nat}

-- Sketch: Every scratch bank is completely loaded from one
-- represented row. The exact instruction-prefix trace gives
-- the same observed result regardless of earlier rows.
theorem table_exact_steps (nt nr : Nat) (field : P → R → Nat → Words)
    (observe : Registers.Acc → B) (ins : Nat → Registers.Instruction) (x : Env P R)
    (regs : Fin n → List ℚ) (y : Fin n → B)
    (hn : x.2.2.1 = n) (hsize : ∀ j, (regs j).length = nr)
    (hfit : ∀ j i, i < nt → StepFits (params x.1 nt ins) (partialRegs (params x.1 nt ins) (regs j) i) i)
    (hload : ∀ j : Fin n, (List.range nr).map (field x.2.1 (header x j.val)) = (regs j).map encode)
    (hout : ∀ j, observe (1,(partialRegs (params x.1 nt ins) (regs j) nt).map encode) = y j) :
    (build nt nr field observe ins x).2.2 = List.ofFn y := by
  rw [build_rows,hn]
  apply List.ext_getElem
  · simp
  · intro i _ hi
    let j : Fin n := ⟨i,by simpa using hi⟩
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    have he := Registers.output_exact (params x.1 nt ins) (regs j) (hfit j)
    change observe (Registers.output (params x.1 nt ins,
      (1,(List.range nr).map (field x.2.1 (header x j.val))))).2 = y j
    rw [hload,he]
    exact hout j

end Engine.RationalWords.RegisterBatch
