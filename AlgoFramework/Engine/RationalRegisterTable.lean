import Engine.RationalRegisterBatch
import Engine.RationalRegistersWidth

/-!
# Lifting a bounded straight-line computation to a shared table

A formula proof gives the input register list and final observation
for one row. The machine performs its own scratch allocation and
uses the same register bank for all rows.
-/

namespace Engine.RationalWords.RegisterBatch

open Registers (Legal Small width partialRegs)
variable {P R B : Type} [Inhabited R] [Inhabited B]
variable {n w : Nat}

def params (cap nt : Nat) (ins : Nat → Registers.Instruction) : Registers.Param :=
  (cap,nt,(List.range nt).map ins)

-- Sketch: Index the allocated output through the shared row theorem.
-- Each row is independent of the previous contents of scratch.
theorem table_exact (nt nr : Nat) (field : P → R → Nat → Words)
    (observe : Registers.Acc → B) (ins : Nat → Registers.Instruction) (x : Env P R)
    (regs : Fin n → List ℚ) (y : Fin n → B)
    (hn : x.2.2.1 = n) (hlegal : Legal (params x.1 nt ins) nr)
    (hc : 2 ^ width w nt ≤ x.1)
    (hsize : ∀ j, (regs j).length = nr) (hfit : ∀ j, Small w (regs j))
    (hload : ∀ j : Fin n, (List.range nr).map (field x.2.1 (header x j.val)) =
      (regs j).map encode)
    (hout : ∀ j, observe (1,(partialRegs (params x.1 nt ins) (regs j) nt).map encode) = y j) :
    (build nt nr field observe ins x).2.2 = List.ofFn y := by
  rw [build_rows,hn]
  apply List.ext_getElem
  · simp
  · intro i _ hi
    let j : Fin n := ⟨i,by simpa using hi⟩
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    have hl : Legal (params x.1 nt ins) (regs j).length := (hsize j).symm ▸ hlegal
    have he := Registers.legal_exact hl (hfit j) hc
    change observe (Registers.output (params x.1 nt ins,
      (1,(List.range nr).map (field x.2.1 (header x j.val))))).2 = y j
    rw [hload, he]
    exact hout j

end Engine.RationalWords.RegisterBatch
