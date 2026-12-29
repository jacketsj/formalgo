import BlockFlow.Ipm.Nonlinear.Words.Runtime.Guarantee
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockMass
import BlockFlow.Ipm.Nonlinear.Words.Runtime.CacheDelta
import BlockFlow.Ipm.Nonlinear.Words.Update.Word

/-! # Exercise one sparse transaction through the packed capped loop

The fixtures supply the response coordinates and corrected price.
The heap descent, weighted cache correction, scatter, norm and
stopping guards run on their ordinary integer records. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.Examples
open Engine Engine.FixedGrid Engine.FixedGrid.Storage BlockFlow.Ipm.Nonlinear.Cap.Stored

set_option synthInstance.maxSize 4096

private def layout : Layout :=
  ⟨2,4,131072,0,7,([(0,1,0,0,1)],[0],[0,4])⟩

private def start (m : ℕ) : Mutable :=
  Reset.reset (m,[32*m],2,4,[200*(64+32*m),12800*m,6400])

private def step (us : List Update.Entry) (d : Parts) (after : ℕ) : Handlers :=
  handlers (64,(1,0),[((0,0),4)]) 8 fun z _ =>
    let old := (Storage.read z.1.2.1 0).2
    let cache := changeBlockCache old d 4 (8*us.length) after
    let col := Updates.columnUpdate 0 8 (1,0) (0,0) 4 cache
    let mass := BlockMass.mass (8,us.map fun u => (u.2,(0,0)))
    (us,[col],mass)

private def single := step [(0,(2,0))] (8,0) 10
private def pair := step [(1,(0,4)),(0,(2,0))] (0,4) 22

private def draw (j : Fin 16) : Draw 16 := (j,0)

private def result (m : ℕ) (f : Handlers) (xs : List (Draw 16)) (b : ℕ) :=
  (f.packedRun 1 1 xs layout (start m) b).map fun z => (z.1,Storage.read z.2 1)

-- Singleton with coefficient 4/8. The two-coordinate case splits
-- the same incidence evenly and emits the members in reverse order.
theorem single_write : result 1 single [draw 2] 1 =
    some (([(2,0)],[((1,0),((8,0),40))],3),45600) := by decide

theorem coupled_write : result 2 pair [draw 3] 1 =
    some (([(2,0),(0,4)],[((1,0),((0,4),88))],7),74400) := by decide

-- The conditional draw selects the same block. At the exact stopping
-- threshold the next draw must leave the arrays and heap unchanged.
theorem conditional_then_stopped : result 2 pair [draw 6,draw 3] 1 = result 2 pair [draw 3] 1 := by decide

theorem reject_unfunded : result 2 pair [draw 3] 0 = none := by decide
theorem idle_without_fuel : result 2 pair [draw 15] 0 = result 2 pair [] 0 := by decide

#print axioms Funded.guarantee
#print axioms Installed.sound
#print axioms Installed.almost
#machine_check BlockFlow.Ipm.Nonlinear.Words.Update.word
#machine_check Engine.FixedGrid.Storage.CappedSelect.word
#machine_check Reset.word
#machine_check Check.word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.Examples
