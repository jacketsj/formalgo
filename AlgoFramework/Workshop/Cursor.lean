import Bench.Depth
import Engine.Simulation

open CompilerLab

namespace Workshop.Cursor

variable {V : Type} [DecidableEq V] [Fintype V]

theorem run_eq (adj : V → List V) (r : V)
    (symm : ∀ x y, y ∈ adj x → x ∈ adj y) :
    (CursorDFS.run adj r).result.dfs = (DFSTrial.run adj r).result := by
  let sim : Engine.LoopSimulation CursorDFS.active CursorDFS.step CursorDFS.rank
      DFSTrial.active (DFSTrial.step adj) DFSTrial.rank
      (fun s => s.dfs) (CursorDFS.Good adj r) := {
    active_eq := by intros; rfl
    progress := by
      intro s hs ha
      have h := CursorDFS.progress adj r symm s hs ha
      exact ⟨h.1, h.2.1, h.2.2.2⟩
    model_decreases := by
      intro s hs ha
      exact (DFSTrial.advance adj r symm s.dfs hs.1 ha).2.1
  }
  exact sim.result _ _ _ (CursorDFS.initial_good adj r) (Nat.le_refl _) (Nat.le_refl _)

end Workshop.Cursor
