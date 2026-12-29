import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.TapeWindow
import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.GraphPrice

/-! # One graph call inside the outer adaptive tape -/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Services BlockFlow.Impl.Sampling
open BlockFlow.Ipm.Driver PriceRep BlockFlow.Impl.Level
open BlockFlow.MaxFlow.WordFlow.Installed

-- Sketch: use adequate at the public width. Apply quantized_replay
-- to the bounded window, then run_count and run_window for the cursor.
theorem window_replay {I : BlockInstance} (d : Problem I) (a : ℕ)
    (X : I.Coord → ℝ) (hX : InRange I d.R X) (xs : List ℕ) (i : ℕ) :
    let N := Tape.Installed.installedHierarchyBudget d a
    let ws := BinaryReplay.window xs i N
    ∃ (f : Family (I.n+I.m)) (j : ℕ), j ≤ N ∧
      graph (graphInput (splitGraph I.G) (numerators d X) (cutSize d.R) (a+1)
        (scaleBits d.R) (width (scaleBits d.R) (a+1)) ws 0) = (1,DriverWords.familyWords f,j) ∧
      BinaryReplay.run xs ((approximationSource d a).draw X hX) i =
        (Tape.Installed.familyCuts (some f),i+j) := by
  let N := Tape.Installed.installedHierarchyBudget d a
  let ws := BinaryReplay.window xs i N
  let e := hX.envelope d.data.two_le d.size
  have ha := adequate (scaleBits d.R) (a+1) e.vertices e.edges
  obtain ⟨f,j,hgraph,hr⟩ := quantized_replay d a X hX
    (width (scaleBits d.R) (a+1)) ws 0 ha
  have hw := approximationDraw_within d a X hX
  have hc := BinaryReplay.run_count ws (approximationDraw d a X) 0 N hw
  rw [hr] at hc
  refine ⟨f,j,by omega,hgraph,?_⟩
  change BinaryReplay.run xs (approximationDraw d a X) i = _
  rw [BinaryReplay.run_window (approximationDraw d a X) xs i N hw]
  change ((BinaryReplay.run ws (approximationDraw d a X) 0).1,
    i+(BinaryReplay.run ws (approximationDraw d a X) 0).2) = _
  rw [hr]

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy
