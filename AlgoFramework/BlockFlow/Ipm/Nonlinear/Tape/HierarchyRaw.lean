import BlockFlow.Ipm.Nonlinear.Tape.Hierarchy
import BlockFlow.Ipm.Nonlinear.Raw.Refinement

/-! # Uniform reference-hierarchy bit allowance on every ready state

The hierarchy parameters at a ready state obey the same public
size, round and level-count envelopes used in the cut-quality
theorem. This supplies one bit allowance independent of the
current numerical point or preceding tape replies.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine BlockFlow.Gen BinaryReplay BlockFlow.Approx.Level Driver Loop Saddle PriceRep Raw

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

noncomputable def sampleM {s : IpmState I} (h : Ready d s) : Method Ret (Cuts I) :=
  hierarchyM (scaledParams (splitGraph I.G) (h.range.envelope d.data.two_le d.size) (a+1))

theorem sampleM_law {s : IpmState I} (h : Ready d s) :
    (sampleM d a h).interpret BinaryReplay.fair = Raw.sample d a h :=
  hierarchyM_law _

/-- The reference CMG queries full global sign vectors at each
visited parent. The allowance therefore contains two vertex
factors, in addition to the public depth and round counts. -/
noncomputable def hierarchyBudget : ℕ :=
  levelCountBound (cutSize d.R) *
    (depthBound (cutSize d.R) (gameExponent (a+1)) *
      ((I.n+I.m) * roundBound (cutSize d.R) (gameExponent (a+1))) * (I.n+I.m))

theorem sampleM_within {s : IpmState I} (h : Ready d s) :
    (sampleM d a h).Within (fun _ => 1) (hierarchyBudget d a) := by
  let e := h.range.envelope d.data.two_le d.size
  let p := scaledParams (splitGraph I.G) e (a+1)
  let B := cutSize d.R
  let r := gameExponent (a+1)
  have hT : p.T ≤ roundBound B r := p.T_le_roundBound B r e.vertices e.edges le_rfl rfl
  have hdepth : p.depth ≤ depthBound B r := p.depth_le_depthBound B r e.vertices e.edges le_rfl rfl
  have hlevels : p.levels ≤ levelCountBound B := p.levelBudget_le B e.vertices e.edges le_rfl
  have hb := hierarchyM_within p
  apply hb.mono
  unfold levelBits hierarchyBudget
  change (p.levels-1) * (p.depth * ((I.n+I.m)*p.T) * (I.n+I.m)) ≤ _
  gcongr
  exact (Nat.sub_le _ _).trans hlevels

end BlockFlow.Ipm.Nonlinear.Tape
