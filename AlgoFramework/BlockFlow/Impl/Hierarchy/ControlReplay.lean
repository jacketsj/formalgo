import BlockFlow.Impl.Hierarchy.ControlBounds
import BlockFlow.Impl.Hierarchy.DriverNodeReplay

/-! # Control hypotheses for the hierarchy

The graph power cap covers the full unsigned affine label
at every public depth. Refreshing constants for the prefix
changes neither the depth nor this reserve.
-/
namespace BlockFlow.Impl.Hierarchy.ControlWords

open Engine BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.CMGGame

theorem depth_bits_le (b a q : Nat) : depthBound b a ≤ hierarchyWidthPolynomial b a q := by
  have h1 : depthBound b a ≤ beforeFairBits b a q := by
    unfold beforeFairBits publicConstantBits
    omega
  have h2 : beforeFairBits b a q ≤ publicNodeBits b a q := by
    unfold publicNodeBits fairInputBits
    omega
  exact h1.trans (h2.trans (node_le_hierarchy b a q))

theorem depth_cap {x : Input} (h : Adequate x) :
    2^(levelCountsPlan (n x) (m x) (B x) (r x)).value.depth ≤ 2^(width x) := by
  have hd : (levelCountsPlan (n x) (m x) (B x) (r x)).value.depth ≤ width x :=
    (Level.publicCounts_le (B x) (r x) (n x) (m x) h.vertices h.edges).2.trans
      (depth_bits_le (B x) (r x) (inputBits x))
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hd

private theorem agrees_tuple {n m B r D F H C : Nat} (G : Digraph n m) (a : Fin m → ℚ)
    (T : Nat) (v : ConstantsWords.Output) (p : Nat × Nat × Nat × Nat × Nat)
    {raw : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive raw)
    (hd : 2^(levelCountsPlan n m B r).value.depth ≤ H) (hc : H ≤ C) :
    let z : DriverWords.Control := (D,T,(levelCountsPlan n m B r).value.depth,F,H,v,p)
    DriverWords.NodeAgrees G a B r z raw C →
      DriverWords.Agrees G a B r z (WordController.output raw) C := by
  intro z ha
  exact DriverWords.agrees_of_node G a B r z hn rfl hd hc ha

theorem refresh_eq (x : Input) (L : Nat) :
    let cs := (levelCountsPlan (n x) (m x) (B x) (r x)).value
    DriverWords.refresh (sourceControl x) L =
      DriverWords.changeConstants (sourceControl x)
        (ConstantsWords.encode (rationalConstants cs.rounds cs.depth L)) := by
  unfold DriverWords.refresh
  rw [ConstantsWords.output_source]
  rfl

theorem agrees {x : Input} (h : Adequate x)
    (G : Digraph (n x) (m x)) (a : Fin (m x) → ℚ)
    {raw : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive raw)
    (ha : DriverWords.NodeAgrees G a (B x) (r x) (sourceControl x) raw (C x)) :
    DriverWords.Agrees G a (B x) (r x) (sourceControl x) (WordController.output raw) (C x) :=
  agrees_tuple G a _ _ _ hn (depth_cap h) h.cap ha

end BlockFlow.Impl.Hierarchy.ControlWords
