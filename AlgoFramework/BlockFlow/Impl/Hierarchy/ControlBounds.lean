import BlockFlow.Impl.Hierarchy.ControlWords
import BlockFlow.Impl.Level.EnvelopeScheduleBounds
import BlockFlow.Impl.Level.PublicWork

/-! Exact public control data at a represented graph request.
The supplied magnitude cap pays for both the original hierarchy
scheduled powers and the physical fair/replay guards. -/
namespace BlockFlow.Impl.Hierarchy.ControlWords

open Engine Engine.Library MachineKit.Control BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Level BlockFlow.Impl.Fair BlockFlow.Impl.Fair.PairWords

def width (x : Input) := hierarchyWidthPolynomial (B x) (r x) (inputBits x)

structure Adequate (x : Input) : Prop where
  vertices : n x ≤ B x
  edges : m x ≤ B x
  scale : 2^(25*ell x) ≤ C x
  cap : 2^(width x) ≤ C x

def sourceControl (x : Input) : DriverWords.Control :=
  let cs := (levelCountsPlan (n x) (m x) (B x) (r x)).value
  let a := publicCounts (B x) (r x)
  let l := fairInputBits (B x) (r x) (inputBits x)
  (S x,cs.rounds,cs.depth,cmgGrid (B x) (r x) cs.rounds,2^(width x),
    ConstantsWords.encode (rationalConstants cs.rounds cs.depth 1),
      (a.outer,a.residual,a.correction,2^(Trace.fairMassBits l a),
        2^(PairWords.ScheduleFormula.fairWidth l (fairOverlap (B x)) a)))

def source (x : Input) : Output :=
  ((hierarchyStepsPlan (n x) (m x) (B x)).value,2^(25*ell x),sourceControl x)

theorem count_source {x : Input} (h : Adequate x) :
    count x=CountsWords.encode (levelCountsPlan (n x) (m x) (B x) (r x)).value := by
  apply CountsWords.output_source
  have hb := roundRatio_log (B x) (r x) (n x) (m x) h.vertices h.edges
  exact ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide)
    (hb.trans (roundRatioBits_le_hierarchy (B x) (r x) (inputBits x))))).trans h.cap

theorem grid_source {x : Input} (h : Adequate x) :
    GridWords.output (gridInput x)=cmgGrid (B x) (r x) (levelCountsPlan (n x) (m x) (B x) (r x)).value.rounds := by
  unfold gridInput
  rw [count_source h]
  have hT := (Level.publicCounts_le (B x) (r x) (n x) (m x) h.vertices h.edges).1
  have hG : cmgGrid (B x) (r x) (levelCountsPlan (n x) (m x) (B x) (r x)).value.rounds ≤ C x :=
    (GridWords.cap_adequate hT (projectionBits_le_hierarchy (B x) (r x) (inputBits x))).trans h.cap
  change GridWords.output (B x,r x,(levelCountsPlan (n x) (m x) (B x) (r x)).value.rounds,C x)=_
  rw [GridWords.output_source _ _ _ _ hG,cmgGridPlan_value]

theorem label_bits_le (x : Input) : levelCountBound (B x)+1 ≤ width x := by
  have h1 : levelCountBound (B x)+1 ≤ beforeFairBits (B x) (r x) (inputBits x) := by
    unfold beforeFairBits publicConstantBits
    omega
  have h2 : beforeFairBits (B x) (r x) (inputBits x) ≤ publicNodeBits (B x) (r x) (inputBits x) := by
    unfold publicNodeBits fairInputBits
    omega
  exact h1.trans (h2.trans (node_le_hierarchy _ _ _))

theorem label_cap {x : Input} (h : Adequate x) :
    2^(levelCountBound (B x)+1) ≤ C x :=
  (Nat.pow_le_pow_right (by decide) (label_bits_le x)).trans h.cap

theorem vertices_cap {x : Input} (h : Adequate x) : n x ≤ C x := by
  have hb : B x ≤ 2^(Nat.clog 2 (B x+1)) :=
    (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
  have hw : Nat.clog 2 (B x+1) ≤ width x := by
    have hle := label_bits_le x
    unfold levelCountBound logCount at hle
    omega
  exact h.vertices.trans (hb.trans ((Nat.pow_le_pow_right (by decide) hw).trans h.cap))

end BlockFlow.Impl.Hierarchy.ControlWords
