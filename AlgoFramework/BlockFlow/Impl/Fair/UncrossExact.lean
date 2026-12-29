import BlockFlow.Impl.Fair.UncrossPlan
import BlockFlow.Impl.Fair.ResidualScanExact

/-! # Exact choice of intersection or union after a cut reply -/

namespace BlockFlow.Impl.Fair.UncrossWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open SweepWords (marks)

variable {n m d l D w W : ℕ} (G : Digraph n m) (u : BoxData ℚ m) (S X : Vector Bool n)

def input (W : Nat) : Input := (ResidualScan.input G u S W,marks X)

theorem size_eq : size (input G u S X W) = n := by simp [size,input,ResidualScan.input,marks]

theorem low_eq :
    (List.range n).map (low (input G u S X W)) = marks (intersect S X) := by
  apply List.ext_getElem
  · simp [marks]
  · intro i hi hj
    have hi' : i < n := by simpa using hi
    simp [low,input,ResidualScan.input,marks,Coordinates.read,intersect,hi']
    cases S[i] <;> cases X[i] <;> decide

theorem high_eq :
    (List.range n).map (high (input G u S X W)) = marks (unite S X) := by
  apply List.ext_getElem
  · simp [marks]
  · intro i hi hj
    have hi' : i < n := by simpa using hi
    simp [high,input,ResidualScan.input,marks,Coordinates.read,unite,hi']
    cases S[i] <;> cases X[i] <;> decide

theorem prepare_eq :
    prepare (input G u S X W) = (ResidualScan.input G u (intersect S X) W,marks (unite S X)) := by
  rw [prepare,size_eq,low_eq,high_eq]
  rfl

def answer :=
  let I := intersect S X
  let U := unite S X
  if ResidualScan.value G u I ≤ ResidualScan.value G u U then I else U

theorem source :
    evalRat (uncrossM G u S X) = some (answer G u S X) := by
  simp only [uncrossM,evalRat_bind,ResidualScan.source,Option.bind_some,
    evalRat_ask,replyRat,decide_eq_true_eq]
  rfl

theorem choose_eq (p : ResidualScan.Input) (a b : ℚ) (m : Mask) :
    choose ((p,1,encode b),encode a,m) = if a ≤ b then m else p.2.2.2 := by
  have he : smaller ((p,1,encode b),encode a,m) ↔ a ≤ b := by
    have h := le_encode a b
    simpa [le,FixedGrid.le,smaller] using (Bool.eq_iff_iff.mp h)
  simp [choose,he]

-- Sketch: The first scan returns the edge array unchanged. Replace
-- only its mask for the second scan and compare the two represented sums.
theorem output_eq (hu : Trace.Box D w u) (hd : GridSize d D) (hm : m ≤ 2^l)
    (hw : d + (l+w) + 1 ≤ W) :
    output (input G u S X W) = marks (answer G u S X) := by
  have h := fun Y => ResidualScan.exact_output G u Y hu hd hm hw
  have hr : middle (input G u S X W) =
      (ResidualScan.input G u (unite S X) W,
       encode (ResidualScan.value G u (intersect S X)),marks (intersect S X)) := by
    simp only [middle,prepare_eq,h]
    rfl
  simp only [output,hr,h,choose_eq,answer,apply_ite marks]
  rfl

theorem price :
    work (input G u S X W) = 6*n + 2*m*(24*(W+1)+75) + 20 := by
  rw [work,size_eq]
  simp only [input,ResidualScan.price]
  ring

end BlockFlow.Impl.Fair.UncrossWords
