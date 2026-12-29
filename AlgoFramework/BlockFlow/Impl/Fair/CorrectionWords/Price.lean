import BlockFlow.Impl.Fair.CorrectionWords.Exact

/-! # Correction prices from the original sparse tables

The all-false mask is fixed, so the extended volume is independent
of the current demand. The two guards use separate caps. The
endpoint cap comes from the public denominator and magnitude.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

open MachineKit.Control
variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

namespace Data

variable (p : Data n m L) (a : Point n m)

def copies := 7*(2*n+m+2*L+p.rows.vertexSize+p.rows.edgeSize)+38

theorem copy_price : ClonePlan.work (p.input a).1 = p.copies := by
  have hv := SegmentSums.payload (Buckets.row p.rows.vertices)
  have he := SegmentSums.payload (Buckets.row p.rows.edges)
  rw [DynamicRoute.vertex_count] at hv
  rw [DynamicRoute.edge_count] at he
  simp only [input,ProgressWords.raw,ProgressWords.input,CMGPrep.EndpointCells.graphEdges,
    SweepWords.marks,Solve.segments,ClonePlan.work_prod,ClonePlan.work_list,ClonePlan.work_nat,
    List.length_ofFn,List.length_map,Vector.length_toList,hv,he,copies]
  ring

def unitFee (w : ℕ) := 24*(w+1)+75

def prepareCap := 1+(m+1+(2*m+3)+1+(m*unitFee p.W+3)+1)+1+p.copies+1+(m+1+(2*m+3))+1

theorem prepare_price : pricePrep (p.input a) = p.prepareCap := by
  simp only [pricePrep,p.copy_price]
  simp only [Broadcast.work,Broadcast.size,Broadcast.start,
    Broadcast.arrange,ZipFold.work,ScatterFold.work,ZipFold.size,scaleRequest,input,config,
    List.length_ofFn,BalanceWords.guard_work,prepareCap,unitFee]

def updateCap :=
  let t := unitFee p.W
  let u := unitFee (gridWidth p.D (m*(2*2^p.B)))
  2+(3*(m+n)+2*m*u+n*t+18)+1+(m*t+3)+1+(t+1)

theorem update_le : cost (p.input a) ≤ p.updateCap := by
  simp only [cost,p.mask_length,p.edge_length]
  simp only [input,config,BalanceWords.guard_work,
    updateCap,unitFee]
  have := BalanceWords.guard_work p.W
  omega

def volume :=
  let b := p.rows.extend p.G (mask n)
  m+n+(L+1)+Buckets.size b.members+b.vertexSize+1

def routeCap :=
  let b := p.rows.extend p.G (mask n)
  DynamicRoute.rebuild p.G p.rows (mask n) +
    (400*(p.W+1)*(p.volume+b.edgeSize)+1200*(p.k+1)*(p.W+1)*p.volume)

def stepCap := p.prepareCap+p.routeCap+(1+max (p.updateCap+1) 1)

end Data

theorem Room.step_price (h : Room p a D d w l j) (v : Valid p l r) :
    work (p.input a) ≤ p.stepCap := by
  have hr : DynamicRoute.work (p.request a) ≤ MachineKit.Control.total DynamicRoute.work (p.request a) :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have ht : DynamicRoute.work (p.request a) ≤ p.routeCap :=
    hr.trans (DynamicRoute.time_le _ _ _ _ _ _ _ _ _ _ _ (h.solver v))
  rw [work,h.ready_eq v,p.prepare_price,Data.stepCap]
  exact Nat.add_le_add (Nat.add_le_add_left ht _)
    (Nat.add_le_add_left (max_le_max (Nat.add_le_add_right (p.update_le a) _) le_rfl) _)

end BlockFlow.Impl.Fair.CorrectionWords
