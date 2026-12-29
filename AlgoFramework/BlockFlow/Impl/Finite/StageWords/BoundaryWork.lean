import BlockFlow.Impl.Finite.StageWords.BoundaryCorrect

/-! Uniform physical completed-stage work on the actual source
cursor. All structural arrays have the original declared sizes.
The only radix factor is the oriented incidence key width,
and the exact binary recovery has the public denominator depth. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Boundary
open Engine Engine.Library Engine.FixedGrid

variable (P : BlockFlow.MaxFlow.Input)

private theorem local_exit_work_formula (x : Input) :
    PhysicalExit.work (exitInput x)=2*ArcRowsWords.work x.1.1.1+17*n x+18*m x+
      10*x.1.1.2.2.2.2.1.length+3*x.1.1.2.2.2.1.length+3*n x+4*x.1.1.2.2.1.length+
      (100*ell x)*(6*x.1.1.2.2.2.1.length+5*n x+13*m x+30)+3*originalEdges x+83 := by
  rw [PhysicalExit.work_formula]
  unfold exitInput PhysicalExit.graph PhysicalExit.upper PhysicalExit.lower PhysicalExit.balancePrices
    PhysicalExit.demand PhysicalExit.bits PhysicalExit.originalEdges
  simp only [balanceSlice,List.length_map,List.length_range,n,m]

-- Sketch: The explicit clone visits the original endpoint,
-- grid-data, primal, price and both penalty arrays. Every
-- remaining component is a constant-size scalar frame.
theorem source_clone_work (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) :
    ClonePlan.work (sourceInput P b S c)=14*P.n+77*P.redEdges+68 := by
  unfold sourceInput sourceEnv encodeCursor encodePoint encodeStage
  simp only [ClonePlan.work_prod,ClonePlan.work_nat,ClonePlan.work_list,ArcRowsWords.sourceInput,
    NaturalIncidence.Endpoint.finiteInput,List.length_ofFn]
  ring

-- Sketch: Every existing source array has its declared
-- original dimension. Substitute the complete physical exit
-- shape allowance and all fixed frame/transition work.
theorem source_work_formula (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) :
    work (sourceInput P b S c)=2*ArcRowsWords.work (ArcRowsWords.sourceInput b.data.graph)+
      44*P.n+126*P.redEdges+100*b.ell*(19*P.redEdges+5*P.n+30)+3*P.m+193 := by
  unfold work
  rw [source_clone_work,local_exit_work_formula]
  unfold sourceInput sourceEnv m n ell originalEdges Double.prices Penalty.work Penalty.flowInput
    Penalty.slackInput encodeCursor encodePoint encodeStage
  simp only [List.length_ofFn,Prod.fst,Prod.snd]
  rw [show (ArcRowsWords.sourceInput b.data.graph).1=P.n from rfl,
    show (ArcRowsWords.sourceInput b.data.graph).2.1=P.redEdges from rfl]
  ring

private theorem radix_digits (n m W : ℕ) (hn : n≤2^W) (hm : m≤2^W) :
    (n*(2*m+1)+2*m).log2+1≤2*W+4 := by
  have hB : 1≤2^W := Nat.one_le_pow _ _ (by decide)
  have hb : n*(2*m+1)+2*m≤(2^W)*(2*2^W+1)+2*2^W := by gcongr
  have hp : (2^W)*(2*2^W+1)+2*2^W≤2^(2*W+3) := by
    rw [show 2*W+3=W+W+3 by omega,pow_add,pow_add]
    nlinarith
  have hs : n*(2*m+1)+2*m < 2^(2*W+4) := by
    rw [show 2*W+4=(2*W+3)+1 by omega,pow_succ]
    have hb' := Nat.pow_pos (n:=2*W+3) (by decide : 0 < (2:ℕ))
    omega
  by_cases h : n*(2*m+1)+2*m=0
  · simp [h]
  · have := (Nat.log2_lt h).mpr hs
    omega

/-- Uniform near-linear actual physical boundary-region work
at the public dimension width. The polynomial accounting
includes all copies, slices, quotient arrays, sparse routing,
certificate testing, and the possible complete binary recovery. -/
-- Sketch: The original dimensions fit B=2^ell. Bound the
-- oriented incidence key width by two dimension words plus
-- a fixed allowance, then apply the exact source work formula.
theorem source_work_le (b : P.Setup) (S : ℕ) (c : P.FiniteCursor)
    (hn : P.n≤2^b.ell) (hm : P.redEdges≤2^b.ell) :
    work (sourceInput P b S c)≤4000*(b.ell+1)*(P.n+P.redEdges+1) := by
  rw [source_work_formula]
  have hd := radix_digits P.n P.redEdges b.ell hn hm
  have hc : ArcRowsWords.work (ArcRowsWords.sourceInput b.data.graph)≤
      (2*b.ell+4)*(10*P.redEdges+18)+32*P.redEdges+2*P.n+40 := by
    unfold ArcRowsWords.work ArcRowsWords.sourceInput NaturalIncidence.Endpoint.finiteInput
    change ((P.n*(2*P.redEdges+1)+2*P.redEdges).log2+1)*(5*(2*P.redEdges)+18)+
      3*(2*P.redEdges)+11+10*(2*P.redEdges)+2*P.n+24+6*P.redEdges+5≤_
    have hr := Nat.mul_le_mul_right (5*(2*P.redEdges)+18) hd
    rw [show 5*(2*P.redEdges)=10*P.redEdges by ring] at hr ⊢
    omega
  have hOrig : P.m≤P.redEdges := by unfold BlockFlow.MaxFlow.Input.redEdges; omega
  calc
    _ ≤ 2*((2*b.ell+4)*(10*P.redEdges+18)+32*P.redEdges+2*P.n+40)+44*P.n+
      126*P.redEdges+100*b.ell*(19*P.redEdges+5*P.n+30)+3*P.redEdges+193 := by gcongr
    _ ≤ _ := by nlinarith

end BlockFlow.Impl.Finite.Outer.StageWords.Boundary
