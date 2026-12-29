import Engine.Library.CappedNatPower
import Engine.Library.CappedGridPower
import BlockFlow.Impl.Fair.FinalizeWords.Scalar
import BlockFlow.Impl.Fair.GridWidth
import MachineKit.Retain

/-! Physical generation of the finite fair-call common grids.
Repeated-squaring powers, shared products and dyadic balancing caps
are constructed from actual scalar words. Every retained power is
clipped at the common magnitude cap, including on malformed inputs. -/
namespace BlockFlow.Impl.Fair.PairWords.Caps
open Engine Engine.Library Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.Fair

/-- Edges, epsilon, input denominator, magnitude cap 2^B,
arithmetic cap 2^W, outer count, outer routing rounds, correction rounds. -/
abbrev Input := Nat × Words × Nat × Nat × Nat × Nat × Nat × Nat
abbrev Runtime := Nat × Nat × Nat × Nat
abbrev Output := Runtime × Runtime × Nat

def m (x : Input) := x.1
def ε (x : Input) := x.2.1
def E (x : Input) := x.2.2.1
def Bcap (x : Input) := x.2.2.2.1
def C (x : Input) := x.2.2.2.2.1
def N (x : Input) := x.2.2.2.2.2.1
def k (x : Input) := x.2.2.2.2.2.2.1
def K (x : Input) := x.2.2.2.2.2.2.2

def factor (k : Nat) := 2*max 1 k
def depth (x : Input) := Nat.clog 2 (m x)
def outerPower (x : Input) := CappedNatPower.output (factor (k x),N x,C x)
def D (x : Input) := min (C x) (E x*outerPower x)
def D2 (x : Input) := min (C x) (2*D x)
def corrPower (x : Input) := CappedNatPower.output (factor (K x),depth x,C x)
def F (x : Input) := min (C x) (D x*((ε x).2*24)*corrPower x)
def mass (x : Input) := m x*(2*Bcap x)
def outerBal (x : Input) := CappedGridPower.output (D2 x,mass x,C x)
def corrBal (x : Input) := CappedGridPower.output (F x,mass x,C x)
def finalDenom (x : Input) := min (C x) (F x*(FinalizeWords.shrink (C x,ε x)).2.2)

def output (x : Input) : Output :=
  ((k x,C x,outerBal x,D2 x),(K x,corrBal x,F x,depth x),finalDenom x)

abbrev DepthFrame := Input × Nat
abbrev OuterFrame := DepthFrame × Nat
abbrev Grids := Input × Nat × Nat × Nat

def depthStage (x : Input) : DepthFrame := (x,depth x)
def depthPlan : Algorithm depthStage :=
  ((ceilLogAlgorithm.first Input).prepare (fun x : Input => (m x,x))).map Prod.swap

def outerStage (z : DepthFrame) : OuterFrame := (z,D z.1)
def outerPlan : Algorithm outerStage :=
  ((CappedNatPower.plan.first DepthFrame).prepare
    (fun z : DepthFrame => ((factor (k z.1),N z.1,C z.1),z))).map
      (fun z => (z.2,min (C z.2.1) (E z.2.1*z.1)))

def correctionStage (z : OuterFrame) : Grids :=
  let x := z.1.1
  (x,z.1.2,min (C x) (2*z.2),
    min (C x) (z.2*((ε x).2*24)*CappedNatPower.output (factor (K x),z.1.2,C x)))
def correctionPlan : Algorithm correctionStage :=
  ((CappedNatPower.plan.first OuterFrame).prepare
    (fun z : OuterFrame => ((factor (K z.1.1),z.1.2,C z.1.1),z))).map
      (fun z => let x := z.2.1.1
        (x,z.2.1.2,min (C x) (2*z.2.2),min (C x) (z.2.2*((ε x).2*24)*z.1)))

def grids (x : Input) : Grids := (x,depth x,D2 x,F x)
def gridsPlan : Algorithm grids := (depthPlan.thenDo outerPlan).thenDo correctionPlan

abbrev OuterCap := Grids × Nat
abbrev BothCaps := OuterCap × Nat

def balance1 (z : Grids) : OuterCap :=
  (z,CappedGridPower.output (z.2.2.1,mass z.1,C z.1))
def balance1Plan : Algorithm balance1 :=
  ((CappedGridPower.plan.first Grids).prepare
    (fun z : Grids => ((z.2.2.1,mass z.1,C z.1),z))).map Prod.swap
def balance2 (z : OuterCap) : BothCaps :=
  (z,CappedGridPower.output (z.1.2.2.2,mass z.1.1,C z.1.1))
def balance2Plan : Algorithm balance2 :=
  ((CappedGridPower.plan.first OuterCap).prepare
    (fun z : OuterCap => ((z.1.2.2.2,mass z.1.1,C z.1.1),z))).map Prod.swap

def finish (z : BothCaps × FinalizeWords.Field) : Output :=
  let x := z.1.1.1.1
  let g := z.1.1.1
  ((k x,C x,z.1.1.2,g.2.2.1),(K x,z.1.2,g.2.2.2,g.2.1),
    min (C x) (g.2.2.2*z.2.2.2))
def complete (z : BothCaps) : Output :=
  finish (z,FinalizeWords.shrink (C z.1.1.1,ε z.1.1.1))
def completePlan : Algorithm complete :=
  ((FinalizeWords.shrinkPlan.first BothCaps).prepare
    (fun z : BothCaps => ((C z.1.1.1,ε z.1.1.1),z))).map (fun z => finish (z.2,z.1))

def plan : Algorithm output :=
  (((gridsPlan.thenDo balance1Plan).thenDo balance2Plan).thenDo completePlan).congr (fun _ => rfl)

def work (x : Input) : Nat :=
  4*(m x).log2+2*(N x).log2+8*(C x).log2+4*(mass x).log2+
    3*FinalizeWords.fee (C x)+100

private theorem depthLog_le (x : Input) : (depth x).log2  ≤  (m x).log2+1 := by
  apply (Nat.log2_le_self _).trans
  unfold depth
  by_cases hm : m x ≤ 1
  · rw [Nat.clog_of_right_le_one hm 2]
    omega
  · rw [← clogTwo_eq_log2_pred (n := m x) (by omega)]
    have h := Nat.log_mono_right (b := 2) (Nat.sub_le (m x) 1)
    rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at h
    omega

theorem plan_cost (x : Input) : plan.cost x  ≤  work x := by
  have hd := ceilLogAlgorithm_cost (m x)
  have hp := depthLog_le x
  have hD : D2 x ≤ C x := min_le_left _ _
  have hF : F x ≤ C x := min_le_left _ _
  have hld := Nat.log_mono_right (b := 2) hD
  have hlf := Nat.log_mono_right (b := 2) hF
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hld hlf
  have h1 := CappedGridPower.plan_cost (D2 x,mass x,C x)
  have h2 := CappedGridPower.plan_cost (F x,mass x,C x)
  change CappedGridPower.plan.cost (D2 x,mass x,C x) ≤
    2*(D2 x).log2+2*(mass x).log2+2*(C x).log2+21 at h1
  change CappedGridPower.plan.cost (F x,mass x,C x) ≤
    2*(F x).log2+2*(mass x).log2+2*(C x).log2+21 at h2
  change ((1+ceilLogAlgorithm.cost (m x)+1)+(1+CappedNatPower.work (factor (k x),N x,C x)+1)+
      (1+CappedNatPower.work (factor (K x),depth x,C x)+1))+
    (1+CappedGridPower.plan.cost (D2 x,mass x,C x)+1)+
    (1+CappedGridPower.plan.cost (F x,mass x,C x)+1)+
    (1+FinalizeWords.shrinkPlan.cost (C x,ε x)+1) ≤ _
  rw [FinalizeWords.shrink_price]
  unfold work CappedNatPower.work
  dsimp only
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

instance : Growth work := by
  unfold work FinalizeWords.fee Guard.work Guard.cap mass m N C Bcap
  simp only
  infer_instance

noncomputable def depthTree : InvariantProgram depthPlan.kernel := .infer _
noncomputable def outerTree : InvariantProgram outerPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain CappedNatPower.code CappedNatPower.tree DepthFrame)) (.infer _)
noncomputable def correctionTree : InvariantProgram correctionPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain CappedNatPower.code CappedNatPower.tree OuterFrame)) (.infer _)
noncomputable def balance1Tree : InvariantProgram balance1Plan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain CappedGridPower.code CappedGridPower.tree Grids)) (.infer _)
noncomputable def balance2Tree : InvariantProgram balance2Plan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain CappedGridPower.code CappedGridPower.tree OuterCap)) (.infer _)
noncomputable def completeTree : InvariantProgram completePlan.kernel :=
  .thenDo (.thenDo (.infer _) (FinalizeWords.shrinkTree.first BothCaps)) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.thenDo depthTree outerTree) correctionTree)
    balance1Tree) balance2Tree) completeTree

set_option maxHeartbeats 4000000 in
-- Reuse the checked clipped power and rational scalar operations.
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.PairWords.Caps
