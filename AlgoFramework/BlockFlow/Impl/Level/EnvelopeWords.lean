import BlockFlow.Impl.Level.RationalConcreteEnvelope
import BlockFlow.Impl.Fair.PairWords.Counts
import BlockFlow.Impl.Fair.PairWords.ScheduleFormula
import Engine.WordMetric
import MachineKit.QuoteInvariantProgram

/-! The public hierarchy width exponents use the same arithmetic
as the mathematical envelope. Shared fair counts and the size
logarithm are computed once and retained while forming the
before-fair and post-fair bounds. Forming their larger powers
requires a supplied magnitude cap. -/
namespace BlockFlow.Impl.Level.EnvelopeWords

open Engine Engine.Library Engine.RationalWords MachineKit.Control
open Formalgo Formalgo.Lib.IR BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Fair BlockFlow.Impl.Fair.PairWords

abbrev Input := Nat × Nat × Nat
abbrev Prep := Counts.Prepared × Nat
abbrev Stage := Counts.Output × Prep

def preparation (x : Input) : Prep := (Counts.prepare (x.1,x.2.1),x.2.2)
def preparationPlan : Algorithm preparation :=
  (Counts.preparePlan.first Nat).prepare (fun x : Input => ((x.1,x.2.1),x.2.2))

def counted (z : Prep) : Stage :=
  (Counts.finish (Counts.finishInput (Counts.envelopes z.1)),z)
def countedPlan : Algorithm counted :=
  (Counts.finishPlan.first Prep).prepare (fun z : Prep => (Counts.envelopes z.1,z))

abbrev Base := Counts.Output × Nat × Nat × Nat × Nat × Nat × Nat
def prepareWidths (z : Stage) : Base :=
  let c := z.1
  let r := z.2.1.2.1
  let L := z.2.1.2.2
  let q := z.2.2
  let T := 829440*(r+8)*(L*L)
  let depth := 36*T*L
  let levels := 1+3*L
  let overlap := levels+2
  let before := q+10000000*(T+depth+levels+13)+(6+3*(T+1)+(r+5)*L)+
    T+c.2.1+c.2.2+L+4
  (c,L,T,depth,overlap,before,20*before)

/-- Counts, logCount, round bound, depth bound, overlap,
before-fair bits, fair input bits, fair mass bits, trace query bits,
physical fair query bits, fair output grid bits, node bits,
whole hierarchy bits. -/
abbrev Output := Base × Nat × Nat × Nat × Nat × Nat × Nat

def counts (z : Output) := z.1.1
def logs (z : Output) := z.1.2.1
def rounds (z : Output) := z.1.2.2.1
def depth (z : Output) := z.1.2.2.2.1
def overlap (z : Output) := z.1.2.2.2.2.1
def before (z : Output) := z.1.2.2.2.2.2.1
def fairInput (z : Output) := z.1.2.2.2.2.2.2
def fairMass (z : Output) := z.2.1
def fairTrace (z : Output) := z.2.2.1
def fairGuard (z : Output) := z.2.2.2.1
def fairOut (z : Output) := z.2.2.2.2.1
def node (z : Output) := z.2.2.2.2.2.1
def hierarchy (z : Output) := z.2.2.2.2.2.2

def finish (z : Base) : Output :=
  let c := z.1
  let b := z.2.2.2.2.2.2
  let r := z.2.2.2.2.1
  let M := 128*((b+1)*(b+1))*(c.1+1)
  let W := 4*M+6+Trace.routeBits M b M M r c.2.1+Trace.routeBits M b M M r c.2.2
  let P := 4*M+6+Registers.width (M+M+1) 4+
    ScheduleFormula.routingWidth (M+1) b M M r c.2.1+ScheduleFormula.routingWidth M b M M r c.2.2
  let out := b+(1+b)*c.1+(b+5)+(1+b)*b+(4*b+26)
  let node := b+W+out+M
  (z,M,W,P,out,node,4000000*node*(z.2.2.1+1))

def output (x : Input) : Output :=
  finish (prepareWidths (counted (preparation x)))

set_option maxHeartbeats 2000000 in
-- Elaborate the retained shared arithmetic stages as independent actions.
def plan : Algorithm output :=
  (((preparationPlan.thenDo countedPlan).map prepareWidths).map finish).congr (fun _ => rfl)

def work (x : Input) := Counts.work (x.1,x.2.1)+4

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h := Counts.plan_cost (x.1,x.2.1)
  change Counts.preparePlan.cost (x.1,x.2.1)+1+
    Counts.finishPlan.cost (Counts.envelopes (Counts.prepare (x.1,x.2.1))) ≤ _ at h
  change 1+Counts.preparePlan.cost (x.1,x.2.1)+
    (1+Counts.finishPlan.cost (Counts.envelopes (Counts.prepare (x.1,x.2.1))))+1+1 ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost
instance : Growth work := by unfold work Counts.work; infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _
set_option maxHeartbeats 4000000 in
-- The count and width products compose fixed arithmetic blocks.
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

def source (B r q : Nat) : Output :=
  let a := publicCounts B r
  ((Counts.encode a,logCount B,roundBound B r,depthBound B r,fairOverlap B,
    beforeFairBits B r q,fairInputBits B r q),
    Trace.fairMassBits (fairInputBits B r q) a,publicFairBits B r q,
    ScheduleFormula.fairWidth (fairInputBits B r q) (fairOverlap B) a,
    publicFairOutputBits B r q,publicNodeBits B r q,hierarchyWidthPolynomial B r q)

theorem counted_source (B r q : Nat) :
    counted (preparation (B,r,q))=(Counts.encode (publicCounts B r),
      (B,r,logCount B),q) := by
  have h := Counts.output_source B r
  rw [hierarchyCountsPlan_value] at h
  change (Counts.output (B,r),(B,r,logCount B),q)=_
  rw [h]

theorem widths_source (B r q : Nat) :
    prepareWidths (Counts.encode (publicCounts B r),(B,r,logCount B),q) =
      (Counts.encode (publicCounts B r),logCount B,roundBound B r,depthBound B r,fairOverlap B,
        beforeFairBits B r q,fairInputBits B r q) := by
  simp only [prepareWidths,Counts.encode,publicCounts,roundBound,depthBound,fairOverlap,
    levelCountBound,beforeFairBits,publicConstantBits,gridWidthPolynomial,fairInputBits,pow_two]

theorem output_source (B r q : Nat) : output (B,r,q)=source B r q := by
  unfold output
  rw [counted_source,widths_source]
  simp only [finish,source,Counts.encode,Trace.fairMassBits,publicFairBits,Trace.fairBits,
    ScheduleFormula.fairWidth,publicFairOutputBits,publicNodeBits,hierarchyWidthPolynomial,pow_two]

theorem physical_le_hierarchy (B r q : Nat) :
    ScheduleFormula.fairWidth (fairInputBits B r q) (fairOverlap B) (publicCounts B r) ≤
      hierarchyWidthPolynomial B r q := by
  have h := ScheduleFormula.width_le_trace (fairInputBits B r q) (fairOverlap B) (publicCounts B r)
  change _ ≤ 512*publicFairBits B r q at h
  have h' : publicFairBits B r q ≤ publicNodeBits B r q := by unfold publicNodeBits; omega
  have ht : 1 ≤ roundBound B r+1 := by omega
  have hn := Nat.mul_le_mul_left (4000000*publicNodeBits B r q) ht
  rw [Nat.mul_one] at hn
  unfold hierarchyWidthPolynomial
  omega

theorem source_total_le (B r q : Nat) :
    total work (B,r,q) ≤ 448+40*logCount B+40*Nat.clog 2 (r+8) := by
  have h1 := Nat.log_le_clog 2 (B+1)
  have h2 := Nat.log_le_clog 2 (r+8)
  rw [← Nat.log2_eq_log_two] at h1 h2
  change 440+40*(B+1).log2+40*(r+8).log2+4+3+1 ≤ _
  unfold logCount
  omega

theorem source_metric_le {B r q w : Nat} (hB : B ≤ 2^w) (hr : r ≤ 2^w) (hq : q ≤ 2^w) :
    inputMetric ((B,r,q) : Input) ≤ 2^(w+2) := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show w ≤ w+2 by omega)
  apply WordMetric.metric_le
  · exact WordMetric.prod (WordMetric.nat (hB.trans h))
      (WordMetric.prod (WordMetric.nat (hr.trans h)) (WordMetric.nat (hq.trans h)))
  · change 3 ≤ _
    rw [pow_add]
    have : 1 ≤ 2^w := Nat.pow_pos (by decide)
    omega

end BlockFlow.Impl.Level.EnvelopeWords
