import BlockFlow.Impl.Fair.HierarchySchedule
import Engine.Library.CeilLogAlgorithm
import MachineKit.QuoteInvariantProgram

/-! Physical public fair counts. Two charged binary logarithms
are separated by fixed-degree scalar arithmetic on the retained
envelopes. There is no dependence on the capacity table or a
particular numerical callback. -/
namespace BlockFlow.Impl.Fair.PairWords.Counts

open Engine Engine.Library MachineKit.Control
open BlockFlow.Approx.Level BlockFlow.Impl.Fair

abbrev Input := Nat × Nat
abbrev Prepared := Nat × Nat × Nat
abbrev Envelope := Nat × Nat × Nat × Nat
abbrev Output := Nat × Nat × Nat

def encode (a : FairCounts) : Output := (a.outer,a.residual,a.correction)
def prepare (x : Input) : Prepared := (x.1,x.2,Nat.clog 2 (x.1+1)+1)
def preparePlan : Algorithm prepare :=
  ((ceilLogAlgorithm.first Input).prepare (fun x : Input => (x.1+1,x))).map
    (fun z => (z.2.1,z.2.2,z.1+1))

/-- The source expressions share the same explicit intermediates.
Only the inverse error, quality and ratio are needed subsequently. -/
def envelopes (z : Prepared) : Envelope :=
  let B := z.1
  let r := z.2.1
  let L := z.2.2
  let T := 829440*(r+8)*(L*L)
  let D := 36*T*L
  let K := 4*T+1
  let invPhi := 208*(D+1)*T
  let invEps := 18*(T*T)
  let invGamma := 2*invEps*invPhi
  let auxβ := 2*T+2*D*K+2
  let α := max 1 (D*(6*T*invPhi))
  let β := max 1 (2*D*K)
  let Q := 16*((1+3*L)*(1+3*L))*α*β
  let q := 1+(3+2*auxβ)*(Q+1)*invGamma
  let ratio := 48*((B+1)*(B+1)*(B+1))*invEps*invGamma
  (L,invEps,q,ratio)

def finish (z : Nat × Envelope) : Output :=
  let N := 4*z.1+1
  let L := z.2.1
  let invη := 24*N*z.2.2.2.1*z.2.2.1
  let a := 36*invη
  let b := 72*z.2.2.2.1
  (N,8*L*(a*a),8*L*(b*b))

def compute (x : Input) := envelopes (prepare x)
def finishInput (z : Envelope) := (Nat.clog 2 z.2.2.2,z)
def output (x : Input) : Output := finish (finishInput (compute x))
def finishPlan : Algorithm (fun z : Envelope => finish (finishInput z)) :=
  ((ceilLogAlgorithm.first Envelope).prepare (fun z : Envelope => (z.2.2.2,z))).map finish
set_option maxHeartbeats 2000000 in
-- Elaborate the composed fixed arithmetic without reducing the count products.
def plan : Algorithm output :=
  ((preparePlan.map envelopes).thenDo finishPlan).congr (fun _ => rfl)

theorem compute_eq (B r : Nat) :
    compute (B,r)=(logCount B,invEpsBound B r,auxQualityBound B r,auxIterationRatio B r) := by
  have h := countEnvelopesPlan_value B r
  let erase : CountEnvelopes → Envelope :=
    fun a => (a.logs,a.invEps,a.quality,a.iterationRatio)
  rw [show compute (B,r)=erase (countEnvelopesPlan B r (logCount B)).value by
    simp only [compute,prepare,logCount,envelopes,erase,countEnvelopesPlan,
      Charged.pay_value,pow_succ,pow_zero,one_mul]]
  exact congrArg erase h

theorem output_source (B r : Nat) : output (B,r)=encode (hierarchyCountsPlan B r).value := by
  rw [hierarchyCountsPlan_value]
  unfold output
  rw [compute_eq]
  simp only [finish,finishInput,encode,publicCounts,fairCallsBound,auxIterationBound,
    residualMWUBound,invFairAccuracyBound,correctionMWUBound,pow_two]

def work (x : Input) : Nat := 440+40*(x.1+1).log2+40*(x.2+8).log2

theorem logBound (a : Nat) : Nat.clog 2 a ≤ a.log2+1 := by
  by_cases h : 1<a
  · rw [← clogTwo_eq_log2_pred h]
    have hh := Nat.log_mono_right (b := 2) (Nat.sub_le a 1)
    rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two] at hh
    omega
  · rw [Nat.clog_of_right_le_one (by omega) 2]
    omega

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  rcases x with ⟨B,r⟩
  change 1+ceilLogAlgorithm.cost (B+1)+1+1+
    (1+ceilLogAlgorithm.cost (compute (B,r)).2.2.2+1) ≤ _
  rw [compute_eq]
  dsimp only
  have h1 := ceilLogAlgorithm_cost (B+1)
  have h2 := ceilLogAlgorithm_cost (auxIterationRatio B r)
  have h3 := auxIterationBound_polylog B r
  unfold auxIterationBound logCount at h3
  have h4 := Nat.log_le_clog 2 (auxIterationRatio B r)
  rw [← Nat.log2_eq_log_two] at h4
  have h5 := logBound (B+1)
  have h6 := logBound (r+8)
  unfold work
  dsimp only
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost
instance : Growth work := by unfold work; infer_instance
noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 3000000 in
-- The fixed envelope is a scalar straight-line expression with shared intermediates.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.PairWords.Counts
