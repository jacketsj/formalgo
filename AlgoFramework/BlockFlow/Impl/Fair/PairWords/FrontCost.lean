import BlockFlow.Impl.Fair.PairWords.FrontExact
import BlockFlow.Impl.Fair.PairWords.FrontCode
import BlockFlow.Impl.Fair.ForestWords.MaximumCost
import BlockFlow.Impl.Fair.IterationMetric

/-! Complete physical front-end accounting at represented source
inputs. The iteration's actual metered charge is bounded by its
existing live-step contract. The forest is paid at the retained
original graph and capacity table, including its one fresh negated
key table. Public input decoding has its exact sparse code length. -/
namespace BlockFlow.Impl.Fair.PairWords.Front
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Impl.Fair
open BlockFlow.Impl.Fair.ForestWords MachineKit.Control Formalgo Formalgo.Lib.IR
open CMGPrep.EndpointCells WeightLoop
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n₀ m₀ L D d w l r b v : Nat} (x : Euler.Input n₀ m₀)
variable (p : StepWords.Data n₀ m₀ L) (e q' : ℚ) (N₀ : Nat)
local notation "I" => sourceInput x p e q' N₀
local notation "a₀" => initialData (V := ℚ) (m := m₀) p.s 0

def inputLength : Nat := 5*m₀+4*L+p.rows.vertexSize+p.rows.edgeSize+23

theorem sourceWords_length : (words I).length=inputLength p := by
  have hn (i : Nat) : (words i).length=1 := rfl
  have hq (x : ℚ) : (words (encode x)).length=3 := rfl
  simp only [sourceInput,RoutingWords.pairLength,ProgressWords.raw,graphWords_length,
    WeightLoop.Solve.segments_length,DynamicRoute.vertex_count,DynamicRoute.edge_count,hq,hn,inputLength]
  rw [WordMetric.listLength _ (k := 3) (fun _ => rfl)]
  simp
  omega

theorem prepareWork_source : prepareWork I ≤ 400*(n₀+m₀+1)*(p.W+1) := by
  unfold prepareWork
  rw [paramInput_source]
  change 3*(24*((max 1 (2^p.W)).log2+1)+71)+6+3*n₀+3*m₀+10 ≤ _
  rw [max_eq_right (Nat.pow_pos (by decide)),Nat.log2_two_pow]
  nlinarith

private theorem front_budget (n m W l t : Nat) :
    400*(n+m+1)*(W+1)+(t+1)+(500*(n+m+1)*(W+l+1)+m+2)+2 ≤
      t+1000*(n+m+1)*(W+l+1) := by
  nlinarith

set_option maxHeartbeats 2000000 in
-- Work uses the exact intermediate represented iteration state.
/-- The bounded physical front is charged by the same step
allowance plus a near-linear parameter and maximum-forest budget. -/
theorem work_source_le (hp : p.graph=storedGraph x) (ht : p.theta=e/4)
    (he : p.eta=e/((24*(N₀:ℚ))*q')) (hε : RatWidth b e) (hq : RatWidth b q')
    (hN : N₀ ≤ 2^v) (hB : 2*b+v+6 ≤ p.B)
    (hroom : IterationWords.Room p a₀ D d w l N₀) (hv : StepWords.Valid p l r) :
    work I ≤ N₀*(p.stepCap+3)+1000*(n₀+m₀+1)*(p.W+l+1) := by
  have hW : p.B ≤ p.W := by have := hv.space; omega
  have hprep := prepared_source x p e q' N₀ hp ht he hε hq hN hB hW
  obtain ⟨a,_,ha⟩ := IterationWords.output_exact hroom hv
  let y := IterationWords.output (IterationWords.input p a₀ N₀)
  have hf := forestInput_source x p hp (y,encode e,encode q') a ha
  have hi := IterationWords.cost hroom hv
  have hm := Maximum.source_total_le (W := p.W) x p.base hv.vertices hv.edges
  have hmax : Maximum.retainedWork (Maximum.sourceInput x p.base p.W) ≤
      500*(n₀+m₀+1)*(p.W+l+1)+m₀+2 := by
    unfold Maximum.retainedWork total at *
    have hlen : (Maximum.sourceInput x p.base p.W).2.1.length=m₀ := by
      simp [Maximum.sourceInput]
    rw [hlen]
    omega
  have hparam := prepareWork_source x p e q' N₀
  unfold work
  rw [hprep]
  change prepareWork I+IterationWords.work (IterationWords.input p a₀ N₀)+
    Maximum.retainedWork (forestInput (y,encode e,encode q'))+2 ≤ _
  rw [hf]
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hparam hi) hmax) 2).trans
    (front_budget n₀ m₀ p.W l (N₀*(p.stepCap+3)))

theorem total_source_le (hp : p.graph=storedGraph x) (ht : p.theta=e/4)
    (he : p.eta=e/((24*(N₀:ℚ))*q')) (hε : RatWidth b e) (hq : RatWidth b q')
    (hN : N₀ ≤ 2^v) (hB : 2*b+v+6 ≤ p.B)
    (hroom : IterationWords.Room p a₀ D d w l N₀) (hv : StepWords.Valid p l r) :
    total work I ≤ N₀*(p.stepCap+3)+1000*(n₀+m₀+1)*(p.W+l+1)+inputLength p+1 := by
  unfold total
  rw [sourceWords_length]
  exact Nat.add_le_add_right (Nat.add_le_add_right (work_source_le x p e q' N₀ hp ht he
    hε hq hN hB hroom hv) _) 1

set_option maxHeartbeats 3000000 in
-- The fixed raw representation has nested scalar and table fields.
/-- Actual source input metric at the common public bit width,
including both original sparse tables and the two retained parameters. -/
theorem source_metric_le (hε : RatWidth b e) (hq : RatWidth b q')
    (hN : N₀ ≤ 2^v) (hB : 2*b+v+6 ≤ p.B)
    (hroom : IterationWords.Room p a₀ D d w l N₀) (hv : StepWords.Valid p l r)
    (hL : L ≤ 2^p.W) (hvertices : p.rows.vertexSize ≤ 2^p.W) (hedges : p.rows.edgeSize ≤ 2^p.W) :
    inputMetric I ≤ 2^(p.W+6) := by
  have hs := hv.solver
  simp only [RoutingWords.wordBits,Trace.responseBits] at hs
  have ht : p.B+1+Trace.errBits l p.B+1 ≤ p.W := by omega
  have hg := BalanceWords.endpoint_width
    (hv.grid.mul (show GridSize 1 2 by constructor <;> decide)) hv.edges ht
  unfold Trace.errBits at ht
  have hl : 2^l ≤ 2^p.W := Nat.pow_le_pow_right (by decide) (by omega)
  have hn := hv.vertices.trans hl
  have hm := hv.edges.trans hl
  have hb : b ≤ p.W := by have := hv.space; omega
  have hV : v ≤ p.W := by have := hv.space; omega
  have hJ := hN.trans (Nat.pow_le_pow_right (by decide) hV)
  have hD : p.D*2 ≤ 2^p.W :=
    (hv.grid.mul (show GridSize 1 2 by constructor <;> decide)).2.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hbase (i : Fin m₀) : WordMetric.Fits (2^p.W) (encode (p.base i)) := by
    have hden := hroom.denominator
    have hmag := hroom.magnitude
    exact WordMetric.ratio (width_fits (((hroom.capacity i).width hroom.grid).mono
      (by have := hv.space; omega : d+w+1 ≤ p.W))) le_rfl
  have hp : WordMetric.Fits (2^p.W) I := by
    unfold sourceInput
    refine WordMetric.prod (graphWords_fits x hn hm) (WordMetric.prod ?_
      (WordMetric.prod (WordMetric.ofFn hm hbase) (WordMetric.prod ?_ ?_)))
    · exact DynamicRoute.tables_fit p.graph p.rows (a₀).cut hn hm hL hvertices hedges
    · exact WordMetric.prod (WordMetric.nat (p.s.isLt.le.trans hn))
        (WordMetric.prod (WordMetric.nat (p.t.isLt.le.trans hn))
          (WordMetric.prod (WordMetric.ratio (width_fits (hε.mono hb)) le_rfl)
            (WordMetric.prod (WordMetric.ratio (width_fits (hq.mono hb)) le_rfl)
              (WordMetric.nat hJ))))
    · exact WordMetric.prod (WordMetric.nat (hv.rounds.trans hl))
        (WordMetric.prod (WordMetric.nat le_rfl)
          (WordMetric.prod (WordMetric.nat (Nat.pow_le_pow_right (by decide) hg)) (WordMetric.nat hD)))
  apply WordMetric.metric_le
  · exact fun i hi => (hp i hi).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [sourceWords_length,inputLength,pow_add]
    have h1 : 1 ≤ 2^p.W := Nat.pow_pos (by decide)
    omega

end BlockFlow.Impl.Fair.PairWords.Front
