import BlockFlow.Impl.Level.CountsWork
import Engine.Library.CappedNatPower
import Engine.Library.CeilLogAlgorithm
import MachineKit.Retain
import Engine.WordMetric

/-! Word-level public level schedule. The only nonconstant-degree
power in the source is the public risk factor; repeated squaring
clips it at the supplied magnitude cap. The exact ratio is recovered
when that cap covers the source ratio, including zero dimensions. -/
namespace BlockFlow.Impl.Level.CountsWords

open Engine Engine.Library MachineKit.Control
open Formalgo Formalgo.Lib.IR BlockFlow.Approx.Level

abbrev Input := Nat × Nat × Nat × Nat × Nat
abbrev Output := Nat × Nat

def n (x : Input) := x.1
def m (x : Input) := x.2.1
def B (x : Input) := x.2.2.1
def r (x : Input) := x.2.2.2.1
def C (x : Input) := x.2.2.2.2
def powerInput (x : Input) : CappedNatPower.Input := (B x+1,r x+1,C x)
def risk (x : Input) := CappedNatPower.output (powerInput x)
def rawRatio (x : Input) (p : Nat) := 4*(n x*n x)*m x*((n x+1)*(n x+1))*p
def ratio (x : Input) := min (C x) (rawRatio x (risk x))
def depthRatioWord (x : Input) := 2*n x*m x*(B x+1)
def withRisk (x : Input) : Nat × Nat × Nat :=
  (n x+1,ratio x,depthRatioWord x)

def riskPlan : Algorithm withRisk :=
  ((CappedNatPower.plan.first Input).prepare (fun x : Input => (powerInput x,x))).map
    (fun z => (n z.2+1,min (C z.2) (rawRatio z.2 z.1),depthRatioWord z.2))

abbrev LogInput := Nat × Nat × Nat
def log1 (x : LogInput) : LogInput := (Nat.clog 2 x.1,x.2.1,x.2.2)
def log2step (x : LogInput) : LogInput := (x.1,Nat.clog 2 x.2.1,x.2.2)
def log3 (x : LogInput) : LogInput := (x.1,x.2.1,Nat.clog 2 x.2.2)
def log1Plan : Algorithm log1 := ceilLogAlgorithm.first (Nat × Nat)
def log2Plan : Algorithm log2step :=
  ((ceilLogAlgorithm.first (Nat × Nat)).prepare (fun x : LogInput => (x.2.1,x.1,x.2.2))).map
    (fun z => (z.2.1,z.1,z.2.2))
def log3Plan : Algorithm log3 := (ceilLogAlgorithm.second Nat).second Nat

def finish (x : LogInput) : Output :=
  let T := max 3 (138240*(2*(3*x.1+3))*x.2.1)
  (T,12*T*x.2.2)

def output (x : Input) : Output := finish (log3 (log2step (log1 (withRisk x))))
def plan : Algorithm output :=
  ((((riskPlan.thenDo log1Plan).thenDo log2Plan).thenDo log3Plan).map finish).congr
    (fun _ => rfl)

def work (x : Input) :=
  2*((r x+1).log2+(n x+1).log2+(C x).log2+(depthRatioWord x).log2)+40

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h1 := ceilLogAlgorithm_cost (n x+1)
  have h2 := ceilLogAlgorithm_cost (ratio x)
  have h3 := ceilLogAlgorithm_cost (depthRatioWord x)
  have h4 : (ratio x).log2 ≤ (C x).log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (min_le_left _ _)
  change (1+CappedNatPower.work (powerInput x)+1)+ceilLogAlgorithm.cost (n x+1)+
    (1+ceilLogAlgorithm.cost (ratio x)+1)+ceilLogAlgorithm.cost (depthRatioWord x)+1 ≤ _
  unfold work CappedNatPower.work powerInput
  dsimp only
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost
instance : Growth work := by
  unfold work depthRatioWord n m B r C
  infer_instance

noncomputable def riskTree : InvariantProgram riskPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.retain CappedNatPower.code CappedNatPower.tree Input)) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo riskTree (.infer _)) (.infer _)) (.infer _)) (.infer _)
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

def encode (s : LevelCounts) : Output := (s.rounds,s.depth)

theorem ratio_source (n m B r C : Nat) (h : roundRatio n m B r ≤ C) :
    ratio (n,m,B,r,C)=roundRatio n m B r := by
  change min C (4*(n*n)*m*((n+1)*(n+1))*min C ((B+1)^(r+1)))=_
  rw [CappedNatPower.clip_mul_right,← pow_two,← pow_two]
  exact min_eq_right h

theorem output_source (n m B r C : Nat) (h : roundRatio n m B r ≤ C) :
    output (n,m,B,r,C)=encode (levelCountsPlan n m B r).value := by
  have hr := ratio_source n m B r C h
  unfold output log1 log2step log3 withRisk
  dsimp only
  rw [hr]
  simp only [finish,depthRatioWord,CountsWords.n,CountsWords.m,CountsWords.B,
    levelCountsPlan,ceilLogPlan_value,(riskPowerPlan_spec _ _).1,encode,roundRatio,depthRatio]

theorem cap_adequate {n m B r W : Nat} (hn : n ≤ B) (hm : m ≤ B)
    (hW : 2+Nat.clog 2 (B+1)*(r+6) ≤ W) :
    roundRatio n m B r ≤ 2^W :=
  (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) ((roundRatio_log B r n m hn hm).trans hW))

theorem source_total_le {n m B r W : Nat} (hn : n ≤ B) (hm : m ≤ B) :
    total work (n,m,B,r,2^W) ≤ 2*W+2*(r+1).log2+8*logCount B+48 := by
  have h1 := (Nat.log_le_clog 2 (n+1)).trans (Nat.clog_mono_right 2 (Nat.add_le_add_right hn 1))
  have h2 := (Nat.log_le_clog 2 (depthRatio n m B)).trans (depthRatio_log B n m hn hm)
  rw [← Nat.log2_eq_log_two] at h1 h2
  change 2*((r+1).log2+(n+1).log2+(2^W : Nat).log2+(depthRatio n m B).log2)+40+5+1 ≤ _
  rw [Nat.log2_two_pow]
  unfold logCount
  omega

theorem source_metric_le {n m B r W : Nat} (hn : n ≤ B) (hm : m ≤ B)
    (hB : B ≤ 2^W) (hr : r ≤ 2^W) :
    inputMetric ((n,m,B,r,2^W) : Input) ≤ 2^(W+3) := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show W ≤ W+3 by omega)
  apply WordMetric.metric_le
  · exact WordMetric.prod (WordMetric.nat (hn.trans (hB.trans h))) (WordMetric.prod
      (WordMetric.nat (hm.trans (hB.trans h))) (WordMetric.prod (WordMetric.nat (hB.trans h))
        (WordMetric.prod (WordMetric.nat (hr.trans h)) (WordMetric.nat h))))
  · change 5 ≤ _
    rw [pow_add]
    have : 1 ≤ 2^W := Nat.pow_pos (by decide)
    omega

end BlockFlow.Impl.Level.CountsWords
