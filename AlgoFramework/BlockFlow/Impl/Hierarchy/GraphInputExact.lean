import BlockFlow.Impl.Hierarchy.GraphInputWords

/-! The static graph and canonical scaled capacity column
are precisely those consumed by the hierarchy driver. Resource
bounds include both physical graph copies and the shared incidence
sort and all canonical capacity reductions. -/
namespace BlockFlow.Impl.Hierarchy.GraphInputWords

open Engine Engine.Library Engine.RationalWords MachineKit.Control
open Formalgo Formalgo.Lib.IR

variable {n m : Nat} (G : Digraph n m)

def sourceInput (z S : Nat) (u : Fin m → Nat) : Input :=
  (z,S,NaturalIncidence.Directed.finiteInput G.tail G.head,List.ofFn u)

theorem output_source (z S : Nat) (u : Fin m → Nat) :
    output (sourceInput G z S u)=DriverWords.graph G (fun e => (z:ℚ)*((u e:ℚ)/S)) := by
  unfold output
  simp only [sourceInput,graph,scaleInput,DriverWords.graph,ScaleBatch.values_encode,
    NaturalIncidence.Directed.finiteInput,NaturalIncidence.Endpoint.finiteInput,tails,
    List.map_ofFn,Function.comp_def]

theorem source_length (z S : Nat) (u : Fin m → Nat) :
    (words (sourceInput G z S u)).length=3*m+6 := by
  change ([z] ++ ([S] ++ (([n] ++ ([m] ++
    words (List.ofFn (fun e => ((G.tail e).val,(G.head e).val))))) ++
      words (List.ofFn u)))).length=_
  simp only [List.length_append,List.length_singleton]
  rw [WordMetric.listLength _ (k := 2) (fun _ => rfl),
    WordMetric.listLength _ (k := 1) (fun _ => rfl)]
  simp
  omega

theorem source_metric_le {z S w : Nat} (u : Fin m → Nat)
    (hz : z ≤ 2^w) (hS : S ≤ 2^w) (hn : n ≤ 2^w) (hm : m ≤ 2^w)
    (hu : ∀ e, u e ≤ 2^w) : inputMetric (sourceInput G z S u) ≤ 2^(w+4) := by
  have hf : WordMetric.Fits (2^w) (sourceInput G z S u) := by
    unfold sourceInput NaturalIncidence.Directed.finiteInput NaturalIncidence.Endpoint.finiteInput
    exact WordMetric.prod (WordMetric.nat hz) (WordMetric.prod (WordMetric.nat hS)
      (WordMetric.prod (WordMetric.prod (WordMetric.nat hn) (WordMetric.prod
        (WordMetric.nat hm) (WordMetric.ofFn hm (fun e => WordMetric.prod
          (WordMetric.nat ((G.tail e).isLt.le.trans hn)) (WordMetric.nat ((G.head e).isLt.le.trans hn))))))
        (WordMetric.ofFn hm (fun e => WordMetric.nat (hu e)))))
  apply WordMetric.metric_le
  · exact fun i hi => (hf i hi).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · change (words (sourceInput G z S u)).length ≤ _
    have hlen := source_length G z S u
    rw [hlen,pow_add]
    have h1 : 1 ≤ 2^w := Nat.pow_pos (by decide)
    omega

theorem incidence_work_le {n m w : Nat} (f g : Fin m → Fin n)
    (hn : n ≤ 2^w) (hm : m ≤ 2^w) :
    NaturalIncidence.Directed.work (NaturalIncidence.Directed.finiteInput f g) ≤
      200*(n+m+1)*(w+1) := by
  have h1 : 1 ≤ (2:Nat)^w := Nat.one_le_two_pow
  have hbound : (2*n*(2*m+1)+2*m) ≤ 2^(2*w+4) := by
    have hn' : 2*n ≤ 2^(w+1) := by rw [pow_succ]; simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 2 hn
    have hm' : 2*m+1 ≤ 2^(w+2) := by rw [pow_add]; omega
    have hp : 2*n*(2*m+1) ≤ 2^(2*w+3) := by
      rw [show 2*w+3=(w+1)+(w+2) by omega,pow_add]
      exact Nat.mul_le_mul hn' hm'
    have h2 : 2*m ≤ 2^(2*w+3) :=
      (show 2*m ≤ 2^(w+2) by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show 2*w+4=2*w+3+1 by omega,pow_succ]
    omega
  have hl := Nat.log_mono_right (b := 2) hbound
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hl
  have hm' := Nat.mul_le_mul_right (5*(2*m)+18) (show (2*n*(2*m+1)+2*m).log2+1 ≤ 2*w+5 by omega)
  unfold NaturalIncidence.Directed.work NaturalIncidence.Directed.lifted
    NaturalIncidence.Directed.finiteInput NaturalIncidence.Endpoint.work
    NaturalIncidence.Endpoint.finiteInput
  simp only [List.length_ofFn]
  calc
    _ ≤ 4*m+4+(2*w+5)*(5*(2*m)+18)+3*(2*m)+11+
      10*(2*m)+2*(2*n)+24+10*m+8 := by omega
    _ ≤ _ := by nlinarith

theorem source_work_le {z S w : Nat} (u : Fin m → Nat)
    (hz : z ≤ 2^w) (hS : S ≤ 2^w) (hn : n ≤ 2^w) (hm : m ≤ 2^w)
    (hu : ∀ e, u e ≤ 2^w) : work (sourceInput G z S u) ≤ 500*(n+m+1)*(w+1) := by
  have hmetric : inputMetric (List.ofFn u,(z,S)) ≤ 2^(w+3) := by
    apply WordMetric.metric_le
    · have hf := WordMetric.prod (WordMetric.ofFn hm (fun e => WordMetric.nat (hu e)))
        (WordMetric.prod (WordMetric.nat hz) (WordMetric.nat hS))
      exact fun i hi => (hf i hi).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · change (words (List.ofFn u,z,S)).length ≤ _
      have h : (words (List.ofFn u,z,S)).length=m+3 := by
        change (words (List.ofFn u) ++ ([z] ++ [S])).length=_
        simp only [List.length_append,List.length_singleton]
        rw [WordMetric.listLength _ (k := 1) (fun _ => rfl)]
        simp
      rw [h,pow_add]
      have h1 : 1 ≤ 2^w := Nat.one_le_two_pow
      omega
  have hlog := WordMetric.log_le hmetric
  rw [← Nat.log2_eq_log_two] at hlog
  have hscale := Nat.mul_le_mul_left m (show 36*((inputMetric (List.ofFn u,z,S)).log2+1)+64 ≤ 36*(w+4)+64 by omega)
  have hinc := incidence_work_le G.tail G.head hn hm
  unfold work scaleWork scaleInput ScaleBatch.work graph sourceInput
  simp only [List.length_ofFn]
  have hlen : (NaturalIncidence.Directed.finiteInput G.tail G.head).2.2.length=m := by
    simp [NaturalIncidence.Directed.finiteInput,NaturalIncidence.Endpoint.finiteInput]
  rw [hlen]
  calc
    _ ≤ m*(36*(w+4)+64)+4+200*(n+m+1)*(w+1)+10*m+14 := by omega
    _ ≤ _ := by nlinarith

theorem source_total_le {z S w : Nat} (u : Fin m → Nat)
    (hz : z ≤ 2^w) (hS : S ≤ 2^w) (hn : n ≤ 2^w) (hm : m ≤ 2^w)
    (hu : ∀ e, u e ≤ 2^w) : total work (sourceInput G z S u) ≤ 520*(n+m+1)*(w+1) := by
  have h := source_work_le G u hz hS hn hm hu
  have hlen := source_length G z S u
  unfold total
  rw [hlen]
  exact (Nat.add_le_add_right (Nat.add_le_add_right h _) _).trans (by nlinarith)

end BlockFlow.Impl.Hierarchy.GraphInputWords
