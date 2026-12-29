import BlockFlow.Applications.Circuit.Precision.Physical.Output.Scan
import BlockFlow.Applications.Circuit.Precision.Physical.ScanLaws

/-! The scan writes exactly the represented signed derivatives
one coordinate at a time. The untouched suffix stays zero; the
prefix argument also charges every call to the rescaling provider. -/
namespace BlockFlow.Applications.Circuit.Precision.Physical

open Engine Engine.FixedGrid FloatWords

-- Sketch: Advance one actual indexed overwrite, extending the
-- represented prefix and reducing the zero suffix by one cell.
theorem output_prefix (p : OutputData) (target : List SignedWords) (F : Nat)
    (hlen : target.length = outputCount p)
    (hcell : ∀ i, i < outputCount p → outputCell p i = Coordinates.read target i)
    (hfee : ∀ i, i < outputCount p → rescaleWork (rescaleRequest p i) ≤ F)
    (k : Nat) (hk : k ≤ outputCount p) :
    outputTick^[k] (outputStart p) =
      (p,target.take k ++ List.replicate (outputCount p-k) default,outputCount p-k) ∧
      Countdown.charge Scan.flag outputTick outputTickRegion.plan.cost k (outputStart p) ≤
        k*(F+4)+1 := by
  induction k with
  | zero => simp [outputStart,Countdown.charge]
  | succ k ih =>
    have h := ih (by omega)
    have hc : outputCount p-(outputCount p-k)=k := by omega
    have hlen' : outputCount p-k=outputCount p-(k+1)+1 := by omega
    have ht : (target.take k).length=k := by simp [hlen]; omega
    have hi : k < target.length := by omega
    constructor
    · rw [Function.iterate_succ_apply',h.1]
      simp only [outputTick,Scan.forwardTick,hc,hcell k (by omega)]
      rw [List.set_append_right _ _ (by omega),hlen',List.replicate_succ,ht,Nat.sub_self]
      simp [Coordinates.read,List.getElem?_eq_getElem hi]
      rw [List.take_succ_eq_append_getElem hi,List.append_assoc]
      rfl
    · rw [Scan.charge_succ,h.1]
      change _+(1+rescaleRegion.plan.cost (rescaleRequest p (outputCount p-(outputCount p-k)))+1)+2 ≤ _
      rw [hc,region_work]
      have hcost := hfee k (by omega)
      nlinarith only [h.2,hcost]

theorem output_exact (p : OutputData) (target : List SignedWords) (F : Nat)
    (hlen : target.length = outputCount p)
    (hcell : ∀ i, i < outputCount p → outputCell p i = Coordinates.read target i)
    (hfee : ∀ i, i < outputCount p → rescaleWork (rescaleRequest p i) ≤ F) :
    outputResult p = (readValue p,target) ∧
      outputRegion.plan.cost p ≤ outputCount p*(F+5)+4 := by
  have h := output_prefix p target F hlen hcell hfee (outputCount p) le_rfl
  constructor
  · unfold outputResult Countdown.output
    rw [show Scan.remaining (outputStart p)=outputCount p by rfl,Scan.run_iterate,h.1]
    simp [← hlen]
  · change outputAllocationWork p+Countdown.metered Scan.remaining Scan.flag outputTick
      outputTickRegion.plan.cost (outputStart p)+1 ≤ _
    change outputCount p+2+Countdown.charge Scan.flag outputTick outputTickRegion.plan.cost
      (outputCount p) (outputStart p)+1 ≤ _
    nlinarith only [h.2]

variable {J : Nat}

theorem output_source (b C W : Nat) (c : Circuit J) (literal : ℝ → Words)
    (input : Fin J → Words) (v : Vector Words c.size) (z : Vector Parts J)
    (hC : 1 ≤ C) (hv : Valid b v[c.out.val]) (hx : ∀ j, Valid b (input j))
    (hz : ∀ j : Fin J, magnitude z[j.val] ≤ 2^W)
    (hfit : ∀ j : Fin J, FitsWord C (rescaleWords (finishArg b c v z input j)).2) :
    let p : OutputData := ((sourceStatic b C c literal input,v.toList),z.toList)
    let target := List.ofFn (fun j => rescaleWords (finishArg b c v z input j))
    outputResult p = (v[c.out.val],target) ∧
      outputRegion.plan.cost p ≤ J*(28*b+12*W+63)+4 := by
  let p : OutputData := ((sourceStatic b C c literal input,v.toList),z.toList)
  let target := List.ofFn (fun j => rescaleWords (finishArg b c v z input j))
  have hn : outputCount p=J := (source_counts b C c literal input).1
  have hy : readValue p=v[c.out.val] := read_vectorList v c.out
  have hreq (j : Fin J) : rescaleRequest p j.val=finishArg b c v z input j := by
    unfold rescaleRequest finishArg
    rw [hy]
    have hinput : p.1.1.2.1=List.ofFn input := rfl
    have hz' : p.2=z.toList := rfl
    rw [hinput,hz',read_vectorList,read_ofFn]
    rfl
  have h := output_exact p target (28*b+12*W+58) (by simp [target,hn]) (fun i hi => by
    let j : Fin J := ⟨i,by omega⟩
    have he : Coordinates.read target i=rescaleWords (finishArg b c v z input j) := read_ofFn _ j
    rw [he]
    unfold outputCell
    rw [show magnitudeCap p.1.1=C by rfl,show rescaleRequest p i=finishArg b c v z input j from hreq j]
    have hsign : (rescaleWords (finishArg b c v z input j)).1 ≤ 1 := by
      unfold rescaleWords
      dsimp only
      split <;> omega
    exact Prod.ext (min_eq_right (hsign.trans hC)) (clampWord_exact _ _ (hfit j)))
    (fun i hi => by
      let j : Fin J := ⟨i,by omega⟩
      rw [show rescaleRequest p i=finishArg b c v z input j from hreq j]
      exact rescale_work_bits b W _ _ _ hv (hx j) (hz j))
  rw [hy,hn] at h
  exact h

end BlockFlow.Applications.Circuit.Precision.Physical
