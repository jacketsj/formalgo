import BlockFlow.Applications.Circuit.Precision.Physical.ReverseCorrect

/-! Instantiate the live reverse trace with the actual represented
forward table and one output seed. The charge counts allocation,
all shared table updates, and the final projection. -/
namespace BlockFlow.Applications.Circuit.Precision.Physical
open Engine Engine.FixedGrid FloatWords Gen.Curvature

variable {J : Nat}

theorem reverse_source (b C W : Nat) (hb : 1 ≤ b) (c : Circuit J)
    (literal : ℝ → Words) (input : Fin J → Words) (x : Fin J → ℝ)
    (hl : LeafRep b literal input x) (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
    (Q : Nat) (hQ : 1 ≤ Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    (hW : (scale b : ℝ)*((c.formalDegree : ℝ)+2*(c.size : ℝ)*(2/(scale b : ℝ))*Q) ≤ 2^W)
    (hC : 3*2^W ≤ C) :
    let v := (forwardCounted b literal input c.dag).1
    let p : ReverseData := (sourceStatic b C c literal input,v.toList)
    reverseOutput p=(p,(normalizedWords b c v).toList) ∧
      reverseRegion.plan.cost p ≤ c.size*(22*b+8*W+63)+J+6 ∧
      ∀ j : Fin J, magnitude (normalizedWords b c v)[j.val] ≤ 2^W := by
  let v := (forwardCounted b literal input c.dag).1
  let p : ReverseData := (sourceStatic b C c literal input,v.toList)
  let η := 2/(scale b : ℝ)
  let M := (c.formalDegree : ℝ)+2*(c.size : ℝ)*η*Q
  have hη : 0 ≤ η := by dsimp [η,scale]; positivity
  have hf := forward_exact b literal input x c.dag hl.1 hl.2
  have hv : ∀ i : Fin c.size, Valid b v[i.val] := fun i => (hf.1 i).1
  have hfm : v.map (real b) = forward (floatingRound b) x c.dag :=
    forward_table_map b literal input x c hl
  have htrace := normalized_trace c x hs hx Q hQ hdegree (floatingRound b) (gridRound b)
    (gridRound b) hη hη (floating_rounds b hb) (grid_split b) (grid_abs b)
  have htrace' : Routes.TraceMass (gridRound b) M (routes (gridRound b) c.dag (v.map (real b)))
      c.dag.degrees ((seed b c).map (Engine.FixedGrid.value (scale b)))
      ((zeros J).map (Engine.FixedGrid.value (scale b))) := by
    rw [hfm,seed_map,zeros_map]
    exact htrace
  have h := reverse_prefix p b C W M literal c.dag v (seed b c) (zeros J) [] []
    rfl rfl hC (fun _ => rfl) (by simp [p]) hv (seed_canonical b c) (zeros_canonical J) hW htrace'
  have hn : gateCount p.1=c.size := (source_counts b C c literal input).2
  have hj : inputCount p.1=J := (source_counts b C c literal input).1
  have hstart : reverseStart p=(p,((seed b c).toList++[],(zeros J).toList),c.size) := by
    simp only [reverseStart,initialAdjoints,hn,hj,seed,zeros,List.append_nil,
      Vector.toList_set,Vector.toList_replicate]
    rfl
  have hretain : ∀ k (s : ReverseState), (Countdown.run Scan.flag reverseTick k s).1=s.1 := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      simp only [Countdown.run,Scan.flag,if_true]
      rw [ih]
      rfl
  refine ⟨?_,?_,?_⟩
  · change reverseOutput p=(p,(normalizedWords b c v).toList)
    unfold reverseOutput Countdown.output
    rw [show Scan.remaining (reverseStart p)=c.size by rw [hstart]; rfl,hstart]
    dsimp only
    rw [hretain]
    exact congrArg (fun l => (p,l)) h.1
  · change reverseAllocationWork p+Countdown.metered Scan.remaining Scan.flag reverseTick
      reverseTickRegion.plan.cost (reverseStart p)+1 ≤ _
    unfold reverseAllocationWork Countdown.metered
    rw [hn,hj,show Scan.remaining (reverseStart p)=c.size by rw [hstart]; rfl,hstart]
    nlinarith only [h.2]
  · intro j
    let z := normalizedWords b c v
    have hcanon := normalized_words_canonical b c v
    have he := normalized_coordinate b literal input x c hl j
    have hm := normalized_abs c x hs hx Q hQ hdegree (floatingRound b) (gridRound b)
      (gridRound b) hη hη (floating_rounds b hb) (grid_split b) (grid_abs b) j
    apply live_word_bound b W M z[j.val] (hcanon j) _ hW
    rw [show Engine.FixedGrid.value (scale b) z[j.val]=_ from he]
    exact hm

end BlockFlow.Applications.Circuit.Precision.Physical
