import BlockFlow.Applications.Circuit.Precision.Physical.Width.Bounds

namespace BlockFlow.Applications.Circuit.Precision.Physical.Width
open Engine Engine.FixedGrid FloatWords Gen.Curvature

private theorem width_mono {b A B : Nat} {w : Words} (h : LeafWidth b A w) (hAB : A ≤ B) :
    LeafWidth b B w := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans hAB⟩

private theorem round_pos (b : Nat) {x : ℝ} (h : 0 < x) : 0 < floatingRound b x := by
  have hm : 0 < (encode b x).mantissa := Nat.one_le_two_pow.trans (encode_bounds b x h).1
  unfold floatingRound decode
  exact mul_pos (div_pos (Nat.cast_pos.mpr hm) (by unfold scale; positivity)) (by positivity)

private theorem real_pos_of_nonzero (b : Nat) {w : Words} (hw : Valid b w) (hz : w.2 ≠ 0) :
    0 < real b w := real_pos b (hw.resolve_left hz)

-- Sketch: Normalized multiplication and division either take the
-- explicit zero branch or round a strictly positive real quantity.
private theorem mul_width (b A B : Nat) (a c : Words)
    (ha : LeafWidth b A a) (hc : LeafWidth b B c) :
    LeafWidth b (A+B+1) (mulWords (scale b,a,c)) := by
  have he := mul_correct b a c ha.1 hc.1
  refine ⟨he.2,mul_exponent_canonical _,?_,?_⟩
  · intro hz
    by_cases h : a.2 = 0 ∨ c.2 = 0
    · simp [mulWords,mulRequest,h,finish,zeroRequest]
    · have hpos := mul_pos (real_pos_of_nonzero b ha.1 (fun h0 => h (.inl h0)))
        (real_pos_of_nonzero b hc.1 (fun h0 => h (.inr h0)))
      exact False.elim ((round_pos b hpos).ne' (he.1.symm.trans (real_zero b hz)))
  · exact (mul_exp_bound _).trans (Nat.add_le_add_right (Nat.add_le_add ha.2.2.2 hc.2.2.2) 1)

private theorem div_width (b A B : Nat) (a c : Words)
    (ha : LeafWidth b A a) (hc : LeafWidth b B c) :
    LeafWidth b (A+B+1) (divWords (scale b,a,c)) := by
  have he := div_correct b a c ha.1 hc.1
  refine ⟨he.2,div_exponent_canonical _,?_,?_⟩
  · intro hz
    by_cases h : a.2 = 0 ∨ c.2 = 0
    · simp [divWords,divRequest,h,finish,zeroRequest]
    · have hpos := div_pos (real_pos_of_nonzero b ha.1 (fun h0 => h (.inl h0)))
        (real_pos_of_nonzero b hc.1 (fun h0 => h (.inr h0)))
      exact False.elim ((round_pos b hpos).ne' (he.1.symm.trans (real_zero b hz)))
  · exact (div_exp_bound _).trans (Nat.add_le_add_right (Nat.add_le_add ha.2.2.2 hc.2.2.2) 1)

private theorem add_width (b A B : Nat) (a c : Words)
    (ha : LeafWidth b A a) (hc : LeafWidth b B c) :
    LeafWidth b (max A B+1) (addWords (scale b,a,c)) := by
  have he := add_correct b a c ha.1 hc.1
  refine ⟨he.2,add_exponent_canonical _ ha.2.1 hc.2.1,?_,?_⟩
  · intro hz
    by_cases h : a.2 = 0 ∧ c.2 = 0
    · unfold addWords addRequest
      dsimp only
      rcases (ordered_spec a c).1 with hh | hh
      · rw [hh.1,hh.2]
        simpa [aligned,finish,h.1] using hc.2.2.1 h.2
      · rw [hh.1,hh.2]
        simpa [aligned,finish,h.2] using ha.2.2.1 h.1
    · have hpos : 0 < real b a+real b c := by
        by_cases h0 : a.2=0
        · exact add_pos_of_nonneg_of_pos (real_nonneg b _) (real_pos_of_nonzero b hc.1 (fun ht => h ⟨h0,ht⟩))
        · exact add_pos_of_pos_of_nonneg (real_pos_of_nonzero b ha.1 h0) (real_nonneg b _)
      exact False.elim ((round_pos b hpos).ne' (he.1.symm.trans (real_zero b hz)))
  · exact (add_exp_max _).trans (Nat.add_le_add_right (max_le_max ha.2.2.2 hc.2.2.2) 1)

-- Sketch: Induct over the stored DAG and use the maximum bound for addition.
theorem forward_width : ForwardWidthClaim := by
  intro J n b E d literal input hL hx
  induction d with
  | empty => exact fun i => i.elim0
  | @snoc n d g ih =>
    let v := (forwardCounted b literal input d).1
    have h := ih hL.1
    have hgate : LeafWidth b ((E+(n+1))*g.degree d.degrees) (evalGate b literal input v g) := by
      cases g with
      | input j => exact width_mono (hx j) (by simp [Gate.degree])
      | constant a ha => exact width_mono hL.2 (by simp [Gate.degree])
      | add i j =>
        refine width_mono (add_width b _ _ _ _ (h i) (h j)) ?_
        simp only [Gate.degree]
        have hp : 1 ≤ max d.degrees[i.val] d.degrees[j.val] :=
          (d.degree_bounds i).1.trans (le_max_left _ _)
        have hmax : max ((E+n)*d.degrees[i.val]) ((E+n)*d.degrees[j.val]) ≤
            (E+n)*max d.degrees[i.val] d.degrees[j.val] :=
          max_le (Nat.mul_le_mul_left _ (le_max_left _ _)) (Nat.mul_le_mul_left _ (le_max_right _ _))
        exact (Nat.add_le_add_right hmax 1).trans (by
          simp only [Nat.add_mul,one_mul]
          omega)
      | mul i j =>
        refine width_mono (mul_width b _ _ _ _ (h i) (h j)) ?_
        simp only [Gate.degree]
        have hp := (d.degree_bounds i).1
        simp only [Nat.add_mul,one_mul,Nat.mul_add]
        omega
      | div i j =>
        refine width_mono (div_width b _ _ _ _ (h i) (h j)) ?_
        simp only [Gate.degree]
        have hp := (d.degree_bounds i).1
        simp only [Nat.add_mul,one_mul,Nat.mul_add]
        omega
    intro i
    cases i using Fin.lastCases with
    | last => simpa [DAG.degrees_last,forwardCounted,v] using hgate
    | cast i =>
      have hh := width_mono (h i) (Nat.mul_le_mul_right d.degrees[i.val] (show E+n ≤ E+(n+1) by omega))
      simpa [DAG.degrees_prior,forwardCounted,Vector.getElem_push_lt i.isLt] using hh

private theorem grid_width (b W m : Nat) (hm : m ≤ 2^W) :
    LeafWidth b (b+W) (gridToFloat (b,scale b,m)) := by
  refine ⟨(grid_to_float_correct b m).2,grid_exponent_canonical _,?_,grid_exp_bound b W m hm⟩
  intro hz
  by_cases h : m=0
  · subst m
    rfl
  · have hp : 0 < (m : ℝ)/(scale b : ℝ) := div_pos (by exact_mod_cast Nat.pos_of_ne_zero h) (by unfold scale; positivity)
    exact False.elim ((round_pos b hp).ne' ((grid_to_float_correct b m).1.symm.trans (real_zero b hz)))

-- Sketch: Bound the normalized adjoint, the output product and the final quotient.
theorem rescale_width : RescaleWidthClaim := by
  intro b W E F y x t hy hx ht
  let m := magnitude (Engine.FixedGrid.normalize t)
  have hm : m ≤ 2^W := (normalize_magnitude t).trans ht
  have hg := grid_width b W m hm
  have hmul := mul_width b F (b+W) y (gridToFloat (b,scale b,m)) hy hg
  have hdiv := div_width b (F+(b+W)+1) E _ x hmul hx
  simpa [rescaleWords,convertArg,adjMagnitude,mulArg,divArg,m,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hdiv

private theorem width_fits (b E C : Nat) (w : Words) (h : LeafWidth b E w)
    (hE : E ≤ C) (hS : 2*scale b ≤ C) : FitsWord C w := by
  refine ⟨parts_fit_of_magnitude C _ (h.2.2.2.trans hE),?_⟩
  rcases h.1 with hz | hp
  · omega
  · exact hp.2.le.trans hS

-- Sketch: Apply both invariants and the public adjoint bound to the actual arrays.
theorem sufficient : SufficientClaim := by
  intro J b W E c literal input x hb hl hs hx hL hI Q hQ hdegree hW
  let C := cap b W E c.size Q
  let v := (forwardCounted b literal input c.dag).1
  let z := normalizedWords b c v
  have hC : 3*2^W ≤ C := by unfold C cap; omega
  have hS : 2*scale b ≤ C := by unfold C cap; omega
  have hf (i : Fin c.size) : LeafWidth b ((E+c.size)*Q) v[i.val] :=
    width_mono (forward_width b E c.dag literal input hL hI i) (Nat.mul_le_mul_left _ (hdegree i))
  have hr := reverse_source b C W hb c literal input x hl hs hx Q hQ hdegree hW hC
  have hg (j : Fin J) : LeafWidth b ((E+c.size)*Q+b+W+E+2) (rescaleWords (finishArg b c v z input j)).2 :=
    rescale_width b W E ((E+c.size)*Q) _ _ _ (hf c.out) (hI j) (hr.2.2 j)
  refine ⟨hC,cap_width _ _ _ _ _,?_,?_⟩
  · intro i
    exact width_fits b _ C _ (hf i) (by unfold C cap; omega) hS
  · intro j
    have hh := width_fits b _ C _ (hg j) (by unfold C cap; omega) hS
    simpa [finiteService,v,z] using hh

end BlockFlow.Applications.Circuit.Precision.Physical.Width
