import BlockFlow.Ipm.Nonlinear.Native.Sampler.Layout

/-!
# Updating a tree by one leaf increment

The existing canonical node sums change by the leaf increment
precisely on its enclosing dyadic intervals. This permits a
single root-to-leaf physical write path. Exact halving of the
dyadic width is sufficient to find that path.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler
open BlockFlow.Impl Finset

-- Sketch: On the containing interval, only the term at the
-- leaf's remainder changes. All other summands of the two
-- canonical node sums coincide.
theorem node_delta (n : Nat) (w : Fin n → ℝ) (i : Fin n) (x : ℝ)
    (d : Nat) :
    STNodeSum n (Function.update w i x) d (i.val/2^(STLevels n-d)) =
      STNodeSum n w d (i.val/2^(STLevels n-d))+(x-w i) := by
  let S := 2^(STLevels n-d)
  let j := i.val/S
  let r := i.val%S
  have hp : 0<S := by unfold S; positivity
  have hr : r<S := Nat.mod_lt _ hp
  have hi : j*S+r=i.val := by
    unfold j r
    simpa [Nat.mul_comm] using Nat.div_add_mod i.val S
  change (∑ t ∈ range S, STLeafVal n (Function.update w i x) (j*S+t)) =
    (∑ t ∈ range S, STLeafVal n w (j*S+t))+(x-w i)
  apply sub_eq_iff_eq_add'.mp
  rw [← sum_sub_distrib]
  rw [sum_eq_single r]
  · rw [hi,STLeafVal_update_eq]
    have hw : STLeafVal n w i.val=w i := by
      unfold STLeafVal
      rw [dif_pos i.isLt]
    rw [hw]
  · intro b hb hne
    rw [STLeafVal_update_ne n w i x (show j*S+b≠i.val by omega),sub_self]
  · intro h
    exact (h (mem_range.mpr hr)).elim

-- Sketch: Euclidean decomposition of the selected leaf inside
-- the current dyadic interval identifies the unique containing
-- position without computing an integer quotient at runtime.
theorem ancestor_of_offset {i pos off width : Nat}
    (h : i=pos*width+off) (ho : off<width) : pos=i/width := by
  exact (Nat.div_eq_of_lt_le (by omega) (by
    rw [Nat.succ_mul, Nat.add_comm (pos*width)]
    omega)).symm

-- Sketch: Halving the interval and selecting the right half
-- exactly preserves the leaf's decomposition. The next offset
-- remains below the halved width.
theorem child_offset {i pos off k : Nat} (h : i=pos*2^(k+1)+off)
    (ho : off<2^(k+1)) :
    let p := if off<2^k then 2*pos else 2*pos+1
    let o := if off<2^k then off else off-2^k
    i=p*2^k+o ∧ o<2^k := by
  have hp : 0<(2:Nat)^k := by positivity
  rw [pow_succ] at h ho
  dsimp only
  by_cases he : off<2^k
  · simp only [he,if_true]
    constructor
    · rw [h]
      ring
    · trivial
  · simp only [he,if_false]
    constructor
    · have hh : off-2^k+2^k=off := Nat.sub_add_cancel (by omega)
      calc
        i = pos*(2^k*2)+off := h
        _ = (2*pos+1)*2^k+(off-2^k) := by nlinarith
    · omega

end BlockFlow.Ipm.Nonlinear.Native.Sampler
