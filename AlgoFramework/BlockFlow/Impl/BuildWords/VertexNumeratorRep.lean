import BlockFlow.Impl.BuildWords.VertexNumerator
import BlockFlow.Impl.BuildWords.CutNumerator

/-! Relate the allocated split-vertex table to the original cut
numerator. The common denominator of capacity residuals gives a
linear bound on all prefixValue adjustments, and each vertex is computed
once even if it appears in many cuts. -/

namespace BlockFlow.Impl.BuildWords.VertexNumerator
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)
variable (bal : Fin n→ℚ) (cap : Fin m→ℚ)

def pack (C : Nat) : Input :=
  (C,List.ofFn (fun v => encode (bal v)),
    List.ofFn (fun e => (x.head e |>.val,encode (cap e))),BalanceBatch.segments x)

def signedTerm (v : Fin n) (e : Fin m) : ℚ := if x.head e=v then -cap e else 0

def prefixValue (v : Fin n) (i : Nat) : ℚ := (((x.inc v).take i).map (signedTerm x cap v)).sum

private theorem map_signed_sum (v : Fin n) (es : List (Fin m)) :
    (es.map (signedTerm x cap v)).sum = -((es.filter fun e => decide (x.head e=v)).map cap).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    by_cases h : x.head e=v
    · simp only [List.map_cons,List.sum_cons,signedTerm,h,if_true,List.filter_cons,decide_true,ih]
      ring
    · simp [signedTerm,h,ih]

theorem partial_final (v : Fin n) :
    prefixValue x cap v (x.inc v).length = -CutNumerator.headSum x cap v := by
  rw [prefixValue,List.take_length,map_signed_sum]
  rfl

theorem partial_succ (v : Fin n) (i : Nat) (hi : i < (x.inc v).length) :
    prefixValue x cap v (i+1) = prefixValue x cap v i + signedTerm x cap v (x.inc v)[i] := by
  unfold prefixValue
  rw [List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append]
  simp

theorem partial_width {P D W : Nat} (h : BuildRat.SourceWidth x P D W) {loads : Fin J→ℚ}
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (v : Fin n)
    (hlen : (x.inc v).length ≤ 2^W) (i : Nat) :
    RatWidth (12*W+7) (prefixValue x cap v i) := by
  apply (list_sum_width h.grid_pos h.grid_le (v := W) (u := 10*W+6)
    (xs := ((x.inc v).take i).map (signedTerm x cap v))
    (by simp only [List.length_map,List.length_take]; exact (min_le_right _ _).trans hlen)
    (fun q hq => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
      unfold signedTerm
      split
      · exact (hr.cap_den e).neg
      · exact Denom.zero _)
    (fun q hq => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
      unfold signedTerm
      split
      · rw [abs_neg]
        exact hr.cap_mag e
      · simp)).mono
  omega

def resultWidth (W : Nat) : Nat := 50*W+40

theorem bal_width {P D W : Nat} (h : BuildRat.SourceWidth x P D W) {loads : Fin J→ℚ}
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (v : Fin n) : RatWidth (12*W+7) (bal v) := by
  have hD : P*D ≤ 2^(W+W) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul h.grid_le h.demand_le
  exact ((hr.bal_den v).width (Nat.mul_pos h.grid_pos h.demand_pos) (hr.bal_mag v)
    hD (show BuildRat.residualMagnitude W ≤ 2^(10*W+6) from le_rfl)).mono (by omega)

theorem cap_width {P D W : Nat} (h : BuildRat.SourceWidth x P D W) {loads : Fin J→ℚ}
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (e : Fin m) : RatWidth (12*W+7) (cap e) :=
  ((hr.cap_den e).width h.grid_pos (hr.cap_mag e) h.grid_le
    (show BuildRat.residualMagnitude W ≤ 2^(10*W+6) from le_rfl)).mono (by omega)

theorem vertex_width {P D W : Nat} (h : BuildRat.SourceWidth x P D W) {loads : Fin J→ℚ}
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (hi : ∀ v, (x.inc v).length ≤ 2^W) (u : Fin (n+m)) :
    RatWidth (resultWidth W) (CutNumerator.vertex x bal cap u) := by
  unfold CutNumerator.vertex
  split
  · rename_i v he
    have hp := partial_width x bal cap h hr v (hi v) (x.inc v).length
    rw [partial_final] at hp
    rw [sub_eq_add_neg]
    exact ((bal_width x bal cap h hr v).add hp).mono (by unfold resultWidth; omega)
  · exact (cap_width x bal cap h hr _).mono (by unfold resultWidth; omega)

theorem vertex_den {P D W : Nat} (_h : BuildRat.SourceWidth x P D W) {loads : Fin J→ℚ}
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (u : Fin (n+m)) :
    Denom (P*D) (CutNumerator.vertex x bal cap u) := by
  unfold CutNumerator.vertex
  split
  · rename_i v he
    apply (hr.bal_den v).sub
    apply Denom.mono (E := P*D) _ (Nat.dvd_mul_right _ _)
    unfold CutNumerator.headSum
    apply Denom.list_sum
    intro q hq
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
    exact hr.cap_den e
  · exact (hr.cap_den _).mono (Nat.dvd_mul_right _ _)

end BlockFlow.Impl.BuildWords.VertexNumerator
