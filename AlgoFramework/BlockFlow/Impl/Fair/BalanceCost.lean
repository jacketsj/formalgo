import BlockFlow.Impl.Fair.BalanceExact
import Engine.WordMetricRows

/-!
# Storage and work for the retained residual pass

Count the endpoint pairs, flow values and demands separately.
Both arithmetic caps fit the common error width.
-/

namespace BlockFlow.Impl.Fair.BalanceWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open CMGPrep.EndpointCells
open BlockFlow.Impl.Finite.RationalService (width_fits)
open Formalgo Formalgo.Lib.IR MachineKit.Control

variable {n m w l d D W : ℕ} (G : Digraph n m) (b : Fin n → ℚ) (f : Fin m → ℚ)

theorem code_length (D w W : ℕ) :
    (Code.encode (Value := Nat) (input G b f D w W)).length = 5*m + 3*n + 9 := by
  let x := inflowSource G D (2^w) f
  change (([x.1] ++ ([n] ++ ([m] ++ ([1] ++
    (Code.encode (Value := Nat) (graphEdges G) ++
    (Code.encode (Value := Nat) (List.ofFn (encode ∘ f)) ++ [0])))))) ++
    ([2^W] ++ Code.encode (Value := Nat) (List.ofFn (encode ∘ b)))).length = _
  simp only [List.length_append, List.length_cons, List.length_nil,
    WordMetric.listLength (graphEdges G) (k := 2) (fun _ => rfl),
    WordMetric.listLength (List.ofFn (encode ∘ f)) (k := 3) (fun _ => rfl),
    WordMetric.listLength (List.ofFn (encode ∘ b)) (k := 3) (fun _ => rfl)]
  simp only [graphEdges,List.length_ofFn]
  omega

theorem endpoint_width (hd : GridSize d D) (hm : m ≤ 2 ^ l)
    (hw : d + Trace.errBits l w + 1 ≤ W) :
    gridWidth D (m * (2 * 2^w)) ≤ W := by
  have ht : m * (2 * 2^w) ≤ 2 ^ (l + (w+1)) := by
    rw [pow_add, pow_succ, Nat.mul_comm 2]
    exact Nat.mul_le_mul_right _ hm
  have hi := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hd.2
  have hj := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ht
  unfold gridWidth
  unfold Trace.errBits at hw
  omega

theorem metric (hb : Trace.Cells D w b) (hf : Trace.Cells D w f) (hd : GridSize d D)
    (hn : n ≤ 2 ^ W) (hm : m ≤ 2 ^ l) (hw : d + Trace.errBits l w + 1 ≤ W) :
    inputMetric (input G b f D w W) ≤ 2 ^ (W + 5) := by
  have ht := endpoint_width hd hm hw
  unfold Trace.errBits at hw
  have hM := hm.trans (Nat.pow_le_pow_right (by decide) (show l ≤ W by omega))
  have hk : 2 ^ W ≤ 2 ^ (W + 5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : d + w + 1 ≤ W := by omega
  have hp := Nat.pow_pos (by decide : 0 < 2) (n := W)
  apply WordMetric.metric_le
  · have hi := hn.trans hk
    have hj := hM.trans hk
    have he : WordMetric.Fits (2 ^ (W+5)) (graphEdges G) :=
      WordMetric.ofFn hj (fun i => WordMetric.prod
        (WordMetric.nat ((G.tail i).isLt.le.trans hi))
        (WordMetric.nat ((G.head i).isLt.le.trans hi)))
    have hv : WordMetric.Fits (2 ^ (W+5)) (List.ofFn (encode ∘ f)) :=
      WordMetric.ofFn hj (fun i => WordMetric.ratio (width_fits (((hf i).width hd).mono hu)) hk)
    refine WordMetric.prod ?_ (WordMetric.prod (WordMetric.nat hk)
      (WordMetric.ofFn hi (fun i => WordMetric.ratio (width_fits (((hb i).width hd).mono hu)) hk)))
    exact WordMetric.prod (WordMetric.nat ((Nat.pow_le_pow_right (by decide) ht).trans hk))
      (WordMetric.prod (WordMetric.nat hi) (WordMetric.prod (WordMetric.nat hj)
        (WordMetric.prod (WordMetric.nat ((show 1 ≤ 2^W from hp).trans hk)) (WordMetric.prod he
          (WordMetric.prod hv (WordMetric.list (by simp) (by simp)))))))
  · rw [code_length,pow_add]
    omega

theorem guard_work (t : ℕ) :
    Guard.work (2^t,0,zero,zero) + 4 = 24 * (t+1) + 75 := by
  simp [Guard.work,Guard.cap,max_eq_right (Nat.one_le_pow t 2 (by decide))]

-- Sketch: The two endpoints and one subtraction use the same
-- upper bound on the number of quotient iterations.
theorem total_le (hd : GridSize d D) (hm : m ≤ 2 ^ l)
    (hw : d + Trace.errBits l w + 1 ≤ W) :
    total Balance.work (input G b f D w W) ≤
      (2*m+n)*(24*(W+1)+75) + 8*m + 6*n + 28 := by
  have ht := endpoint_width hd hm hw
  change Balance.work (input G b f D w W) +
    (Code.encode (Value := Nat) (input G b f D w W)).length + 1 ≤ _
  rw [code_length]
  simp only [Balance.work,input,EndpointPack.edgeCount,EndpointPack.vertexCount,inflowSource,
    guard_work]
  nlinarith

end BlockFlow.Impl.Fair.BalanceWords
