import BlockFlow.Impl.Fair.DynamicSize
import BlockFlow.Impl.Fair.DynamicWord

/-! # End-to-end resource accounting for dynamic routing -/

namespace BlockFlow.Impl.Fair.DynamicRoute
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop
open Formalgo Formalgo.Lib.IR MachineKit.Control
open RoutingWords (extend Bounds setupSize)

variable {n m L d l v r : ℕ} (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)
    (b : Fin n → ℚ) (u : BoxData ℚ m) (c : Fin m → ℚ) (η : ℚ) (D w W k : ℕ)

-- Sketch: All words outside the mask and the old sparse family already
-- occur in the extended request. Bound the two old payloads by inclusion.
theorem metric (h : Bounds (extend G a S b u c η D w W) d l v r k)
    (hL : L+1 ≤ 2^W) (ht : Buckets.size (a.extend G S).members ≤ 2^W)
    (hf : (a.extend G S).vertexSize ≤ 2^W) (ha : (a.extend G S).edgeSize ≤ 2^W) :
    inputMetric (input G a S b u c η D w W k) ≤ 2^(W+6) := by
  let j := extend G a S b u c η D w W
  have hm := h.metric hL ht hf ha
  have hp : WordMetric.Fits (2^(W+6)) (j.input k) := fun i hi =>
    (WordMetric.fits_metric _ i hi).trans hm
  have hw := h.param
  change Trace.paramBits d l w v ≤ W at hw
  unfold Trace.paramBits Trace.inverseBits at hw
  have hl : 2^l ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
  have hn := h.vertices.trans hl
  have he := h.edges.trans hl
  have hv := (retained_sizes G a S).1.trans hf
  have hr := (retained_sizes G a S).2.trans ha
  have one : 1 ≤ 2^W := Nat.pow_pos (by decide)
  apply WordMetric.metric_le
  · have big : 2^W ≤ 2^(W+6) := Nat.pow_le_pow_right (by decide) (by omega)
    have mask := mask_fits S (hn.trans big) (one.trans big)
    have tabs := tables_fit G a S (hn.trans big) (he.trans big)
      ((Nat.le_succ L).trans (hL.trans big)) (hv.trans big) (hr.trans big)
    simp only [j,extend,RoutingWords.Data.input,RoutingWords.Data.frame,
      RoutingWords.Data.tables,WordMetric.prod_iff] at hp
    apply WordMetric.prod (WordMetric.prod (WordMetric.prod mask ?_) tabs)
    · simp only [payload,WordMetric.prod_iff]
      tauto
    · exact hp.2.1.2.2.1.2.2.2.1
  · rw [input_length,pow_add]
    omega

def rebuild (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n) :=
  let v := (a.extend G S).vertexSize
  ((n*(L+1+1)+(L+1)).log2+1)*(5*v+18)+28*v+
    20*n+15*m+3*(a.vertexSize+a.edgeSize)+26*L+181

-- Sketch: The two setup instructions and the original input fit
-- within the existing charge for reading the extended routing input.
theorem time_le (h : Bounds (extend G a S b u c η D w W) d l v r k) :
    let j := extend G a S b u c η D w W
    total work (input G a S b u c η D w W k) ≤ rebuild G a S +
      (400 * (W+1) * setupSize j + 1200 * (k+1) * (W+1) * Solve.volume j.job) := by
  intro j
  refine le_trans ?_ (Nat.add_le_add_left h.time_le _)
  have hr := retained_sizes G a S
  change work _ + (Code.encode (Value := Nat) (input G a S b u c η D w W k)).length + 1 ≤
    rebuild G a S + (RoutingWords.work (j.input k) +
      (Code.encode (Value := Nat) (j.input k)).length + 1)
  rw [input_length,RoutingWords.input_length,work,request_eq]
  have eq : prepPrice (input G a S b u c η D w W k) = rebuild G a S + 2 :=
    congrArg (· + 2) (ProgressWords.budget_eq G a S)
  rw [eq]
  dsimp only [j,extend]
  omega

end BlockFlow.Impl.Fair.DynamicRoute
