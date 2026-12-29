import BlockFlow.Impl.Fair.ResponseExact
import BlockFlow.Impl.Fair.BalanceCost
import BlockFlow.Impl.Fair.PotentialSize
import BlockFlow.Impl.Fair.ResponseCost

/-! The complete response input contains the box and its endpoint pairs
in two read layouts, the demand, signed weights and sparse transpose. -/

namespace BlockFlow.Impl.Fair.ResponseWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (width_fits)
open CMGPrep.EndpointCells

variable {n m L d w l D k v W : ℕ} (G : Digraph n m) (u : BoxData ℚ m) (b : Fin n → ℚ)
    (ms : Vector (List (Fin L)) n) (z : Fin L → ℚ × ℚ) (inv : Fin L → ℚ)

theorem static_length (D w W : ℕ) :
    (Code.encode (Value := Nat) (params G u b D w W)).length = 10*m + 3*n + 7 := by
  let B := 2^(gridWidth D (m * (2 * 2^w)))
  change (Code.encode (Value := Nat) (List.ofFn (BoxWords.edge G u)) ++
    ([2^W] ++ ([B] ++ ([D] ++ (Code.encode (Value := Nat) (graphEdges G) ++
      (Code.encode (Value := Nat) (List.ofFn (encode ∘ b)) ++ [0])))))).length = _
  simp only [List.length_append,List.length_cons,List.length_nil]
  rw [WordMetric.listLength _ (k := 8) (fun _ => rfl),
      WordMetric.listLength _ (k := 2) (fun _ => rfl),
      WordMetric.listLength _ (k := 3) (fun _ => rfl)]
  simp only [graphEdges,List.length_ofFn]
  omega

theorem code_length (D w W : ℕ) :
    (Code.encode (Value := Nat) (input G u b ms z inv D w W)).length =
      9*L + 5*n + 10*m + Buckets.size ms + 14 := by
  change (Code.encode (Value := Nat) (PotentialWords.pack ms z inv (2^W)) ++
    Code.encode (Value := Nat) (params G u b D w W)).length = _
  rw [List.length_append,PotentialWords.code_length,static_length]
  omega

-- Sketch: Endpoint indices fit the vertex count. Encode the same
-- graph twice and pay for both layouts in the total code length.
theorem static_fits (hu : Trace.Box D w u) (hb : Trace.Cells D w b) (hd : GridSize d D)
    (hn : n ≤ 2 ^ W) (hm : m ≤ 2 ^ l) (hw : d + Trace.errBits l w + 1 ≤ W) :
    WordMetric.Fits (2 ^ W) (params G u b D w W) := by
  have hg := BalanceWords.endpoint_width hd hm hw
  unfold Trace.errBits at hw
  have hM := hm.trans (Nat.pow_le_pow_right (by decide) (show l ≤ W by omega))
  have hd' := hd.2.trans (Nat.pow_le_pow_right (by decide) (show d ≤ W by omega))
  have hr {q : ℚ} (hq : GridValue D w q) : WordMetric.Fits (2 ^ W) (encode q) :=
    WordMetric.ratio (width_fits ((hq.width hd).mono (by omega : d+w+1 ≤ W))) le_rfl
  have hi (i : Fin n) := WordMetric.nat (i.isLt.le.trans hn)
  unfold params RouteWords.params graphEdges
  refine WordMetric.prod (WordMetric.ofFn hM ?_)
    (WordMetric.prod (WordMetric.nat le_rfl)
      (WordMetric.prod (WordMetric.nat (Nat.pow_le_pow_right (by decide) hg))
        (WordMetric.prod (WordMetric.nat hd') (WordMetric.prod
          (WordMetric.ofFn hM (fun i => WordMetric.prod (hi (G.tail i)) (hi (G.head i))))
          (WordMetric.prod (WordMetric.ofFn hn (fun i => hr (hb i)))
            (WordMetric.list (by simp) (by simp)))))))
  exact fun i => WordMetric.prod (hi (G.tail i)) (WordMetric.prod (hi (G.head i))
    (WordMetric.prod (hr (hu.1 i)) (hr (hu.2 i))))

theorem metric (hu : Trace.Box D w u) (hb : Trace.Cells D w b) (hd : GridSize d D)
    (hn : n ≤ 2 ^ W) (hm : m ≤ 2 ^ l) (hw : d + Trace.errBits l w + 1 ≤ W)
    (hz : ∀ i, Trace.Pair k (z i)) (hi : ∀ i, RatWidth v (inv i)) (hk : k+k+1+v ≤ W)
    (hL : L ≤ 2 ^ W) (hs : Buckets.size ms ≤ 2 ^ W) :
    inputMetric (input G u b ms z inv D w W) ≤ 2 ^ (W + 6) := by
  have hp := PotentialWords.metric ms z inv hz hi (by omega : k ≤ W) (by omega) hn hL hs
  apply WordMetric.metric_le
  · refine WordMetric.prod ?_ ?_
    · exact fun a ha => (WordMetric.fits_metric (PotentialWords.pack ms z inv (2^W)) a ha).trans
        (hp.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact fun a ha => (static_fits G u b hu hb hd hn hm hw a ha).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
  · unfold Trace.errBits at hw
    have := hm.trans (Nat.pow_le_pow_right (by decide) (show l ≤ W by omega))
    have := Nat.one_le_pow W 2 (by decide)
    rw [code_length,pow_add]
    omega

end BlockFlow.Impl.Fair.ResponseWords
