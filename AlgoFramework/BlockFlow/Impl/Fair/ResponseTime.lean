import BlockFlow.Impl.Fair.ResponseSize

/-! The full controller charges linear work per arithmetic bit
over the graph, rows and actual transpose membership payload. -/

namespace BlockFlow.Impl.Fair.ResponseWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open Formalgo Formalgo.Lib.IR MachineKit.Control

variable {n m L d w l D W : ℕ} (G : Digraph n m) (u : BoxData ℚ m) (b : Fin n → ℚ)
    (ms : Vector (List (Fin L)) n) (z : Fin L → ℚ × ℚ) (inv : Fin L → ℚ)

theorem route_price (m n : ℕ) (hd : GridSize d D) (hm : m ≤ 2 ^ l)
    (hw : d + Trace.errBits l w + 1 ≤ W) :
    Route.price m n n (2^W) (2^(gridWidth D (m * (2 * 2^w)))) D ≤
      220 * (W+1) * (m+n+1) := by
  have hg := BalanceWords.endpoint_width hd hm hw
  have hD := hd.2.trans (Nat.pow_le_pow_right (by decide) (show d ≤ W by omega))
  have hl : D.log2 ≤ W := by
    have ht := (Nat.le_log2 (pow_ne_zero W (by decide : (2:ℕ) ≠ 0))).mpr
        ((Nat.log2_self_le hd.1.ne').trans hD)
    simpa only [Nat.log2_two_pow] using ht
  have hc : Rank.ceiling (2 ^ W) = 2 ^ (W+W+W+1) := by
    simp only [Rank.ceiling,pow_add]
    ring
  unfold Route.price
  rw [BalanceWords.guard_work,BalanceWords.guard_work,hc,Nat.log2_two_pow]
  nlinarith [Nat.mul_le_mul_left m hg, Nat.mul_le_mul_left n hl]

-- Sketch: The total for the signed potential already includes the
-- transpose and signed weight input. Add the new static fields once.
theorem total_le (hd : GridSize d D) (hm : m ≤ 2 ^ l) (hw : d + Trace.errBits l w + 1 ≤ W) :
    total work (input G u b ms z inv D w W) ≤
      360 * (W+1) * (m+n+L+Buckets.size ms+1) := by
  have h := PotentialWords.total_eq ms z inv (2^W)
  change PotentialWords.work (PotentialWords.pack ms z inv (2^W)) +
    (Code.encode (Value := Nat) (PotentialWords.pack ms z inv (2^W))).length + 1 = _ at h
  have hg : Guard.work (2^W,0,zero,zero) = 24*(W+1)+71 := by
    have := BalanceWords.guard_work W
    omega
  rw [PotentialWords.code_length,hg] at h
  change work (input G u b ms z inv D w W) +
    (Code.encode (Value := Nat) (input G u b ms z inv D w W)).length + 1 ≤ _
  rw [code_length]
  have hn : count (input G u b ms z inv D w W) = n := rfl
  rw [work,hn]
  simp only [input,params,RouteWords.params,List.length_ofFn]
  nlinarith [route_price m n hd hm hw]

end BlockFlow.Impl.Fair.ResponseWords
