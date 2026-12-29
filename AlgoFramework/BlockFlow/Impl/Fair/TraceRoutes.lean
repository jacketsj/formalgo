import BlockFlow.Impl.Fair.TraceRouting

/-!
# Uniform routing contract

Only the logarithmic dimension bound, overlap, count and incoming
width envelope are needed before the cut or demand is known.
The returned magnitude keeps the smaller, actual box allowance.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

variable {B r K : ℕ}

def Routes (W B K : ℕ) (call : RouteCall ℚ n m) : Prop :=
  ∀ {D w : ℕ} {b : Fin n → ℚ} {u : BoxData ℚ m} {c : Fin m → ℚ} (S : Vector Bool n)
    {η : ℚ}, GridSize B D → w ≤ B → Cells D w b → Box D w u → Cells D w c →
    RatWidth B η → RatRun W (call b u c S η)
      (fun y => ∀ f, y = some (.inr f) → Cells (D * Grid.rounds K) w f)

-- Sketch: All operations defining the bound are monotone natural
-- sums and products. Keep the output grid at its actual size.
theorem routes (G : Digraph n m) (rows : RowData n m L)
    (hs : ∀ S, Shape (rows.extend G S) l r)
    (hn : n ≤ 2 ^ l) (hm : m ≤ 2 ^ l) (hk : K ≤ 2 ^ l)
    (hw : routeBits B l B B r K ≤ W) :
    Routes W B K (routingM G rows K) := by
  intro D w b u c S η hd h hb hu hc he
  refine routing G rows S (hs S) hb hu hc he hd hn hm hk (le_trans ?_ hw)
  unfold routeBits weightBits responseBits paramBits inverseBits growth errBits
  gcongr

end BlockFlow.Impl.Fair.Trace
