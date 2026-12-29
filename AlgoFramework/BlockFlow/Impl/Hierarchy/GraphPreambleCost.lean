import BlockFlow.Impl.Hierarchy.GraphPreambleExact
import BlockFlow.Impl.Hierarchy.ControlCost

/-! Explicit sparse preamble cost. The sign tape and index travel
in a retained payload, so local work depends only on the graph,
the public controls and the raw numerator widths. Encoding an
external raw input additionally pays for every supplied tape word. -/
namespace BlockFlow.Impl.Hierarchy.GraphPreambleWords

open Engine Engine.Library MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Approx.Level BlockFlow.Impl.Level

variable {N M : Nat} (G : Digraph N M)

theorem source_work_le {B r ell S W w : Nat} (u : Fin M → Nat) (xs : List Nat) (i : Nat)
    (ha : ControlWords.Adequate (N,M,B,r,ell,S,2^W))
    (hz : 2^(25*ell) ≤ 2^w) (hS : S ≤ 2^w) (hn : N ≤ 2^w) (hm : M ≤ 2^w)
    (hu : ∀ e, u e ≤ 2^w) :
    work (sourceInput G B r ell S (2^W) u xs i) ≤
      14*W+2*w+56*logCount B+42*Nat.clog 2 (r+8)+2*roundBound B r+671+
        520*(N+M+1)*(w+1) := by
  let x := sourceInput G B r ell S (2^W) u xs i
  have hc := ControlWords.output_source ha
  change ControlWords.output (controlInput x)=_ at hc
  have hctrl := ControlWords.source_total_le ha hS
  have hg := GraphInputWords.source_work_le G u hz hS hn hm hu
  change 1+ControlWords.work (controlInput x)+GraphInputWords.work (graphPrepare (controlled x)).1+2 ≤ _
  unfold controlled graphPrepare
  rw [hc]
  change 1+ControlWords.work (N,M,B,r,ell,S,2^W)+
    GraphInputWords.work (GraphInputWords.sourceInput G (2^(25*ell)) S u)+2 ≤ _
  change ControlWords.work (N,M,B,r,ell,S,2^W)+7+1 ≤ _ at hctrl
  have h1 : 500*(N+M+1)*(w+1) ≤ 520*(N+M+1)*(w+1) := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 500 ≤ 520))
  omega

theorem source_total_le {B r ell S W w : Nat} (u : Fin M → Nat) (xs : List Nat) (i : Nat)
    (ha : ControlWords.Adequate (N,M,B,r,ell,S,2^W))
    (hz : 2^(25*ell) ≤ 2^w) (hS : S ≤ 2^w) (hn : N ≤ 2^w) (hm : M ≤ 2^w)
    (hu : ∀ e, u e ≤ 2^w) :
    total work (sourceInput G B r ell S (2^W) u xs i) ≤
      14*W+2*w+56*logCount B+42*Nat.clog 2 (r+8)+2*roundBound B r+683+
        523*(N+M+1)*(w+1)+xs.length := by
  have h := source_work_le G u xs i ha hz hS hn hm hu
  unfold total
  rw [source_length]
  have h1 := Nat.mul_le_mul_left (3*(N+M+1)) (show 1 ≤ w+1 by omega)
  rw [Nat.mul_one] at h1
  rw [show 523*(N+M+1)*(w+1)=
      520*(N+M+1)*(w+1)+3*(N+M+1)*(w+1) by ring]
  omega

end BlockFlow.Impl.Hierarchy.GraphPreambleWords
