import BlockFlow.Impl.Fair.ResidualPrepWord
import BlockFlow.Impl.Fair.ResidualScanExact

/-! # Link the residual box with the current cut value -/

namespace BlockFlow.Impl.Fair.ResidualPrep
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open ResidualBoxWords (input model)

variable {n m d w v l W D : ℕ} (G : Digraph n m) (S : Vector Bool n)
  (c f : Fin m → ℚ) (θ : ℚ)

theorem scan_input (hc : ∀ i, RatWidth v (c i)) (hf : ∀ i, RatWidth v (f i))
    (ht : RatWidth v θ) (hv : 1 ≤ v) (hW : Registers.width v 4 ≤ W) :
    (request (input G S c f θ (2^W))).1 = ResidualScan.input G (model G S c f θ) S W := by
  rw [request,ResidualBoxWords.output_eq G S c f θ hc hf ht hv
    (Nat.pow_le_pow_right (by decide) hW)]
  simp only [place,input,ProgressWords.input,CMGPrep.EndpointCells.graphEdges,List.length_ofFn]
  rfl

def value := ResidualScan.value G (model G S c f θ) S

structure Bounds (D d l w v W : ℕ) : Prop where
  capacity : Trace.Cells D w c
  flow : Trace.Cells D w f
  parameter : RatWidth v θ
  grid : GridSize d D
  count : m ≤ 2^l
  common : d+w+1 ≤ v
  localWidth : Registers.width v 4 ≤ W
  scanWidth : d+(l+(w+1))+1 ≤ W

namespace Bounds
variable {c f θ} (h : Bounds c f θ D d l w v W)
include h

theorem box : Trace.Box D (w+1) (model G S c f θ) :=
  (Trace.box G h.capacity h.flow h.grid h.parameter S le_rfl).post _
    (ResidualBoxWords.source G S c f θ)

theorem gridValue : GridValue D (l+(w+1)) (value G S c f θ) :=
  (Trace.residual G (h.box G S) S h.grid h.count h.scanWidth).post _
    (ResidualScan.source G _ S)

theorem scan :
    (request (input G S c f θ (2^W))).1 = ResidualScan.input G (model G S c f θ) S W :=
  scan_input G S c f θ (fun i => ((h.capacity i).width h.grid).mono h.common)
    (fun i => ((h.flow i).width h.grid).mono h.common) h.parameter
    (by have := h.common; omega) h.localWidth

theorem exact_output : output (input G S c f θ (2^W)) =
    (encode (value G S c f θ),List.ofFn (BoxWords.edge G (model G S c f θ)),
      input G S c f θ (2^W)) := by
  rw [output,h.scan G S,ResidualScan.exact_output G _ S (h.box G S) h.grid h.count h.scanWidth]
  rfl

theorem price : work (input G S c f θ (2^W)) = m * (120*(W+1)+401) + 42 := by
  rw [work,h.scan G S,ResidualScan.price,ResidualBoxWords.price]
  ring

end Bounds

end BlockFlow.Impl.Fair.ResidualPrep
