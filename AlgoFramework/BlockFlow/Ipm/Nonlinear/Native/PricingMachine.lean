import BlockFlow.Ipm.Nonlinear.Native.PricingRun
import BlockFlow.Ipm.Nonlinear.Native.PricingLayoutInput
import Engine.NativeRealTriple

/-! # Close the price checker with standard list I/O and a halt

The packet's first cell is reserved for the list length and is
preserved by the calculation. The last eight instructions write
the objective, computed lower bound and rejection bit. -/
namespace BlockFlow.Ipm.Nonlinear.Native.Pricing

open Engine NativeReal IndexedExpr
open Applications Applications.Circuit.Reverse.Native
open Gen.Curvature

def checker := (code 1).thenDo (Packet.writeTriple 59)

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ) (y : Fin I.n → ℝ)
    (ε δ : ℝ)

def packet : List ℝ := (source I c f y ε δ 1).tail

theorem packet_length : (packet I c f y ε δ).length = payloadLength I c := by
  rw [packet,List.length_tail,source_length_payload]
  omega

theorem initial :
    Packet.coding.encode (packet I c f y ε δ) = Loads.memory (source I c f y ε δ 1) := by
  rw [Packet.initial,packet_length]
  have h := read_prefix I c f y ε δ 1 0 (by decide)
  have hlen := source_length_payload I c f y ε δ 1
  unfold Loads.memory at h
  unfold packet
  cases he : source I c f y ε δ 1 with
  | nil => rw [he] at hlen; simp at hlen; omega
  | cons a xs =>
    rw [he] at h
    change a = (payloadLength I c : ℝ) at h
    rw [← h]
    rfl

noncomputable def answer (I : BlockInstance) (f : Fin I.m → ℝ) (y : Fin I.n → ℝ)
    (ε δ : ℝ) : Packet.Triple :=
  let obj := I.objective f
  let lb := I.lowerBound f y
  (obj,lb,if (1+ε)*lb+δ < obj then 1 else 0)

theorem machine_check (hc : c.SafeAtZero) (he : c.cost = I.totalCost)
    (hx : I.load f ∈ posOrthant) :
    Formalgo.Outputs (Packet.algorithm checker) machine.semantics
      (packet I c f y ε δ) (answer I f y ε δ) ∧
    Formalgo.HaltsWithin (Packet.algorithm checker) machine.semantics
      (packet I c f y ε δ) (117*I.m+30*I.J+189*c.size+32) := by
  obtain ⟨u,k,hk,hu,hr,hf⟩ := (inputAt I c f y ε δ 1).runs hc he hx
  have hb : 65 ≤ baseAddress I 1 := by
    unfold baseAddress priceAddress edgeAddress
    omega
  have hz : u.read 0 = (payloadLength I c : ℝ) := by
    refine (hf 0 ?_).trans (read_prefix I c f y ε δ 1 0 (by decide))
    simp only [writes,Objective.writes,Loads.plan,Scatter.Plan.writeSet,
      region,Certificate.plan,Certificate.output,finishWrites,Segment.contains,
      scratch,RegisterProgram.reserved,Objective.registers]
    omega
  obtain ⟨v,hv,hd⟩ := Packet.writeTriple_runs 59 _ u (by unfold payloadLength; omega) hz
  have hw : checker.Runs sem (Packet.coding.encode (packet I c f y ε δ)) v (k+8) := by
    rw [initial]
    exact hu.thenDo hv
  have hout : Packet.coding.decode v = answer I f y ε δ := by
    rw [hd]
    exact Prod.ext hr.objective (Prod.ext hr.lower hr.rejected)
  rw [← hout]
  exact Packet.run hw (by omega)

end BlockFlow.Ipm.Nonlinear.Native.Pricing
