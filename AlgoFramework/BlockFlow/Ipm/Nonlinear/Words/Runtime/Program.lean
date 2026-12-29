import BlockFlow.Ipm.Nonlinear.Words.Runtime.Run
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Install

/-! # One installed trial schedule

The integer controls are explicit inputs. The proof checks them
against the schedule once, independently of all draws. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} [NeZero D] {t : Trial S D K}

open Engine.Independent Engine.Stochastic BlockFlow.Gen BlockFlow.Algo

structure Program where
  p : ℕ
  q : ℕ
  grid : ℕ
  layout : Layout
  initial : Reset.Input
  fuel : ℕ
  threshold : ℕ
  table : PriceTable
  block : BlockHandler
  residuals : FinalCheck.Provider

def Program.test (p : Program) := FinalCheck.check p.layout p.threshold p.residuals

def Program.execute (p : Program) (gs : List (Fin K → Draw D)) : Option Mutable :=
  ((handlers p.table p.grid p.block).run p.layout p.p p.q p.initial p.fuel p.test gs).map Subtype.val

structure Installed (t : Trial S D K) (p : Program) : Prop where
  prices : p.p = S.p
  blocks : p.q = S.q
  sampling : 2^t.sampleBits ≤ p.grid
  prediction : 2^t.predictBits ≤ p.grid
  fuel : p.fuel = Cap.limit K (2/t.k)
  threshold : p.threshold = FinalCheck.threshold t p.grid
  table : p.table.Rep t p.grid
  config : Config (t.grid p.grid sampling) p.grid p.layout
  initial : InitialData (t.grid p.grid sampling) p.grid p.layout p.initial
  block : BlockReady (t.grid p.grid sampling) p.grid p.layout p.block
  residuals : FinalCheck.Accurate (t.grid p.grid sampling) p.grid p.layout
    (CacheRep (t.grid p.grid sampling) p.grid) p.residuals

variable {p : Program}

omit [NeZero D] in
theorem Installed.sound (h : Installed t p) (gs : List (Fin K → Draw D)) {y : Mutable}
    (hy : p.execute gs = some y) : Passes S t.η (observe S p.grid y) := by
  have hf := handlers_correct t h.sampling h.prediction h.table h.config h.block
  obtain ⟨hx,hz⟩ := h.initial.reset h.config.positive
  unfold Program.execute Program.test at hy
  rw [h.prices,h.blocks,h.threshold] at hy
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact hf.sound h.config ⟨hx,by rw [hz]; exact S.lo_neg⟩ h.residuals gs p.fuel hv

theorem Installed.almost (h : Installed t p) (r : ℕ) :
    Almost ((tapePMF (Law.uniform (Fin K → Draw D)) (2*r)).map p.execute)
      (fun o => o ≠ none) (ENNReal.ofReal ((1/4 : ℝ)^r)) := by
  have hf := handlers_correct t h.sampling h.prediction h.table h.config h.block
  obtain ⟨hx,hz⟩ := h.initial.reset h.config.positive
  have ha := hf.almost h.config hx hz h.residuals r
  unfold Almost Program.execute Program.test
  rw [h.prices,h.blocks,h.fuel,h.threshold,PMF.toOuterMeasure_map_apply]
  unfold Almost at ha
  rw [PMF.toOuterMeasure_map_apply] at ha
  simpa only [Set.preimage_setOf_eq,ne_eq,Option.map_eq_none_iff] using ha

end BlockFlow.Ipm.Nonlinear.Words.Runtime
