import BlockFlow.Impl.Fair.FinalizeWords.Bounds

/-! # Identify the physical input to the geometric correction -/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open CMGPrep.EndpointCells

variable {n m L d w l r : ℕ} {p : Data n m L} {a : IterationData ℚ n m}

variable (t : Postorder n m)

theorem Data.layout (p : Data n m L) (a : IterationData ℚ n m) (b : Fin n → ℚ) :
    let g := inflowSource p.G p.common (2^p.B) a.flow
    let z : Stage := ((encode (p.ε/24),encode (1/(2*p.q))),(g,1,List.ofFn (encode ∘ b)),p.side t)
    transfer (fill z) = p.prepared t a b := by
  have hm : List.replicate n 0 = SweepWords.marks (CorrectionWords.Data.mask n) := by
    simp [SweepWords.marks,CorrectionWords.Data.mask]
  have hz : List.replicate m zero = List.ofFn (encode ∘ (p.point b).total) := by
    simp [Data.point,Function.comp_def,show zero = encode 0 from rfl]
  intro g z
  have hn : vertices z = n := rfl
  have he : edges z = m := rfl
  rw [fill,hn,he,hm,hz]
  rfl

namespace Valid
variable (h : Valid p a d w l r)
include h

theorem params : Params.output (2^p.W,encode p.ε,encode p.q) =
    (encode (p.ε/24),encode (1/(2*p.q))) := by
  have hw := h.room.2.2
  have hs := h.space
  simp only [Params.output,reserve_eq h.epsilon (by omega : l+5 ≤ p.W),
    rate_eq h.quality (by omega : 2+l ≤ p.W)]

theorem ready_eq :
    ∃ b, evalRat (p.residual a) = some b ∧ ready (p.input t a) = p.prepared t a b := by
  obtain ⟨_,hw,_⟩ := h.room
  have hs := h.space
  have hv : w ≤ p.B := by unfold Trace.errBits at hw; omega
  have hd : p.D ∣ p.common := (dvd_mul_right p.D (p.ε.den*24)).trans (dvd_mul_right _ _)
  obtain ⟨b,hb,ho⟩ := BalancePass.residual p.G p.s p.t a.value a.flow
    ((h.state.2.enlarge hd).mono hv) (h.state.1.relax hd hv)
    h.common_size h.edges (by unfold Trace.errBits at hw ⊢; omega : p.B+Trace.errBits l p.B+1 ≤ p.W)
  refine ⟨b,hb,?_⟩
  have hp : Params.output (request (balance (p.input t a))) =
      (encode (p.ε/24),encode (1/(2*p.q))) := h.params
  simp only [ready,stage,hp]
  simp only [balance,Data.input,ho]
  exact Data.layout t p a b

end Valid

end BlockFlow.Impl.Fair.FinalizeWords
