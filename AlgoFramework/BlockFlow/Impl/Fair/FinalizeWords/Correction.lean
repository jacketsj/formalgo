import BlockFlow.Impl.Fair.FinalizeWords.Layout

/-! # Preserve the small grid of the source correction

The source uses the initial residual grid and one factor at
each depth. Its output fits the common grid used for rescaling.
-/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open CMGPrep.EndpointCells

variable {n m L d w l r : ℕ} {p : Data n m L} {a : IterationData ℚ n m}

variable (t : Postorder n m)

namespace Valid
variable (h : Valid p a d w l r)
include h

theorem correction {b : Fin n → ℚ} (hb : evalRat (p.residual a) = some b)
    {f : Fin m → ℚ}
    (hf : evalRat (p.corr.source (p.point b) (Data.depth m) t) = some (some f)) :
    Trace.Cells p.common p.B f := by
  let W := Trace.routeBits p.B l p.B p.B r p.k + (4*p.B+6)
  have hr : Trace.Routes W p.B p.k p.corr.directed :=
    Trace.routes (B := p.B) p.G p.rows h.shape h.vertices h.edges h.rounds
      (Nat.le_add_right _ _)
  have hv := h.magnitude
  unfold Trace.finalBits at hv
  have hg := h.corr_room hb
  have ht := Trace.correctLoop p.graph t hr h.corr_valid.eta h.vertices h.edges h.rounds
    (Nat.le_add_left _ _) (Data.depth m) h.scaled hg.demand h.seed_size h.denominator
    (by omega)
  exact (ht.post _ hf f rfl).relax (dvd_refl _) (by omega)

theorem rescale {f : Fin m → ℚ} (hf : Trace.Cells p.common p.B f) :
    Rescale.output (Rescale.input p.ε a.flow f p.W) =
      List.ofFn (encode ∘ Rescale.result p.ε a.flow f) := by
  obtain ⟨_,hw,hl⟩ := h.room
  unfold Trace.errBits at hw
  have hs := h.space
  have hd : p.D ∣ p.common := (dvd_mul_right p.D (p.ε.den*24)).trans (dvd_mul_right _ _)
  exact Rescale.exact_output _ _ _ h.epsilon (h.state.1.relax hd (by omega)) hf
    h.common_size (by omega)

end Valid

end BlockFlow.Impl.Fair.FinalizeWords
