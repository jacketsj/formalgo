import BlockFlow.Impl.Fair.FinalizeWords.Correction

/-! # Exact rational finalization, including the cut branch -/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open CMGPrep.EndpointCells

variable {n m L d w l r : ℕ} {p : Data n m L} {a : IterationData ℚ n m}

variable (t : Postorder n m)

theorem Data.source_eq {b : Fin n → ℚ} (hb : evalRat (p.residual a) = some b)
    {z : Option (Fin m → ℚ)}
    (hz : evalRat (p.corr.source (p.point b) (Data.depth m) t) = some z) :
    evalRat (p.source t a) = some (z.map (Rescale.result p.ε a.flow)) := by
  unfold Data.residual Data.G Data.target at hb
  simp only [Data.source,finalizeM,evalRat_bind,BalancePass.source,Option.bind_some,
    hb,evalRat_ask,replyRat,correctFlowM]
  change (evalRat (p.corr.source (p.point b) (Data.depth m) t)).bind _ = _
  rw [hz,Option.bind_some]
  cases z with
  | none => rfl
  | some f =>
    simp only [evalRat_bind,Rescale.source]
    rfl

namespace Valid
variable (h : Valid p a d w l r)
include h

theorem exact_output :
    ∃ z, evalRat (p.source t a) = some z ∧ CorrectionWords.Leaf.decode z (output (p.input t a)) := by
  obtain ⟨b,hb,hi⟩ := h.ready_eq t
  obtain ⟨z,hz,ho⟩ := CorrectionWords.Full.exact_answer t (h.corr_room hb) h.corr_valid rfl
  refine ⟨_,Data.source_eq t hb hz,?_⟩
  rw [output,hi,result,finish]
  cases z with
  | none =>
    have hn : ¬ok (corrected (p.prepared t a b)) := by
      change (CorrectionWords.Full.output (CorrectionWords.Full.input t p.corr
        (p.point b) (Data.depth m))).1 ≠ 1
      exact ne_of_eq_of_ne (show _ = 0 from ho) Nat.zero_ne_one
    rw [if_neg hn]
    rfl
  | some f =>
    have he : corrected (p.prepared t a b) = ((1,List.ofFn (encode ∘ f)),p.held a) :=
      Prod.ext ho rfl
    rw [he,if_pos (show ok ((1,List.ofFn (encode ∘ f)),p.held a) from rfl)]
    change (1,Rescale.output (Rescale.input p.ε a.flow f p.W)) =
      (1,List.ofFn (encode ∘ Rescale.result p.ε a.flow f))
    rw [h.rescale (h.correction t hb hz)]

end Valid

end BlockFlow.Impl.Fair.FinalizeWords
