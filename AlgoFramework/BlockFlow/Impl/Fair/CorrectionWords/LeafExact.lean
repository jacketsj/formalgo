import BlockFlow.Impl.Fair.CorrectionWords.Leaf
import BlockFlow.Impl.Fair.CorrectionWords.Exact
import BlockFlow.Impl.Fair.ForestWords.RouteExact

/-! # The guarded forest leaf returns the exact accumulated correction -/

namespace BlockFlow.Impl.Fair.CorrectionWords.Leaf
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Impl.Finite.RationalService (guard_add)

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

variable (t : Postorder n m)

def order := BlockFlow.Gen.ForestRoute.Words.postorderWords t

def decode (y : Option (Fin m → ℚ)) (s : Output) :=
  match y with
  | none => s.1 = 0
  | some f => s = (1,List.ofFn (encode ∘ f))

theorem ready_eq :
    ready (p.start a 0,order t) =
      (ForestWords.Route.sourceInput p.graph t a.demand (2^p.W),
        2^p.W,m,List.ofFn (encode ∘ a.total)) := by
  simp only [ready,Data.start,Data.mask_length,Data.edge_length]
  rfl

-- Sketch: The leaf uses only the mass allowance for the postorder
-- transfers. The final sum spends one extra magnitude bit.
theorem sum_eq (h : Room p a D d w l 0) (v : Valid p l r)
    {f : Fin m → ℚ} (hf : Trace.Cells D (l+w) f) :
    (ZipFold.output ((2^p.W,m,1,List.ofFn (encode ∘ f)),1,List.ofFn (encode ∘ a.total))).2 =
      (1,List.ofFn (encode ∘ (a.total + f))) := by
  obtain ⟨hd,hw⟩ := h.room
  have hs := v.space
  apply ZipFold.output_of_run
  intro i
  have ha := (h.total i).mono (Nat.le_add_left w l)
  exact guard_add ((ha.width h.grid).mono (by omega)) (((hf i).width h.grid).mono (by omega))
    (((ha.add (hf i)).width h.grid).mono (by omega))

theorem exact_leaf (h : Room p a D d w l 0) (v : Valid p l r) :
    ∃ f, p.answer a 0 t = some (some f) ∧
      output (p.start a 0,order t) = (1,List.ofFn (encode ∘ f)) := by
  obtain ⟨hd,hw⟩ := h.room
  have hs := v.space
  obtain ⟨z,hz,ho,hf⟩ := ForestWords.Route.output_source p.graph t a.demand h.demand
    h.grid v.vertices (Nat.pow_le_pow_right (by decide) (by omega : d+(l+w)+2 ≤ p.W))
  refine ⟨a.total+Method.readVector z.value,?_,?_⟩
  · rw [Data.answer,Data.source,correctLoopM,evalRat_bind,hz]
    rfl
  · rw [output,if_pos (show useTree (p.start a 0,order t) from rfl),complete,sumRequest,
      ready_eq,ho]
    exact sum_eq h v hf

theorem exact_result {y : Loop.State} (h : Result p a D l j y) (v : Valid p l r) :
    ∃ z, p.answer a j t = some z ∧ decode z (output (y,order t)) := by
  rcases h with ⟨hs,he⟩ | ⟨b,d',w',rfl,hb,he⟩
  · rw [he,output,if_neg (show ¬useTree (y,order t) from hs)]
    exact ⟨none,rfl,rfl⟩
  · obtain ⟨f,hf,ho⟩ := exact_leaf t hb v
    rw [he]
    exact ⟨some f,hf,ho⟩

end BlockFlow.Impl.Fair.CorrectionWords.Leaf
