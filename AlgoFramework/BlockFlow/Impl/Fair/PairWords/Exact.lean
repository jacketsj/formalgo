import BlockFlow.Impl.Fair.PairWords.Link

/-! # A single execution matches the represented fair-pair source -/

namespace BlockFlow.Impl.Fair.PairWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable {n m L d w l r v : ℕ} {p : Data n m L}

def decode (y : Option (Vector Bool n × (Fin m → ℚ))) (s : Output) : Prop :=
  match y with
  | none => s.1 = 0
  | some (X,f) => s = (1,SweepWords.marks X,List.ofFn (encode ∘ f))

theorem Link.source_eq {a : IterationData ℚ n m} {z : Charged (Postorder n m)}
    (h : Link p a z) {u : Option (Fin m → ℚ)}
    (hu : evalRat (p.last.source z.value a) = some u) :
    evalRat p.source = some (u.map fun f => (a.cut,f)) := by
  rw [Data.source,pairMWith,evalRat_bind,h.params,Option.bind_some,evalRat_bind]
  change (evalRat p.iterate).bind _ = _
  rw [h.iterate,Option.bind_some]
  simp only [evalRat_bind,h.forest,Option.bind_some]
  change (evalRat (p.last.source z.value a)).bind _ = _
  rw [hu,Option.bind_some]
  cases u <;> rfl

theorem Valid.exact_output (h : Valid p d w l r v) :
    ∃ y, evalRat p.source = some y ∧ decode y (output p.input) := by
  obtain ⟨a,z,hl⟩ := h.link
  obtain ⟨u,hu,ho⟩ := (h.last hl.iterate).exact_output z.value
  refine ⟨_,hl.source_eq hu,?_⟩
  rw [output,hl.ready_eq,finish]
  cases u with
  | none => exact ho
  | some f =>
    simp only [CorrectionWords.Leaf.decode] at ho
    rw [ho]
    rfl

end BlockFlow.Impl.Fair.PairWords
