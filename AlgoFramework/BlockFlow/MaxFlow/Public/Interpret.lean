import BlockFlow.MaxFlow.Public.Cut
import BlockFlow.MaxFlow.Public.Measure
import BlockFlow.MaxFlow.Public.Count

/-! # Public interpretation of the sparse output

The mathematical network has exactly the same edge indices as
the instance supplied to the verifier. Reading the emitted cut
labels therefore reproduces its source set on the original vertices.
-/
namespace BlockFlow.MaxFlow.Public
open Formalgo Formalgo.Algorithms.MaxFlow Formalgo.Lib.IR

def instanceOf (G : Network) : Input :=
  ⟨G.n,G.m,⟨G.tail,G.head⟩,G.capacity,G.source,G.sink,G.distinct⟩

theorem code {r} (x : Trial r) : x.data = raw (instanceOf x.graph) (List.ofFn x.bits) := rfl

theorem compatible (r : Network → ℕ) : WordCodeCompat (Trial r) :=
  WordCodeCompat.ofInj Trial.data Trial.data_injective

-- Sketch: Membership in the compacted output list is precisely
-- membership in the source side read by the verifier.
theorem labels_eq (P : Input) (y : Return.Output) (h : Return.Shape P y) :
    (Finset.univ.filter fun v : Fin P.n => v.val ∈ (Cut.output y).2.2.2) =
      (Return.answer P y).cut := by
  have hl : y.2.2.2.1.length ≤ y.2.2.2.2.length := by
    rw [h.2.1,h.2.2]
    exact P.activeVertices_size
  ext v
  simp only [Return.answer,Return.side,Finset.mem_filter,Finset.mem_univ,true_and]
  exact Cut.mem y.2.2.2.2 y.2.2.2.1 hl v.val

theorem optimal (G : Network) (y : Return.Output) (h : Return.Shape (instanceOf G) y)
    (hs : (instanceOf G).MaxFlowSolved (Return.answer (instanceOf G) y)) :
    G.optimal (Cut.output y).2.1 (Cut.output y).2.2.1 (Cut.output y).2.2.2 := by
  let P := instanceOf G
  let o := Return.answer P y
  change y.2.2.1.length = P.m ∧ P.IsMaxFlow o.flow ∧ P.value o.flow = o.value ∧
    P.IsMinCut (Finset.univ.filter fun v : Fin P.n => v.val ∈ (Cut.output y).2.2.2) ∧
    P.cutCapacity (Finset.univ.filter fun v : Fin P.n => v.val ∈ (Cut.output y).2.2.2) = o.value
  refine ⟨h.1, hs.1, hs.2.1, ?_⟩
  exact (labels_eq P y h).symm ▸ (show P.IsMinCut (Return.answer P y).cut ∧
    P.cutCapacity (Return.answer P y).cut = o.value from hs.2.2)

theorem valid {r} (bad : Trial r → Prop) (x : Trial r) (y : Return.Output)
    (h : Return.Shape (instanceOf x.graph) y)
    (hs : ∀ o, Return.result (instanceOf x.graph) y = some o →
        (instanceOf x.graph).MaxFlowSolved o)
    (hb : Return.result (instanceOf x.graph) y = none → bad x) :
    (maximumFlow r bad).valid x (Cut.output y) := by
  by_cases hy : y.1 = 1
  · exact Or.inl ⟨if_pos hy,optimal _ _ h (hs _ (if_pos hy))⟩
  · exact Or.inr ⟨if_neg hy,hb (if_neg hy)⟩

end BlockFlow.MaxFlow.Public
