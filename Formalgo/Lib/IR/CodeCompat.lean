import Formalgo.Lib.IR.CodeCompatBase
import Formalgo.Core.Code.Graph

/-!
# Graph `WordCodeCompat` instances (`Formalgo/Lib/IR/CodeCompat`)

LLM-generated; not checked by a human.
-/

namespace Formalgo.Lib.IR

/-- `SimpleGraph α` preserves `WordCodeCompat`. -/
instance WordCodeCompat.simpleGraph {α : Type*} [Finite α] [LinearOrder α] :
    WordCodeCompat (SimpleGraph α) :=
  WordCodeCompat.ofInj (β := α → Set α) SimpleGraph.Adj SimpleGraph.adj_injective

/-- `Digraph α` preserves `WordCodeCompat`. -/
instance WordCodeCompat.digraph {α : Type*} [Finite α] [LinearOrder α] :
    WordCodeCompat (Digraph α) :=
  WordCodeCompat.ofInj (β := α → Set α) Digraph.Adj Digraph.adj_injective

/-- `MultiDigraph α β` preserves `WordCodeCompat`. -/
instance WordCodeCompat.multiDigraph {α β : Type*} [Finite α] [LinearOrder α]
    [Finite β] [LinearOrder β] : WordCodeCompat (MultiDigraph α β) := by
  let data : MultiDigraph α β → Set α × Σ E : Set β, E → ℕ × ℕ :=
    fun G => (G.vertexSet, ⟨G.edgeSet, fun e =>
      Prod.map Code.position Code.position (G.endpoints e)⟩)
  have hinj : Function.Injective data := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
    have hpos : Function.Injective (Code.position (α := α)) := fun _ _ hab =>
      (List.idxOf_inj (by simp)).mp hab
    obtain ⟨rfl, hE⟩ := Prod.mk.inj h
    cases congrArg Sigma.fst hE
    congr 1
    exact funext fun e => hpos.prodMap hpos (congrFun (eq_of_heq (Sigma.ext_iff.mp hE).2) e)
  refine ⟨fun w G hw hG => ?_, fun w G rest hw hG => ?_⟩
  · exact WordCodeCompat.encode_eq (α := Set α × Σ E : Set β, E → ℕ × ℕ) w (data G) hw hG
  · have hd := WordCodeCompat.decode_prepend (α := Set α × Σ E : Set β, E → ℕ × ℕ)
      w (data G) rest hw hG
    have hdec : Code.decode (α := MultiDigraph α β)
        (prependStream (Code.encode (Value := BitVec w) G) rest) =
      let x := Code.decode (α := Set α × Σ E : Set β, E → ℕ × ℕ)
        (prependStream (Code.encode (Value := BitVec w) (data G)) rest)
      (Classical.epsilon fun y => data y = x.1, x.2) := rfl
    rw [hdec, hd]
    dsimp only
    congr 1
    exact hinj (Classical.epsilon_spec (p := fun y => data y = data G) ⟨G, rfl⟩)

end Formalgo.Lib.IR
