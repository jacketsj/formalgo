import BlockFlow.MaxFlow.Bridge.WordFlow
import BlockFlow.Algo.BoundedPublicFlow
import BlockFlow.Impl.Finite.StageWords.Controller.NumericalReplay

/-! # The numerical controller supplies the public candidate

Specialize the indexed search to the normalized graph, the
public failure exponent with its two powers of slack, and the
fixed outer grid. The last tape index is discarded only after
replaying the entire search.
-/
namespace BlockFlow.MaxFlow.WordFlow

open Engine BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords.Controller
open BlockFlow.MaxFlow.Input

variable (P : BlockFlow.MaxFlow.Input)

theorem proposal_flow (z : Option (Proposal P.m) × Nat) :
    flow (Search.proposalWords P z) = P.sendFlow z.1 := by
  rcases z with ⟨_|⟨v,f⟩,i⟩
  · rfl
  change (v,List.ofFn (fun e : Fin P.m => f[e.val])) = (v,f.toList)
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

def input (a C : Nat) (xs : List (Fin 2)) : Raw :=
  (Check.graph P,(a+2,240,C),xs.map Fin.val)

theorem request_eq (a C : Nat) (xs : List (Fin 2)) :
    request (input P a C xs) =
      ((a+2,240,C),Check.graph P.normalized,xs.map Fin.val) := by
  unfold request input
  dsimp only
  rw [Pack.pack_graph]

variable (a C : Nat) (xs : List (Fin 2))

def Realizes (call : Call) : Prop :=
  flow (call (request (input P a C xs))) = P.candidate boundedProvider a xs

theorem numerical_realizes (graph : Refine.GraphCall)
    (hg : Refine.GraphCall.RealizesAt P.normalized graph (a+2,240,C))
    (hC : 2^(globalCapBits (a+2) (scaleBits P.normalized.decisionScale) 240) ≤ C)
    (D d : Nat) (hmetric : StepMetric (Refine.output graph) D d)
    (htape : NumericalController.bits P.normalized (a+2) ≤ xs.length) :
    Realizes P a C xs (NumericalController.output graph D d) := by
  have hout := NumericalController.output_source P.normalized _ P.normalized.endpoints_eq
    _ P.normalized.capacities_eq P.normalized_positive graph (a+2,240,C) le_rfl hg hC
    D d hmetric (xs.map Fin.val) (by rw [List.length_map]; exact htape)
  rw [Realizes,request_eq,hout,proposal_flow,BinaryReplay.run_map]
  dsimp only
  rw [BinaryReplay.run_bits]
  rfl

-- Sketch: Raw verification and the metric-gated public
-- operation decode to the same option, including on rejection.
theorem result_eq {call : Call} (h : Realizes P a C xs call) :
    Return.result P (output call (input P a C xs)) =
      P.publicAnswer boundedProvider stages a xs := by
  rw [output,h,publicAnswer,publicTape_eq P boundedProvider a xs stages_valid,
      Return.gated_eq stages_valid]
  rfl

end BlockFlow.MaxFlow.WordFlow
