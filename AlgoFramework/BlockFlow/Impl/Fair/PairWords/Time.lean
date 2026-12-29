import BlockFlow.Impl.Fair.PairWords.Exact

/-! # End-to-end cost from the original sparse tables

The source postorder has exactly one entry per vertex. Rewrite
that length before bounding the cost of either terminal branch.
-/

namespace BlockFlow.Impl.Fair.PairWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

open Formalgo MachineKit.Control

variable {n m L d w l r v : ℕ} {p : Data n m L}

namespace Data
variable (p : Data n m L)

def inputLength := Front.inputLength p.outer + 4

def leaf :=
  let t := CorrectionWords.Data.unitFee p.W
  1+(1+(3*m+n*(t+1)+8)+1+(m*t+3)+1)

def finalCap :=
  let steps := Nat.clog 2 m * (p.last.corr.stepCap+3)+1+p.leaf
  p.last.prepCap+(steps+(1+(1+FinalizeWords.Rescale.price (2^p.W) m+1)))

def budget (l : ℕ) :=
  (p.N*(p.outer.stepCap+3)+1000*(n+m+1)*(p.W+l+1)+1)+(p.finalCap+1)

theorem length : (words p.input).length = p.inputLength := by
  rw [ForestWords.pair_length]
  exact congrArg₂ Nat.add (Front.sourceWords_length p.graph p.outer p.ε p.q p.N) rfl

theorem final_price (t : Postorder n m) (ht : t.vertices.length = n) :
    p.last.budget t = p.finalCap := by
  unfold FinalizeWords.Data.budget CorrectionWords.Full.budget CorrectionWords.Full.leafCost
  rw [ht]
  rfl

end Data

namespace Valid
variable (h : Valid p d w l r v)
include h

theorem work_le : work p.input ≤ p.budget l := by
  obtain ⟨a,z,hl⟩ := h.link
  have hz := BuildRat.eval_post (maxForestM_length p.graph p.base) hl.forest
  have hi := Front.work_source_le p.graph p.outer p.ε p.q p.N rfl rfl rfl
    h.ε h.q h.count h.params h.init h.outer
  have he := (h.last hl.iterate).work_le z.value
  rw [p.final_price _ hz] at he
  rw [work,hl.ready_eq]
  exact Nat.add_le_add (Nat.add_le_add_right hi _) (Nat.add_le_add_right he _)

theorem total_le : total work p.input ≤ p.budget l + p.inputLength + 1 := by
  rw [total,p.length]
  exact Nat.add_le_add_right (Nat.add_le_add_right h.work_le _) _

end Valid

end BlockFlow.Impl.Fair.PairWords
