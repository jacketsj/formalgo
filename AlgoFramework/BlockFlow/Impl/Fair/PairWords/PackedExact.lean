import BlockFlow.Impl.Fair.PairWords.Packed
import BlockFlow.Impl.Fair.PairWords.Time
import BlockFlow.Impl.Fair.PairWords.CapsCost

/-! # Fair-pair replay with machine-computed denominators -/

namespace BlockFlow.Impl.Fair.PairWords.Packed
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding

variable {n m L w l r v : ℕ} {p : Data n m L}

def input (p : Data n m L) : Input :=
  let x := Front.sourceInput p.graph p.outer p.ε p.q p.N
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,p.E,2^p.B,2^p.W,p.k,p.K)

def denominator (p : Data n m L) := p.last.common*(Grid.shrink p.ε).den

theorem request_eq (p : Data n m L) :
    request (input p) = Caps.sourceInput m p.E p.B p.W p.N p.k p.K p.ε := rfl

variable (h : Valid p l w l r v)
include h

theorem ready_eq : ready (input p) = (p.input,denominator p) := by
  have hw : 4*p.B+6 ≤ p.W := h.outer.space
  have ha : Caps.Adequate m p.E p.B p.W p.N p.k p.K p.ε :=
    Caps.adequate_of_width h.grid.2 h.ε h.outer.edges h.outer.rounds h.rounds h.denominator hw
  have hb := h.params
  rw [ready,request_eq,Caps.output_source ha h.ε (by omega)]
  rfl

theorem exact_output :
    ∃ y, evalRat p.source = some y ∧ decode y (output (input p)).1 ∧
      (output (input p)).2 = denominator p := by
  obtain ⟨y,hy,ho⟩ := h.exact_output
  rw [output,ready_eq h]
  exact ⟨y,hy,ho,rfl⟩

def budget (p : Data n m L) (l v : ℕ) :=
  1+(100*p.W+4*p.B+10*(max l v)+400)+1+p.budget l

theorem work_le : work (input p) ≤ budget p l v := by
  have hm := h.outer.edges.trans
    (Nat.pow_le_pow_right (by decide) (le_max_left l v))
  have hn := h.count.trans (Nat.pow_le_pow_right (by decide) (le_max_right l v))
  rw [work,prepPrice,ready_eq h,request_eq]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_left (Caps.source_work_le hm hn) _) _) h.work_le

end BlockFlow.Impl.Fair.PairWords.Packed
