import BlockFlow.Ipm.Nonlinear.Native.Sampler.DescendStep
import BlockFlow.Ipm.Nonlinear.Native.Sampler.Delta

/-!
# One indexed in-place tree increment

A leaf delta already stored in a register is added to the actual
heap cell selected by the current heap index. The entire operation
has four native instructions and writes only its two scratch slots
and the single target node.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Set
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl

/-- The next target address is obtained from base and heap index. -/
def addressLine : Lines := [.binary 8 .add 0 2]

/-- Add the retained leaf delta to the loaded sum. -/
def addLine : Lines := [.binary 9 .add 9 13]

def addNode : LocalCode.Block :=
  LocalCode.seq (LocalCode.seq (LocalCode.seq (emit addressLine) (readCell 9 8))
    (emit addLine)) (writeCell 8 9)

-- Sketch: Compute the exact physical address, read its value, add
-- the delta and store. Each of the four native steps is accounted.
-- The bank's persistent fields are preserved; the heap write
-- affects exactly the address that was read.
theorem addNode_runs (r B h : Nat) (δ : ℝ) (s : State) (t : Memory)
    (hb : s 0=(B:ℝ)) (hi : s 2=(h:ℝ)) (hd : s 13=δ)
    (hB : r+16≤B) (ht : (registers r).Rep s t) :
    ∃ v u, (addNode r).Runs sem t u 4 ∧ (registers r).Rep v u ∧
      (∀ j : Fin 16, j≠8 → j≠9 → v j=s j) ∧
      u.read (B+h)=t.read (B+h)+δ ∧
      PreservesOutside t u (fun a => (registers r).contains a ∨ a=B+h) := by
  obtain ⟨t₁,hr₁,hs₁,hf₁⟩ := emit_runs addressLine s r t ht
  have hptr : (run addressLine s) 8=((B+h:Nat):ℝ) := by
    simp +decide [addressLine,Descend.read_step,Step.target,Step.value,evalOp,hb,hi,Nat.cast_add]
  obtain ⟨t₂,hr₂,hs₂,hf₂⟩ := readCell_runs r (B+h) (run addressLine s) t₁ hs₁ 9 8 hptr
  have hcell : t₁.read (B+h)=t.read (B+h) := hf₁ _ (bank_outside r _ (by omega))
  rw [hcell] at hs₂
  let s₂ := Function.update (run addressLine s) (9:Fin 16) (t.read (B+h))
  obtain ⟨t₃,hr₃,hs₃,hf₃⟩ := emit_runs addLine s₂ r t₂ hs₂
  let v := run addLine s₂
  have hptr' : v 8=((B+h:Nat):ℝ) := by
    simp +decide [v,s₂,addLine,Descend.read_step,Step.target,Step.value,Function.update_apply,hptr]
  have hval : v 9=t.read (B+h)+δ := by
    simp +decide [v,s₂,addressLine,addLine,Descend.read_step,Step.target,Step.value,
      Function.update_apply,evalOp,hd]
  obtain ⟨u,hu,hstate,hout,hrest⟩ := writeCell_runs r (B+h) v t₃ hs₃ 8 9 hptr'
    (bank_outside r _ (by omega))
  refine ⟨v,u,((hr₁.thenDo hr₂).thenDo hr₃).thenDo hu,hstate,?_,hout.trans hval,?_⟩
  · intro j hj₈ hj₉
    simp [v,s₂,addressLine,addLine,Descend.read_step,Step.target,Step.value,
      Function.update_apply]
    -- Only the actual register slots eight and nine are modified.
    simp only [show (⟨8,by decide⟩:Fin 16)=8 by rfl,
      show (⟨9,by decide⟩:Fin 16)=9 by rfl,if_neg hj₈,if_neg hj₉]
  · intro a ha
    exact (hrest a (fun h => ha (.inr h))).trans
      ((hf₃ a (fun h => ha (.inl h))).trans
        ((hf₂ a (fun h => ha (.inl h))).trans (hf₁ a (fun h => ha (.inl h)))))

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Set
