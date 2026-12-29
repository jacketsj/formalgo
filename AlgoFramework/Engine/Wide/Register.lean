import Engine.Wide.Effect

/-! # Register instructions and control transfers

Register writes affect exactly one of the sixteen initial
slots. Branches, jumps and halts leave the image unchanged.
-/
namespace Engine.Wide.VM
open Formalgo.Lib.IR

variable {L T : Nat} (s : NatState)

abbrev Moves (T L : Nat) (s : NatState) (i : NatInstr) (t : NatState) :=
  Effect L T (row s.pc i) (image T s) 0 t.pc (image T t)

theorem constant (T : Nat) (d : NReg) {v : Nat} (hv : v < 2^L) :
    Moves T L s (.const d v) {s with pc := s.pc+1, reg := Function.update s.reg d v} :=
  ⟨by change 0 < slots T; unfold slots; omega,
    by change 0 < slots T; unfold slots; omega,reg_lt d T,by simp [row,tag],hv,
    rfl,rfl,update_reg T s _ d v⟩

theorem copy (h : Fits L (image T s)) (d b : NReg) :
    Moves T L s (.copy d b) {s with pc := s.pc+1, reg := Function.update s.reg d (s.reg b)} := by
  refine ⟨by change 0 < slots T; unfold slots; omega,reg_lt b T,reg_lt d T,
    by simp [tag,row],h b,rfl,rfl,?_⟩
  change Function.update (image T s) d.val (image T s b) = _
  rw [read_reg]
  exact update_reg T s _ _ _

-- Sketch: The successful capped operation supplies the exact
-- number written and rules out subtraction underflow.
theorem binary (T : Nat) (d a b : NReg) {W v : Nat} {op : NatBinOp}
    (hw : W ≤ 2^L) (hop : op.eval W (s.reg a) (s.reg b) = some v) :
    Moves T L s (.bin op d a b) {s with pc := s.pc+1, reg := Function.update s.reg d v} := by
  have hs : ∀ j, source T (row s.pc (.bin op d a b)) j = b.val := by
    cases op <;> intro <;> rfl
  have ht : ∀ j, target T (row s.pc (.bin op d a b)) j = d.val := by
    cases op <;> intro <;> rfl
  have hz : stopped (row s.pc (.bin op d a b)) = 0 := by cases op <;> rfl
  obtain ⟨he,hh⟩ := arithmetic hop
  unfold Moves Effect
  simp only [hs,ht,hz]
  simp only [row,left,literal,tag,advance,yes,no,ite_self,read_reg,he]
  exact ⟨reg_lt a T,reg_lt b T,reg_lt d T,hh,(NatBinOp.eval_lt hop).trans_le hw,
    trivial,trivial,update_reg T s _ _ _⟩

theorem branch (h : Fits L (image T s)) (a b : NReg) (t f : Nat) :
    Moves T L s (.branchEq a b t f) {s with pc := if s.reg a = s.reg b then t else f} := by
  refine ⟨reg_lt a T,reg_lt b T,reg_lt b T,by simp [tag,row],h b,rfl,?_,?_⟩
  · change (if (if (11:Nat) = 11 ∧ image T s a = image T s b then (1:Nat) else 0) = 1
      then t else f) = _
    simp [read_reg]
  · exact Function.update_eq_self _ _

theorem jump (h : Fits L (image T s)) (t : Nat) :
    Moves T L s (.jump t) {s with pc := t} := by
  have hz : 0 < slots T := by unfold slots; omega
  exact ⟨hz,hz,hz,by simp [tag,row],h 0,rfl,rfl,Function.update_eq_self _ _⟩

theorem halt (h : Fits L (image T s)) :
    Effect L T (row s.pc .halt) (image T s) 1 s.pc (image T s) := by
  have hz : 0 < slots T := by unfold slots; omega
  exact ⟨hz,hz,hz,by simp [tag,row],h 0,rfl,rfl,Function.update_eq_self _ _⟩

end Engine.Wide.VM
