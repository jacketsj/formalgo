import Engine.Wide.Register

/-! # Indexed accesses in the binary interpreter

The compiled address bounds justify capping the decoded
pointer. A store updates one logical slot and a load copies
its value to one of the sixteen registers.
-/
namespace Engine.Wide.VM
open Formalgo.Lib.IR

variable {L T : Nat} (s : NatState) (h : Fits L (image T s))
include h

theorem load_mem (d a : NReg) (ha : s.reg a < T) :
    Moves T L s (.loadMem d a)
      {s with pc := s.pc+1, reg := Function.update s.reg d (s.mem (s.reg a))} := by
  have hi : 16+T+s.reg a < slots T := by unfold slots; omega
  have hj : min T (image T s a) = s.reg a := by rw [read_reg,min_eq_right ha.le]
  unfold Moves Effect
  dsimp only [row,left]
  rw [hj]
  refine ⟨reg_lt a T,hi,reg_lt d T,by simp [tag],h _,rfl,rfl,?_⟩
  change Function.update (image T s) d.val (image T s (16+T+s.reg a)) = _
  rw [read_mem T s (s.reg a)]
  exact update_reg T s _ _ _

theorem load_tape (d a : NReg) (ha : s.reg a < T) :
    Moves T L s (.loadTape d a)
      {s with pc := s.pc+1, reg := Function.update s.reg d (s.tape (s.reg a))} := by
  have hi : 16+s.reg a < slots T := by unfold slots; omega
  have hj : min T (image T s a) = s.reg a := by rw [read_reg,min_eq_right ha.le]
  unfold Moves Effect
  dsimp only [row,left]
  rw [hj]
  refine ⟨reg_lt a T,hi,reg_lt d T,by simp [tag],h _,rfl,rfl,?_⟩
  change Function.update (image T s) d.val (image T s (16+s.reg a)) = _
  rw [read_tape T s ha]
  exact update_reg T s _ _ _

theorem store_mem (a b : NReg) (ha : s.reg a < T) :
    Moves T L s (.storeMem a b)
      {s with pc := s.pc+1, mem := Function.update s.mem (s.reg a) (s.reg b)} := by
  have hi : 16+T+s.reg a < slots T := by unfold slots; omega
  have hj : min T (image T s a) = s.reg a := by rw [read_reg,min_eq_right ha.le]
  unfold Moves Effect
  dsimp only [row,left]
  rw [hj]
  refine ⟨reg_lt a T,reg_lt b T,hi,by simp [tag],h b,rfl,rfl,?_⟩
  change Function.update (image T s) (16+T+s.reg a) (image T s b) = _
  rw [read_reg]
  exact update_mem T s _ _ _

theorem store_tape (a b : NReg) (ha : s.reg a < T) :
    Moves T L s (.storeTape a b)
      {s with pc := s.pc+1, tape := Function.update s.tape (s.reg a) (s.reg b)} := by
  have hi : 16+s.reg a < slots T := by unfold slots; omega
  have hj : min T (image T s a) = s.reg a := by rw [read_reg,min_eq_right ha.le]
  unfold Moves Effect
  dsimp only [row,left]
  rw [hj]
  refine ⟨reg_lt a T,reg_lt b T,hi,by simp [tag],h b,rfl,rfl,?_⟩
  change Function.update (image T s) (16+s.reg a) (image T s b) = _
  rw [read_reg]
  exact update_tape T s _ ha _

end Engine.Wide.VM
