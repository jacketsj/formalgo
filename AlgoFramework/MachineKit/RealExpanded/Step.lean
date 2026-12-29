import MachineKit.RealExpanded.Lower

/-!
# Exact real simulation of individual natural instructions

Every case consumes the corresponding native fragment and returns
its actual memory. All nondivision arithmetic reuses the portable
real target's exact semantics. The natural quotient fragment pays
its logarithmic work and preserves the logical state outside one
register.
-/
namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine Engine.NativeReal
open MachineKit.Portable (regAddr reals)

variable {B : Nat} {s : NatState} {t : Memory}

-- Sketch: Register addresses lie strictly below scratch.
private theorem reg_cell (B : Nat) (d : NReg) : structuralCell B (regAddr d) :=
  Or.inl (by have := d.isLt; unfold regAddr; omega)

-- Sketch: The primitive constant store establishes the selected
-- natural register and leaves the remaining representation intact.
theorem constant_step (h : Rep B s t) (d : NReg) (v : Nat) :
    ∃ u, (lower (.const d v)).Runs sem t u 1 ∧
      Rep B {s with pc := s.pc+1, reg := Function.update s.reg d v} u ∧ PreservesOutside t u (structuralCell B) :=
  ⟨_,constant_runs t (regAddr d) (v:ℝ),(h.reg_write d v).atPC _,
    structural_write B t _ _ (reg_cell B d)⟩

-- Sketch: Copy the represented source scalar once, then use the
-- same register-update frame law as for a constant.
theorem copy_step (h : Rep B s t) (d r : NReg) :
    ∃ u, (lower (.copy d r)).Runs sem t u 1 ∧
      Rep B {s with pc := s.pc+1, reg := Function.update s.reg d (s.reg r)} u ∧ PreservesOutside t u (structuralCell B) := by
  refine ⟨_,?_,(h.reg_write d (s.reg r)).atPC _,structural_write B t _ _ (reg_cell B d)⟩
  simpa only [lower,h.reg r] using copy_runs t (regAddr d) (regAddr r)

-- Sketch: The portable exact-operation contract handles addition,
-- bounded subtraction, multiplication and comparison. Division
-- uses its nonconstant-length native implementation and the source
-- cap bounds the number of dyadic places actually visited.
theorem binary_step (h : Rep B s t) (op : NatBinOp) (d l r : NReg) {W v : Nat}
    (hv : op.eval W (s.reg l) (s.reg r) = some v) :
    ∃ u k, (lower (.bin op d l r)).Runs sem t u k ∧ k ≤ instructionFee W ∧
      Rep B {s with pc := s.pc+1, reg := Function.update s.reg d v} u ∧ PreservesOutside t u (structuralCell B) := by
  by_cases hop : op = .div
  · subst op
    simp only [NatBinOp.eval] at hv
    split at hv
    next ha =>
      have he := Option.some.inj hv
      subst v
      have hL : ¬Quotient.reserved 16 (regAddr l) := by
        have := l.isLt
        unfold Quotient.reserved regAddr
        omega
      have hD : ¬Quotient.reserved 16 (regAddr d) := by
        have := d.isLt
        unfold Quotient.reserved regAddr
        omega
      obtain ⟨u,k,hu,hk,hq,_,hf⟩ := Quotient.code_runs_cap 16 (regAddr l) (regAddr r) (regAddr d)
        (s.reg l) (s.reg r) W t (h.reg l) (h.reg r) hL hD ha
      refine ⟨u,k,?_,hk,(h.quotient_write d _ u hq hf).atPC _,?_⟩
      · simpa only [lower,binaryCode,if_pos rfl,if_true] using hu
      · exact hf.mono fun a h => by
          rcases h with h | rfl
          · unfold Quotient.reserved at h
            exact Or.inl (by omega)
          · exact reg_cell B d
    next => contradiction
  · have hsupport : op.toWordOp ∈ reals.supports := by
      change op.toWordOp ∈ [.less,.add,.sub,.mul]
      cases op <;> simp [NatBinOp.toWordOp] at *
    have hsem := reals.apply op W (s.reg l) (s.reg r) v hsupport hv t (regAddr d) (regAddr l) (regAddr r)
      (h.reg l) (h.reg r)
    have hrun : (CodeFragment.single (.extension (.apply (reals.op op) (regAddr d) (regAddr l) (regAddr r)))).Runs
        sem t (t.write (regAddr d) (v:ℝ)) 1 := CodeFragment.runs_single hsem
    refine ⟨_,1,?_,by unfold instructionFee; omega,(h.reg_write d v).atPC _,
      structural_write B t _ _ (reg_cell B d)⟩
    simpa only [lower,binaryCode,if_neg hop] using hrun

-- Sketch: Form the physical heap address, load its represented
-- scalar and commit the selected register.
theorem loadMem_step (h : Rep B s t) (d p : NReg) :
    ∃ u, (lower (.loadMem d p)).Runs sem t u 6 ∧
      Rep B {s with pc := s.pc+1, reg := Function.update s.reg d (s.mem (s.reg p))} u ∧
      PreservesOutside t u (structuralCell B) := by
  obtain ⟨z,hz,hr,hp,hfr⟩ := addressCode_runs h 1 p
  have hv := load_runs z (regAddr d) 17 (memAddr B (s.reg p)) hp
  rw [hr.mem (s.reg p)] at hv
  exact ⟨_,hz.thenDo hv,(hr.reg_write d (s.mem (s.reg p))).atPC _,
    structural_trans hfr (structural_write B z _ _ (reg_cell B d))⟩

-- Sketch: The corresponding physical store writes exactly one
-- heap cell; the logical tape and other registers remain intact.
theorem storeMem_step (h : Rep B s t) (p r : NReg) :
    ∃ u, (lower (.storeMem p r)).Runs sem t u 6 ∧
      Rep B {s with pc := s.pc+1, mem := Function.update s.mem (s.reg p) (s.reg r)} u ∧
      PreservesOutside t u (structuralCell B) := by
  obtain ⟨z,hz,hr,hp,hfr⟩ := addressCode_runs h 1 p
  have hv := store_runs z 17 (regAddr r) (memAddr B (s.reg p)) hp
  rw [hr.reg r] at hv
  exact ⟨_,hz.thenDo hv,(hr.mem_write (s.reg p) (s.reg r)).atPC _,
    structural_trans hfr (structural_write B z _ _ (Or.inr ⟨s.reg p,Or.inr rfl⟩))⟩

-- Sketch: The first physical channel accesses the logical tape,
-- preserving the distinct heap cells and both real channels.
theorem loadTape_step (h : Rep B s t) (d p : NReg) :
    ∃ u, (lower (.loadTape d p)).Runs sem t u 6 ∧
      Rep B {s with pc := s.pc+1, reg := Function.update s.reg d (s.tape (s.reg p))} u ∧
      PreservesOutside t u (structuralCell B) := by
  obtain ⟨z,hz,hr,hp,hfr⟩ := addressCode_runs h 0 p
  have hv := load_runs z (regAddr d) 17 (tapeAddr B (s.reg p)) hp
  rw [hr.tape (s.reg p)] at hv
  exact ⟨_,hz.thenDo hv,(hr.reg_write d (s.tape (s.reg p))).atPC _,
    structural_trans hfr (structural_write B z _ _ (reg_cell B d))⟩

-- Sketch: The exact native store accesses the computed tape channel.
theorem storeTape_step (h : Rep B s t) (p r : NReg) :
    ∃ u, (lower (.storeTape p r)).Runs sem t u 6 ∧
      Rep B {s with pc := s.pc+1, tape := Function.update s.tape (s.reg p) (s.reg r)} u ∧
      PreservesOutside t u (structuralCell B) := by
  obtain ⟨z,hz,hr,hp,hfr⟩ := addressCode_runs h 0 p
  have hv := store_runs z 17 (regAddr r) (tapeAddr B (s.reg p)) hp
  rw [hr.reg r] at hv
  exact ⟨_,hz.thenDo hv,(hr.tape_write (s.reg p) (s.reg r)).atPC _,
    structural_trans hfr (structural_write B z _ _ (Or.inr ⟨s.reg p,Or.inl rfl⟩))⟩

-- Sketch: Exact real casts distinguish all natural register values.
-- The physical equality operation returns precisely the source's
-- branch test, with no write to memory.
theorem branch_step (h : Rep B s t) (l r : NReg) :
    sem.exec (equal (regAddr l) (regAddr r)) t = (some (decide (s.reg l = s.reg r)),t) := by
  by_cases he : s.reg l = s.reg r
  · simp only [he,decide_true]
    exact equal_true t _ _ (by rw [h.reg l,h.reg r,he])
  · simp only [he,decide_false]
    exact equal_false t _ _ (by rw [h.reg l,h.reg r]; exact_mod_cast he)

end MachineKit.RealExpanded
