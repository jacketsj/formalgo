import Engine.NativeRealProgram.Dispatch

/-! Interpretation of one already fetched arithmetic record. Operand
loads occur before the result is written to its target, so aliased
source/target addresses and repeated operands are both supported. -/

namespace Engine.NativeReal.RegisterProgram
open Formalgo

def binaryBranch (r : Nat) (op : RealRAM.Operation) : Code :=
  ((load (r+8) (r+5)).thenDo (load (r+9) (r+6))).thenDo
    (binary op (r+10) (r+8) (r+9))

def branch {N : Nat} (r : Nat) : Step N → Code
  | .literal _ _ => copy (r+10) (r+5)
  | .move _ _ => load (r+10) (r+5)
  | .binary _ op _ _ => binaryBranch r op

def branches (r : Nat) : List Dispatch.Branch :=
  [(0, copy (r+10) (r+5)), (1, load (r+10) (r+5)),
    (2,binaryBranch r .add), (3,binaryBranch r .sub),
    (4,binaryBranch r .mul), (5,binaryBranch r .div),
    (6,binaryBranch r .less)]

def Step.tag {N : Nat} : Step N → Nat
  | .literal _ _ => 0
  | .move _ _ => 1
  | .binary _ op _ _ => Step.opTag op

theorem tag_lookup {N : Nat} (r : Nat) (i : Step N) :
    Dispatch.lookup i.tag (branches r) = some (branch r i) := by
  cases i with
  | literal => rfl
  | move => rfl
  | binary d op a b => cases op <;> rfl

def Fetched (r : Nat) (s : Segment) (i : Step s.length) (t : Memory) : Prop :=
  ∀ j : Fin 4, t.read (r+3+j.val) = i.row s j

def ComputeWrites (r a : Nat) : Prop := r+8 ≤ a ∧ a < r+11

-- Sketch: Read the two original source registers before computing.
-- The three resulting scratch writes leave the register bank intact.
theorem binaryBranch_runs (r : Nat) (s : Segment) (v : Fin s.length → ℝ)
    (t : Memory) (op : RealRAM.Operation) (a b : Fin s.length)
    (hs : s.Rep v t) (ha : t.read (r+5) = (s.addr a : ℝ))
    (hb : t.read (r+6) = (s.addr b : ℝ))
    (hd : ∀ j, s.contains j → ¬ reserved r j) :
    ∃ u, (binaryBranch r op).Runs sem t u 3 ∧
      u.read (r+10) = evalOp op (v a) (v b) ∧
      PreservesOutside t u (ComputeWrites r) := by
  let t1 := t.write (r+8) (v a)
  have hr1 : (load (r+8) (r+5)).Runs sem t t1 1 := by
    simpa only [t1,hs a] using load_runs t _ _ (s.addr a) ha
  have hptr : t1.read (r+6) = (s.addr b : ℝ) := by simp [t1,Tape.write,hb]
  have hne : s.addr b ≠ r+8 := by
    intro h
    have hh := hd _ (s.contains_addr b)
    rw [h] at hh
    exact hh ⟨by omega,by omega⟩
  have hval : t1.read (s.addr b) = v b := by
    simp only [t1,Tape.write,if_neg hne,hs b]
  let t2 := t1.write (r+9) (v b)
  have hr2 : (load (r+9) (r+6)).Runs sem t1 t2 1 := by
    simpa only [t2,hval] using load_runs t1 _ _ (s.addr b) hptr
  have hl : t2.read (r+8) = v a := by simp [t2,t1,Tape.write]
  have hr : t2.read (r+9) = v b := by simp [t2,Tape.write]
  let u := t2.write (r+10) (evalOp op (v a) (v b))
  have hr3 : (binary op (r+10) (r+8) (r+9)).Runs sem t2 u 1 := by
    simpa only [u,hl,hr] using binary_runs t2 op (r+10) (r+8) (r+9)
  refine ⟨u,(hr1.thenDo hr2).thenDo hr3,by simp [u,Tape.write],?_⟩
  intro j hj
  have hn : j ≠ r+8 ∧ j ≠ r+9 ∧ j ≠ r+10 := by
    unfold ComputeWrites at hj
    omega
  simp only [u,t2,t1,Tape.write,if_neg hn.1,if_neg hn.2.1,if_neg hn.2.2]

theorem branch_runs (r : Nat) (s : Segment) (v : Fin s.length → ℝ)
    (i : Step s.length) (t : Memory) (hs : s.Rep v t)
    (hf : Fetched r s i t) (hd : ∀ j, s.contains j → ¬ reserved r j) :
    ∃ u w, w ≤ 3 ∧ (branch r i).Runs sem t u w ∧
      u.read (r+10) = i.value v ∧ PreservesOutside t u (ComputeWrites r) := by
  cases i with
  | literal d a =>
    have ha : t.read (r+5) = a := hf 2
    let u := t.write (r+10) a
    refine ⟨u,1,by decide,?_,by simp [u,Tape.write,Step.value],?_⟩
    · simpa only [branch,u,ha] using copy_runs t (r+10) (r+5)
    · exact (PreservesOutside.write t _ _).mono (fun j hj => by subst j; exact ⟨by omega,by omega⟩)
  | move d a =>
    have ha : t.read (r+5) = (s.addr a : ℝ) := hf 2
    let u := t.write (r+10) (v a)
    refine ⟨u,1,by decide,?_,by simp [u,Tape.write,Step.value],?_⟩
    · simpa only [branch,u,hs a] using load_runs t (r+10) (r+5) (s.addr a) ha
    · exact (PreservesOutside.write t _ _).mono (fun j hj => by subst j; exact ⟨by omega,by omega⟩)
  | binary d op a b =>
    obtain ⟨u,hu,hv,hf⟩ := binaryBranch_runs r s v t op a b hs (hf 2) (hf 3) hd
    exact ⟨u,3,le_rfl,hu,hv,hf⟩

end Engine.NativeReal.RegisterProgram
