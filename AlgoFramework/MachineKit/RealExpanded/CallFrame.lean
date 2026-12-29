import MachineKit.RealExpanded.PacketImport
import MachineKit.RealExpanded.PacketExportSetup
import MachineKit.RealExpanded.ClearArena

/-!
# Shared physical frame for repeated structural calls

The caller retains four natural-valued controls in a contiguous
real descriptor separate from its output reservation. A fixed
preparation copies the source controls to scratch. A fixed reset
reads the retained arena capacity to clear both natural channels.
-/
namespace MachineKit.RealExpanded
open Formalgo Engine Engine.NativeReal

/-- Physically represented caller descriptor and disjoint layout.
The input and output arrays may overlap each other. -/
structure CallFrame (r B S k D N : Nat) (t : Memory) : Prop where
  descriptorLo : 25≤r
  descriptorHi : r+4≤B
  sourceLo : 25≤S
  sourceHi : S+k≤B
  destLo : 25≤D
  destHi : D+N≤B
  disjoint : r+4≤D ∨ D+N≤r
  base : t.read 24=(B:ℝ)
  source : t.read r=(S:ℝ)
  inputLength : t.read (r+1)=(k:ℝ)
  dest : t.read (r+2)=(D:ℝ)
  capacity : t.read (r+3)=(N:ℝ)

/-- A structural call changes only the natural arena and its
explicit contiguous output reservation. -/
def callCell (B D N a : Nat) : Prop :=
  structuralCell B a ∨ (D≤a ∧ a<D+N)

namespace CallFrame
variable {r B S k D N : Nat} {t u : Memory}

-- Sketch: The protected base and all descriptor addresses lie
-- outside scratch, before the arena and outside the output array.
theorem preserve (h : CallFrame r B S k D N t)
    (hf : PreservesOutside t u (callCell B D N)) : CallFrame r B S k D N u := by
  have hlo := h.descriptorLo
  have hhi := h.descriptorHi
  have hd := h.destLo
  have hdj := h.disjoint
  have hb : ¬callCell B D N 24 := by
    rintro (hs | ho)
    · exact interval_outside (by omega) (by omega) hs
    · omega
  have hn (a : Nat) (ha : r≤a) (ha' : a<r+4) : ¬callCell B D N a := by
    rintro (hs | ho)
    · exact interval_outside (by omega) (by omega) hs
    · omega
  exact ⟨hlo,hhi,h.sourceLo,h.sourceHi,hd,h.destHi,hdj,
    (hf _ hb).trans h.base,(hf _ (hn _ (by omega) (by omega))).trans h.source,
    (hf _ (hn _ (by omega) (by omega))).trans h.inputLength,
    (hf _ (hn _ (by omega) (by omega))).trans h.dest,
    (hf _ (hn _ (by omega) (by omega))).trans h.capacity⟩

end CallFrame

/-- Copy both input controls into the scratch convention of the
actual packet importer. -/
def prepareCall (r : Nat) : Code := (copy 22 r).thenDo (copy 23 (r+1))

-- Sketch: Both direct copies are actual native instructions and
-- preserve all caller data and the blank natural arena.
theorem prepareCall_runs {r B S k D N : Nat} {t : Memory}
    (h : CallFrame r B S k D N t) :
    ∃ u, (prepareCall r).Runs sem t u 2 ∧ u.read 22=(S:ℝ) ∧ u.read 23=(k:ℝ) ∧
      PreservesOutside t u (fun a => a<24) := by
  let v := t.write 22 (S:ℝ)
  have hv : (copy 22 r).Runs sem t v 1 := by
    simpa only [v,h.source] using copy_runs t 22 r
  have hr := h.descriptorLo
  have hk : v.read (r+1)=(k:ℝ) := by
    simp [v,Tape.write,show r+1≠22 by omega,h.inputLength]
  let u := v.write 23 (k:ℝ)
  have hu : (copy 23 (r+1)).Runs sem v u 1 := by
    simpa only [u,hk] using copy_runs v 23 (r+1)
  refine ⟨u,hv.thenDo hu,by simp [u,v,Tape.write],by simp [u,Tape.write],?_⟩
  intro a ha
  change ¬a<24 at ha
  simp [u,v,Tape.write,show a≠22 by omega,show a≠23 by omega]

/-- Read the retained allocation allowance and erase both natural
channels after copying out the algorithm's result. -/
def resetCall (r : Nat) : Code := (copy 22 (r+3)).thenDo clearArena

-- Sketch: One actual copy supplies the reset loop bound. The
-- initial blank suffix survives this scratch-only store and
-- the two channel scans erase the entire remaining prefix.
theorem resetCall_runs {r B S k D N : Nat} {t : Memory}
    (h : CallFrame r B S k D N t)
    (hsuffix : ∀ j, N≤j → t.read (memAddr B j)=0 ∧ t.read (tapeAddr B j)=0) :
    ∃ u, (resetCall r).Runs sem t u (6*N+15) ∧
      (∀ j, u.read (memAddr B j)=0 ∧ u.read (tapeAddr B j)=0) ∧
      PreservesOutside t u (structuralCell B) := by
  let v := t.write 22 (N:ℝ)
  have hv : (copy 22 (r+3)).Runs sem t v 1 := by
    simpa only [v,h.capacity] using copy_runs t 22 (r+3)
  have hB : 25≤B := by have := h.descriptorLo; have := h.descriptorHi; omega
  have hb : v.read 24=(B:ℝ) := by simp [v,Tape.write,h.base]
  have hn : v.read 22=(N:ℝ) := by simp [v,Tape.write]
  have hz (j : Nat) (hj : N≤j) : v.read (memAddr B j)=0 ∧ v.read (tapeAddr B j)=0 := by
    convert hsuffix j hj using 1
    · simp [v,Tape.write,show memAddr B j≠22 by unfold memAddr; omega]
    · simp [v,Tape.write,show tapeAddr B j≠22 by unfold tapeAddr; omega]
  obtain ⟨u,hu,hzero,hframe⟩ := clearArena_runs B N v hB hb hn hz
  refine ⟨u,by simpa only [show 1+(6*N+14)=6*N+15 by omega,resetCall] using hv.thenDo hu,
    hzero,structural_trans (structural_write B t 22 (N:ℝ) (.inl (by decide))) hframe⟩

end MachineKit.RealExpanded
