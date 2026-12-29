import MachineKit.RealExpanded.ClearChannel

/-!
# Reset a publicly reserved structural arena for reuse

The caller keeps the logical capacity in cell 22. Clear the
first two natural channels from the protected base, visiting
exactly the reserved prefix of each. All contiguous real payloads
and interleaved real channels are retained. A prior run's blank
suffix certificate then makes the entire natural arena blank,
ready for the physical packet import.
-/
namespace MachineKit.RealExpanded.ClearChannel
open Formalgo Engine Engine.NativeReal

/-- Compute the start/end of one channel from the original runtime
arena base and the public logical capacity. The capacity (22)
and arena base (24) are read-only. -/
def setup (offset : Nat) : Code :=
  (((((constant 18 4).thenDo (binary .mul 17 22 18)).thenDo (constant 16 (offset:ℝ))).thenDo
    (binary .add 16 24 16)).thenDo (binary .add 17 16 17)).thenDo (constant 19 0)

-- Sketch: Form stride-four capacity and the chosen channel start,
-- then add them to obtain the one-past-end address. The actual
-- six native instructions write only the four loop controls.
theorem setup_runs (offset N B : Nat) (t : Memory) (hn : t.read 22=(N:ℝ))
    (hb : t.read 24=(B:ℝ)) :
    ∃ u, (setup offset).Runs sem t u 6 ∧ u.read 16=((B+offset:Nat):ℝ) ∧
      u.read 17=((B+offset+4*N:Nat):ℝ) ∧ u.read 18=4 ∧ u.read 19=0 ∧
      PreservesOutside t u (fun a => a<22) := by
  let t₁ := t.write 18 4
  have hmul : evalOp .mul (t₁.read 22) (t₁.read 18) = ((4*N:Nat):ℝ) := by
    simp [t₁,Tape.write,hn,evalOp,Nat.cast_mul]
    ring
  let t₂ := t₁.write 17 ((4*N:Nat):ℝ)
  have h₂ : (binary .mul 17 22 18).Runs sem t₁ t₂ 1 := by
    simpa only [t₂,hmul] using binary_runs t₁ .mul 17 22 18
  let t₃ := t₂.write 16 (offset:ℝ)
  have haddr : evalOp .add (t₃.read 24) (t₃.read 16) = ((B+offset:Nat):ℝ) := by
    simp [t₃,t₂,t₁,Tape.write,hb,evalOp,Nat.cast_add]
  let t₄ := t₃.write 16 ((B+offset:Nat):ℝ)
  have h₄ : (binary .add 16 24 16).Runs sem t₃ t₄ 1 := by
    simpa only [t₄,haddr] using binary_runs t₃ .add 16 24 16
  have hend : evalOp .add (t₄.read 16) (t₄.read 17) = ((B+offset+4*N:Nat):ℝ) := by
    simp [t₄,t₃,t₂,t₁,Tape.write,evalOp,Nat.cast_add]
  let t₅ := t₄.write 17 ((B+offset+4*N:Nat):ℝ)
  have h₅ : (binary .add 17 16 17).Runs sem t₄ t₅ 1 := by
    simpa only [t₅,hend] using binary_runs t₄ .add 17 16 17
  let u := t₅.write 19 0
  refine ⟨u,(((((constant_runs t 18 4).thenDo h₂).thenDo (constant_runs t₂ 16 (offset:ℝ))).thenDo
    h₄).thenDo h₅).thenDo (constant_runs t₅ 19 0),?_,?_,?_,?_,?_⟩
  all_goals try simp [u,t₅,t₄,t₃,t₂,t₁,Tape.write]
  intro a ha
  change ¬a<22 at ha
  simp [u,t₅,t₄,t₃,t₂,t₁,Tape.write,show a ≠ 16 by omega,show a ≠ 17 by omega,
    show a ≠ 18 by omega,show a ≠ 19 by omega]

/-- Invoke the actual strided clearing loop for one channel. -/
def clear (offset : Nat) : Code := (setup offset).thenDo code

-- Sketch: Pay for the six preparation instructions and the
-- three-per-cell scan with its terminal equality comparison.
theorem clear_runs (offset N B : Nat) (t : Memory) (hn : t.read 22=(N:ℝ))
    (hb : t.read 24=(B:ℝ)) (hB : 25≤B) :
    ∃ u, (clear offset).Runs sem t u (3*N+7) ∧
      (∀ j<N, u.read (B+offset+4*j)=0) ∧
      PreservesOutside t u (fun a => a<22 ∨ ∃ j<N, a=B+offset+4*j) := by
  obtain ⟨v,hv,hd,he,h4,hz,hframe⟩ := setup_runs offset N B t hn hb
  obtain ⟨u,hu,_,_,_,_,hvals,hrest⟩ := runs (B+offset) N v hd he h4 hz (by omega)
  exact ⟨u,by simpa only [show 6+(3*N+1)=3*N+7 by omega,clear] using hv.thenDo hu,hvals,
    fun a ha => (hrest a ha).trans (hframe a (fun h => ha (.inl h)))⟩

end MachineKit.RealExpanded.ClearChannel

namespace MachineKit.RealExpanded
open Formalgo Engine Engine.NativeReal

/-- Actual reset of both structural channels at the retained
physical base and logical capacity. -/
def clearArena : Code := (ClearChannel.clear 0).thenDo (ClearChannel.clear 1)

-- Sketch: Reset the tape and then the heap. Both scans preserve
-- the runtime base and capacity. Distinct channel residues ensure
-- the heap reset preserves the first scan's output, and neither
-- scan touches suffix indices beyond the public capacity.
theorem clearArena_runs (B N : Nat) (t : Memory) (hB : 25≤B)
    (hbase : t.read 24=(B:ℝ)) (hn : t.read 22=(N:ℝ))
    (hsuffix : ∀ j, N≤j → t.read (memAddr B j)=0 ∧ t.read (tapeAddr B j)=0) :
    ∃ u, clearArena.Runs sem t u (6*N+14) ∧
      (∀ j, u.read (memAddr B j)=0 ∧ u.read (tapeAddr B j)=0) ∧
      PreservesOutside t u (structuralCell B) := by
  obtain ⟨v,hv,htape,hframe⟩ := ClearChannel.clear_runs 0 N B t hn hbase hB
  have hbase' : v.read 24=(B:ℝ) := (hframe _ (by rintro (h | ⟨j,hj,h⟩) <;> omega)).trans hbase
  have hn' : v.read 22=(N:ℝ) := (hframe _ (by rintro (h | ⟨j,hj,h⟩) <;> omega)).trans hn
  obtain ⟨u,hu,hmem,hrest⟩ := ClearChannel.clear_runs 1 N B v hn' hbase' hB
  refine ⟨u,?_,?_,?_⟩
  · simpa only [clearArena,show 3*N+7+(3*N+7)=6*N+14 by omega] using hv.thenDo hu
  · intro j
    have ht : u.read (tapeAddr B j) = v.read (tapeAddr B j) := hrest _ (by
      rintro (h | ⟨i,hi,h⟩) <;> unfold tapeAddr at h <;> omega)
    by_cases hj : j<N
    · refine ⟨?_,ht.trans ?_⟩
      · simpa [memAddr,Nat.add_assoc,Nat.add_comm 1] using hmem j hj
      · simpa [tapeAddr] using htape j hj
    · have htail := hsuffix j (Nat.le_of_not_gt hj)
      constructor
      · refine (hrest _ ?_).trans ((hframe _ ?_).trans htail.1)
        all_goals rintro (h | ⟨i,hi,h⟩) <;> unfold memAddr at h <;> omega
      · refine ht.trans ((hframe _ ?_).trans htail.2)
        rintro (h | ⟨i,hi,h⟩) <;> unfold tapeAddr at h <;> omega
  · apply structural_trans (hframe.mono ?_) (hrest.mono ?_)
    · rintro a (h | ⟨j,hj,he⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨j,Or.inl (by unfold tapeAddr; omega)⟩
    · rintro a (h | ⟨j,hj,he⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨j,Or.inr (by unfold memAddr; omega)⟩

end MachineKit.RealExpanded
