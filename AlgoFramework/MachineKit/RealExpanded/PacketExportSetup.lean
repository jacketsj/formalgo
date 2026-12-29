import MachineKit.RealExpanded.PacketExport

/-!
# Runtime export controls from the caller's retained descriptor

Four contiguous descriptor cells hold source base, input length,
destination base, and reserved output/arena capacity. The protected
arena base and the encoded input length locate the first logical
output. The output reservation determines the scan's actual extent.
-/
namespace MachineKit.RealExpanded.PacketExport
open Formalgo Engine Engine.NativeReal

/-- Prepare the stride-twelve payload scan using caller controls.
The initial logical output begins after all input packets. -/
def setup (r : Nat) : Code :=
  ((((((((constant 19 12).thenDo (binary .mul 16 (r+1) 19)).thenDo
    (constant 20 16)).thenDo (binary .add 16 16 20)).thenDo
    (binary .add 16 24 16)).thenDo (binary .mul 17 (r+3) 19)).thenDo
    (binary .add 17 16 17)).thenDo (copy 18 (r+2))).thenDo (constant 20 1)

-- Sketch: Combine the runtime base with the input packet span and
-- fixed header, form the end pointer by multiplying the public
-- reservation by twelve, and copy the retained destination base.
theorem setup_runs (r B k D N : Nat) (t : Memory)
    (hr : 25≤r) (hb : t.read 24=(B:ℝ)) (hk : t.read (r+1)=(k:ℝ))
    (hd : t.read (r+2)=(D:ℝ)) (hn : t.read (r+3)=(N:ℝ)) :
    ∃ u, (setup r).Runs sem t u 9 ∧
      u.read 16=((B+12*k+16:Nat):ℝ) ∧
      u.read 17=((B+12*k+16+12*N:Nat):ℝ) ∧
      u.read 18=(D:ℝ) ∧ u.read 19=12 ∧ u.read 20=1 ∧
      PreservesOutside t u (fun a => 16≤a ∧ a<24) := by
  let t₁ := t.write 19 12
  have hmul : evalOp .mul (t₁.read (r+1)) (t₁.read 19) = ((12*k:Nat):ℝ) := by
    simp [t₁,Tape.write,show r+1≠19 by omega,hk,evalOp,Nat.cast_mul]
    ring
  let t₂ := t₁.write 16 ((12*k:Nat):ℝ)
  have h₂ : (binary .mul 16 (r+1) 19).Runs sem t₁ t₂ 1 := by
    simpa only [t₂,hmul] using binary_runs t₁ .mul 16 (r+1) 19
  let t₃ := t₂.write 20 16
  have hsum : evalOp .add (t₃.read 16) (t₃.read 20) = ((12*k+16:Nat):ℝ) := by
    simp [t₃,t₂,Tape.write,evalOp,Nat.cast_add]
  let t₄ := t₃.write 16 ((12*k+16:Nat):ℝ)
  have h₄ : (binary .add 16 16 20).Runs sem t₃ t₄ 1 := by
    simpa only [t₄,hsum] using binary_runs t₃ .add 16 16 20
  have haddr : evalOp .add (t₄.read 24) (t₄.read 16) = ((B+12*k+16:Nat):ℝ) := by
    simp [t₄,t₃,t₂,t₁,Tape.write,hb,evalOp,Nat.cast_add]
    ring
  let t₅ := t₄.write 16 ((B+12*k+16:Nat):ℝ)
  have h₅ : (binary .add 16 24 16).Runs sem t₄ t₅ 1 := by
    simpa only [t₅,haddr] using binary_runs t₄ .add 16 24 16
  have hsize : evalOp .mul (t₅.read (r+3)) (t₅.read 19) = ((12*N:Nat):ℝ) := by
    simp [t₅,t₄,t₃,t₂,t₁,Tape.write,show r+3≠16 by omega,show r+3≠20 by omega,
      show r+3≠19 by omega,hn,evalOp,Nat.cast_mul]
    ring
  let t₆ := t₅.write 17 ((12*N:Nat):ℝ)
  have h₆ : (binary .mul 17 (r+3) 19).Runs sem t₅ t₆ 1 := by
    simpa only [t₆,hsize] using binary_runs t₅ .mul 17 (r+3) 19
  have hend : evalOp .add (t₆.read 16) (t₆.read 17) = ((B+12*k+16+12*N:Nat):ℝ) := by
    simp [t₆,t₅,Tape.write,evalOp,Nat.cast_add]
  let t₇ := t₆.write 17 ((B+12*k+16+12*N:Nat):ℝ)
  have h₇ : (binary .add 17 16 17).Runs sem t₆ t₇ 1 := by
    simpa only [t₇,hend] using binary_runs t₆ .add 17 16 17
  have hdest : t₇.read (r+2)=(D:ℝ) := by
    simp [t₇,t₆,t₅,t₄,t₃,t₂,t₁,Tape.write,show r+2≠16 by omega,show r+2≠17 by omega,
      show r+2≠19 by omega,show r+2≠20 by omega,hd]
  let t₈ := t₇.write 18 (D:ℝ)
  have h₈ : (copy 18 (r+2)).Runs sem t₇ t₈ 1 := by
    simpa only [t₈,hdest] using copy_runs t₇ 18 (r+2)
  let u := t₈.write 20 1
  refine ⟨u,((((((((constant_runs t 19 12).thenDo h₂).thenDo (constant_runs t₂ 20 16)).thenDo
    h₄).thenDo h₅).thenDo h₆).thenDo h₇).thenDo h₈).thenDo (constant_runs t₈ 20 1),
    ?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [u,t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,Tape.write]
  intro a ha
  simp [u,t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,Tape.write,show a≠16 by omega,
    show a≠17 by omega,show a≠18 by omega,show a≠19 by omega,show a≠20 by omega]

end MachineKit.RealExpanded.PacketExport

namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine Engine.NativeReal
open MachineKit.Portable (regAddr)

/-- Export a publicly reserved prefix into contiguous real storage. -/
def exportPackets (r : Nat) : Code :=
  (PacketExport.setup r).thenDo PacketExport.code

-- Sketch: Set up the native cursors and scan the reserved range.
-- The source is the actual output tape channel; the caller's
-- destination lies wholly in the protected contiguous interval.
theorem export_trace (r B k D N : Nat) (t : Memory)
    (hr : 25≤r) (hb : t.read 24=(B:ℝ)) (hk : t.read (r+1)=(k:ℝ))
    (hd : t.read (r+2)=(D:ℝ)) (hn : t.read (r+3)=(N:ℝ))
    (hD : 25≤D) (hDB : D+N≤B) :
    ∃ u, (exportPackets r).Runs sem t u (5*N+10) ∧
      (∀ j<N, u.read (D+j)=t.read (tapeAddr B (3+3*k+3*j+1))) ∧
      PreservesOutside t u (fun a => (16≤a ∧ a<24) ∨ (D≤a ∧ a<D+N)) := by
  obtain ⟨v,hv,hs,he,hd',h12,h1,hframe⟩ := PacketExport.setup_runs r B k D N t hr hb hk hd hn
  obtain ⟨u,hu,_,_,_,_,_,hvals,hrest⟩ := PacketExport.runs (B+12*k+16) D N v hs he hd' h12 h1 hD (by omega)
  refine ⟨u,?_,?_,fun a ha => (hrest a ha).trans (hframe a (fun h => ha (.inl h)))⟩
  · simpa only [show 9+(5*N+1)=5*N+10 by omega,exportPackets] using hv.thenDo hu
  · intro j hj
    rw [hvals j hj,hframe _ (by omega)]
    congr 1
    unfold tapeAddr
    omega

-- Sketch: The complete logical state and the blank natural suffix
-- survive export, since every destination lies before the arena.
theorem export_rep {B : Nat} {f : NatState} {t u : Memory} (h : Rep B f t)
    {D N : Nat} (hD : 25≤D) (hDB : D+N≤B)
    (hf : PreservesOutside t u (fun a => (16≤a ∧ a<24) ∨ (D≤a ∧ a<D+N))) :
    Rep B f u := by
  have hB := h.floor
  constructor
  · intro j
    refine (hf _ ?_).trans (h.reg j)
    have hj := j.isLt
    unfold regAddr
    omega
  · intro i
    exact (hf _ (by unfold memAddr; omega)).trans (h.mem i)
  · intro i
    exact (hf _ (by unfold tapeAddr; omega)).trans (h.tape i)
  · exact hB
  · exact (hf _ (by omega)).trans h.base

end MachineKit.RealExpanded
