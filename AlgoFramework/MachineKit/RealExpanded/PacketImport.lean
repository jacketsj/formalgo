import MachineKit.RealExpanded.PacketSetup
import MachineKit.Wide.Initial

/-!
# Initialize a portable structural region from actual shared memory

The explicit input adapter reads the caller's contiguous natural-
coded real array, emits the original natural compiler packets into
a fresh blank arena, and resets its fixed-size register bank. It
establishes the precise initial-state representation needed by the
expanded certificate theorem. No precomputed mathematical tape
or hidden traversal is supplied to the running program.
-/
namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine Engine.NativeReal
open MachineKit.Portable (regAddr)

/-- Actual native input adapter. Supply source base and length in
cells 22 and 23 and natural arena base in cell 24. -/
def importPackets : Code :=
  (PacketScan.setup.thenDo PacketScan.code).thenDo PacketScan.clearRegisters

-- Sketch: Run the six-instruction setup on the original controls,
-- scan the actual source array and clear the sixteen source
-- registers. The scan's exact write set leaves all original
-- source values and unrelated physical payload cells unchanged.
theorem import_trace (S n B : Nat) (t : Memory) (hs : t.read 22 = (S:ℝ))
    (hn : t.read 23 = (n:ℝ)) (hb : t.read 24 = (B:ℝ))
    (hS : 25 ≤ S) (hSB : S+n ≤ B) :
    ∃ u, importPackets.Runs sem t u (8*n+23) ∧ (∀ a<16, u.read a=0) ∧
      (∀ j<n, u.read (tapeAddr B (3+3*j))=1 ∧
        u.read (tapeAddr B (3+3*j+1))=t.read (S+j)) ∧
      PreservesOutside t u (fun a => a<24 ∨ PacketScan.payloadCell (B+12) n a) := by
  obtain ⟨v,hv,hsrc,hend,hdst,h1,h4,hframe⟩ := PacketScan.setup_runs S n B t hs hn hb
  obtain ⟨w,hw,_,_,_,_,_,hpacket,hrest⟩ := PacketScan.runs S (B+12) n v hsrc hend hdst h1 h4 hS (by omega)
  obtain ⟨u,hu,hzero,hclear⟩ := PacketScan.clearRegisters_runs w
  refine ⟨u,?_,hzero,?_,?_⟩
  · simpa only [show 6+(8*n+1)+16=8*n+23 by omega,importPackets] using (hv.thenDo hw).thenDo hu
  · intro i hi
    obtain ⟨hm,hp⟩ := hpacket i hi
    rw [hframe (S+i) (by omega)] at hp
    have he1 : tapeAddr B (3+3*i)=B+12+12*i := by unfold tapeAddr; omega
    have he2 : tapeAddr B (3+3*i+1)=B+12+12*i+4 := by unfold tapeAddr; omega
    rw [he1,he2,hclear _ (by omega),hclear _ (by omega)]
    exact ⟨hm,hp⟩
  · intro a ha
    exact (hclear a (by intro h; exact ha (.inl (by omega)))).trans
      ((hrest a ha).trans (hframe a (fun h => ha (.inl h))))

-- Sketch: An untouched cell of a freshly blank arena remains
-- blank. The first three logical tape cells are the original
-- zero header, and out-of-range logical cells are also zero.
private theorem initial_header (xs : List Nat) (i : Nat) (hi : i<3) :
    (MachineKit.Wide.initial xs).tape i = 0 := by
  have he : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases he with rfl | rfl | rfl <;> rfl

/-- Run the physical import from actual natural-valued contiguous
source words in the shared real region. The caller owns a blank
natural arena. Both the preserved-input and initialized-output
representations concern the exact same physical memory.
-/
-- Sketch: The scan supplies each packet's marker and payload;
-- every blank terminator and unvisited tape or heap cell stays
-- blank by its exact write-set theorem. Register clearing and
-- protected base preservation establish the complete source view.
theorem import_initial (S B : Nat) (xs : List Nat) (t : Memory)
    (hs : t.read 22 = (S:ℝ)) (hn : t.read 23 = (xs.length:ℝ)) (hb : t.read 24 = (B:ℝ))
    (hS : 25 ≤ S) (hSB : S+xs.length ≤ B)
    (hsource : ∀ j (hj : j<xs.length), t.read (S+j) = (xs[j]:ℝ))
    (htape : ∀ i, t.read (tapeAddr B i)=0) (hmem : ∀ i, t.read (memAddr B i)=0) :
    ∃ u, importPackets.Runs sem t u (8*xs.length+23) ∧
      Rep B (MachineKit.Wide.initial xs) u ∧ PreservesOutside t u (structuralCell B) := by
  obtain ⟨u,hu,hregs,hpacket,hframe⟩ := import_trace S xs.length B t hs hn hb hS hSB
  have hB : 25 ≤ B := by omega
  refine ⟨u,hu,?_,?_⟩
  · constructor
    · intro r
      simpa [MachineKit.Wide.initial] using hregs (regAddr r) r.isLt
    · intro i
      have he : ¬(memAddr B i < 24 ∨ PacketScan.payloadCell (B+12) xs.length (memAddr B i)) := by
        rintro (h | ⟨j,hj,h | h⟩) <;> unfold memAddr at h <;> omega
      simpa [MachineKit.Wide.initial] using (hframe _ he).trans (hmem i)
    · intro i
      by_cases hlow : i<3
      · have he : ¬(tapeAddr B i < 24 ∨ PacketScan.payloadCell (B+12) xs.length (tapeAddr B i)) := by
          rintro (h | ⟨j,hj,h | h⟩) <;> unfold tapeAddr at h <;> omega
        rw [hframe _ he,htape,initial_header xs i hlow]
        simp
      · by_cases hhigh : 3+3*xs.length ≤ i
        · have he : ¬(tapeAddr B i < 24 ∨ PacketScan.payloadCell (B+12) xs.length (tapeAddr B i)) := by
            rintro (h | ⟨j,hj,h | h⟩) <;> unfold tapeAddr at h <;> omega
          rw [hframe _ he,htape,MachineKit.Wide.initial_tape_zero xs hhigh]
          simp
        · let j := (i-3)/3
          have hj : j<xs.length := by unfold j; omega
          have heq : i=3+3*j ∨ i=3+3*j+1 ∨ i=3+3*j+2 := by unfold j; omega
          have hinit := MachineKit.Wide.initial_packet xs j hj
          obtain ⟨hm,hp⟩ := hpacket j hj
          rcases heq with he | he | he
          · rw [he,hinit.1,Nat.cast_one]
            exact hm
          · rw [he,hinit.2.1,hp,hsource j hj]
          · have hnone : ¬(tapeAddr B i < 24 ∨ PacketScan.payloadCell (B+12) xs.length (tapeAddr B i)) := by
              rintro (h | ⟨l,hl,h | h⟩) <;> unfold tapeAddr at h <;> omega
            rw [hframe _ hnone,htape,he,hinit.2.2]
            simp
    · exact hB
    · have he : ¬(24 < 24 ∨ PacketScan.payloadCell (B+12) xs.length 24) := by
        rintro (h | ⟨j,hj,h | h⟩) <;> omega
      exact (hframe _ he).trans hb
  · apply hframe.mono
    rintro a (h | ⟨j,hj,h | h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨3+3*j,Or.inl (by unfold tapeAddr; omega)⟩
    · exact Or.inr ⟨3+3*j+1,Or.inl (by unfold tapeAddr; omega)⟩

-- Sketch: The caller's materialized contiguous code words form a
-- represented segment. Their indexed reads supply the input scan.
theorem import_segment (B : Nat) (xs : List Nat) (seg : Segment) (hlen : seg.length = xs.length)
    (t : Memory) (hrep : seg.Rep (fun j => (xs[(j.cast hlen).val]:ℝ)) t)
    (hs : t.read 22 = (seg.base:ℝ)) (hn : t.read 23 = (xs.length:ℝ))
    (hb : t.read 24 = (B:ℝ)) (hS : 25 ≤ seg.base) (hSB : seg.base+xs.length ≤ B)
    (htape : ∀ i, t.read (tapeAddr B i)=0) (hmem : ∀ i, t.read (memAddr B i)=0) :
    ∃ u, importPackets.Runs sem t u (8*xs.length+23) ∧ Rep B (MachineKit.Wide.initial xs) u ∧
      PreservesOutside t u (structuralCell B) := by
  apply import_initial seg.base B xs t hs hn hb hS hSB _ htape hmem
  intro j hj
  exact hrep ⟨j,by rw [hlen]; exact hj⟩

end MachineKit.RealExpanded
