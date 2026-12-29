import BlockFlow.MaxFlow.Public.WritePayload
import MachineKit.Wide.Seed

/-! Match the physical packet coordinate calculation with the
ordinary initial natural RAM tape, including the blank regions
before and after the input packets. -/
namespace BlockFlow.MaxFlow.Public.Write
open Engine MachineKit.Wide

-- Sketch: The offset 19 is the sixteen-register prefix plus the
-- three-cell tape header. Each active packet has a marker, a value
-- and a zero terminator, exactly as in the source input tape.
theorem seed_word (x : Data) (s : Nat) :
    seedValue (T x.2) (payload x) s=
      if capWord x.2 s then 2^(W x.2) else scalarWord x s := by
  let i := packetIndex s
  let j := packetTag s
  have hj : j<3 := Nat.mod_lt _ (by decide)
  have hcap (h : ¬active x.2 s) : ¬capWord x.2 s := fun hc=>h hc.1
  by_cases hr : s<16
  · have hn : ¬active x.2 s := fun ha=>by have := ha.1; omega
    rw [if_neg (hcap hn)]
    simp [seedValue,hr,scalarWord,hn]
  · by_cases ht : s<16+T x.2
    · unfold seedValue
      rw [if_neg hr,if_pos ht]
      by_cases hh : s<19
      · have hn : ¬active x.2 s := fun ha=>by have := ha.1; omega
        rw [if_neg (hcap hn)]
        simp only [scalarWord,if_neg hn]
        change Coordinates.read (inputTapeWords (payload x)) (s-16)=0
        unfold inputTapeWords Coordinates.read
        rw [List.getElem?_append_left (by simp; omega)]
        have he : s-16=0 ∨ s-16=1 ∨ s-16=2 := by omega
        rcases he with h|h|h <;> rw [h] <;> rfl
      · have he : s-16=3+3*i+j := by
          have hm := Nat.mod_add_div (s-19) 3
          change (s-19)%3+3*((s-19)/3)=s-19 at hm
          change s-16=3+3*((s-19)/3)+(s-19)%3
          omega
        by_cases hi : i<payloadLength x.2
        · have ha : active x.2 s := ⟨by omega,ht,hi⟩
          have hi' : i<(payload x).length := by rw [payload_length]; exact hi
          obtain ⟨h0,h1,h2⟩ := initial_packet (payload x) i hi'
          rw [he]
          have hread : (payload x)[i]=Coordinates.read (payload x) i := by
            simp [Coordinates.read,List.getElem?_eq_getElem hi']
          have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
          rcases hj' with hz|hz|hz
          · have hn : ¬capWord x.2 s := fun hc=>by have ht : j=1 := hc.2.1; omega
            rw [if_neg hn,hz,Nat.add_zero,h0]
            unfold scalarWord
            change 1=(if active x.2 s then if j=0 then 1 else _ else 0)
            simp [ha,hz]
          · rw [hz,h1,hread,payload_read]
            have heq : capWord x.2 s ↔ i=capIndex x.2 :=
              ⟨fun hc=>hc.2.2,fun h=>⟨ha,hz,h⟩⟩
            by_cases hc : i=capIndex x.2
            · simp [hc,heq.mpr hc]
            · have hn := fun h=>hc (heq.mp h)
              rw [if_neg hn,if_neg hc]
              unfold scalarWord
              change scalarPayload x i=(if active x.2 s then if j=0 then 1 else if j=1 then scalarPayload x i else 0 else 0)
              simp [ha,hz]
          · have hn : ¬capWord x.2 s := fun hc=>by have ht : j=1 := hc.2.1; omega
            rw [if_neg hn,hz,h2]
            unfold scalarWord
            change 0=(if active x.2 s then if j=0 then 1 else if j=1 then _ else 0 else 0)
            simp [ha,hz]
        · have hn : ¬active x.2 s := fun ha=>hi ha.2.2
          rw [if_neg (hcap hn)]
          simp only [scalarWord,if_neg hn]
          exact initial_tape_zero _ (by rw [payload_length,he]; omega)
    · have hn : ¬active x.2 s := fun ha=>ht ha.2.1
      rw [if_neg (hcap hn)]
      simp [seedValue,hr,ht,scalarWord,hn]

end BlockFlow.MaxFlow.Public.Write
