import BlockFlow.MaxFlow.Public.ReadFraming
import MachineKit.Wide.Output

/-! # Exact physical readout of the public max-flow record

The VM places the output immediately after the input packets. The
finite checked scan observes only their payload slots and caps each
decoded natural. All three framing headers are preserved under their
declared length bound, even when rejected payload values are large.
-/
namespace BlockFlow.MaxFlow.Public.Read

open Engine Engine.Wide MachineKit.Wide Formalgo Formalgo.Lib.IR

-- Sketch: For a positive width the finite scan has at least one
-- position for each logical bank slot. A zero-width valid output has
-- only zero scalar words and empty lists, hence just five headers.
private theorem prefix_room {L T inputLen c : Nat} {xs : List Nat} {f : Nat → Nat}
    (hbank : Bank.Rep L (16+T+T) f xs) (y : Return.Output)
    (hroom : 3+3*(inputLen+(Code.encode (Value := Nat) y).length) ≤ T)
    (hfit : ∀ v∈Code.encode (Value := Nat) y,v < 2^L) :
    (Code.encode (Value := Nat) y).length ≤ count (L,inputLen,c,xs) := by
  by_cases hL : L=0
  · subst L
    have hz (v : Nat) (hv : v∈Code.encode (Value := Nat) y) : v=0 := by
      have ht := hfit v hv
      simp at ht
      exact ht
    have hf : y.2.2.1.length=0 := hz _ (by rw [code_packet]; simp [packet])
    have hm : y.2.2.2.1.length=0 := hz _ (by rw [code_packet]; simp [packet])
    have hl : y.2.2.2.2.length=0 := hz _ (by rw [code_packet]; simp [packet])
    rw [packet_length,hf,hm,hl]
    exact le_max_left 5 _
  · have hp : 0 < L := Nat.pos_of_ne_zero hL
    have hn : (Code.encode (Value := Nat) y).length ≤ 16+T+T := by omega
    have hd : (Code.encode (Value := Nat) y).length ≤ xs.length/L := by
      apply (Nat.le_div_iff_mul_le hp).2
      rw [hbank.1]
      exact Nat.mul_le_mul_right _ hn
    change (Code.encode (Value := Nat) y).length ≤  max 5 (xs.length/max 1 L)
    rw [max_eq_right (by omega : 1 ≤ L)]
    exact hd.trans (le_max_right _ _)

-- Sketch: A valid payload address is in the represented tape range.
-- The checked bank read therefore returns the exact binary word, and
-- capped Horner decoding gives the capped original payload value.
private theorem cell_rep {L T inputLen c : Nat} {xs : List Nat} {f : Nat → Nat}
    (hbank : Bank.Rep L (16+T+T) f xs) (y : Return.Output)
    (hroom : 3+3*(inputLen+(Code.encode (Value := Nat) y).length) ≤ T)
    (hfit : ∀ v∈Code.encode (Value := Nat) y,v < 2^L)
    (hprefix : ∀ j (hj : j < (Code.encode (Value := Nat) y).length),
      f (16+(3+3*inputLen+3*j+1))=(Code.encode (Value := Nat) y)[j])
    (j : Nat) (hj : j < (Code.encode (Value := Nat) y).length) :
    cell (L,inputLen,c,xs) j=min c (Code.encode (Value := Nat) y)[j] := by
  have hs : 16+(3+3*inputLen+3*j+1) < 16+T+T := by omega
  change min c (Bits.decode (Bank.read (L,16+(3+3*inputLen+3*j+1),xs)).1)=_
  rw [Bank.read_rep hbank _ hs,hprefix j hj,Bits.decode_encode (hfit _ (List.getElem_mem hj))]

-- Sketch: The finite scan contains the complete capped encoded
-- prefix, and the length-clamped parser agrees with that code.
theorem output_eq {L T inputLen c : Nat} {xs : List Nat} {f : Nat → Nat}
    (hbank : Bank.Rep L (16+T+T) f xs) (y : Return.Output)
    (hroom : 3+3*(inputLen+(Code.encode (Value := Nat) y).length) ≤ T)
    (hfit : ∀ v∈Code.encode (Value := Nat) y,v < 2^L)
    (hprefix : ∀ j (hj : j < (Code.encode (Value := Nat) y).length),
      f (16+(3+3*inputLen+3*j+1))=(Code.encode (Value := Nat) y)[j])
    (hf : y.2.2.1.length ≤ c) (hm : y.2.2.2.1.length ≤ c) (hl : y.2.2.2.2.length ≤ c) :
    output (L,inputLen,c,xs)=clipped c y := by
  let x : Input := (L,inputLen,c,xs)
  let e := Code.encode (Value := Nat) y
  have hcnt : e.length ≤ count x := prefix_room (c := c) hbank y hroom hfit
  have hs : e.length ≤ (scan x).length := hcnt.trans_eq (scan_length x).symm
  have htake : (scan x).take e.length=e.map (min c) := by
    apply List.ext_getElem
    · simp [List.length_take,min_eq_left hs]
    · intro j h₁ h₂
      have hj : j < e.length := by simpa using h₂
      have hjx : j < (scan x).length := hj.trans_le hs
      have hr : Coordinates.read (scan x) j=min c e[j] := by
        unfold scan
        rw [Coordinates.read_tabulate _ (hj.trans_le hcnt)]
        exact cell_rep hbank y hroom hfit hprefix j hj
      rw [Coordinates.read,List.getElem?_eq_getElem hjx] at hr
      rw [List.getElem_take,List.getElem_map]
      exact hr
  have hframe : scan x=Code.encode (Value := Nat) (clipped c y)++(scan x).drop e.length := by
    rw [code_clipped y c hf hm hl]
    change scan x=e.map (min c)++(scan x).drop e.length
    rw [← htake,List.take_append_drop]
  change parse (scan x)=_
  rw [hframe,parse_code]

/-- Variant of the physical VM tape correspondence, retaining the
explicit numerical cap at the public output boundary. -/
theorem output_tape {L T inputLen c : Nat} {xs : List Nat} {f : Nat → Nat} {st : NatState}
    (hbank : Bank.Rep L (16+T+T) f xs) (y : Return.Output)
    (hroom : 3+3*(inputLen+(Code.encode (Value := Nat) y).length) ≤ T)
    (hfit : ∀ v∈Code.encode (Value := Nat) y,v < 2^L)
    (htape : ∀ j < T,f (16+j)=st.tape j)
    (hprefix : ∀ j (hj : j < (Code.encode (Value := Nat) y).length),
      st.tape (3+3*inputLen+3*j+1)=(Code.encode (Value := Nat) y)[j])
    (hf : y.2.2.1.length ≤ c) (hm : y.2.2.2.1.length ≤ c) (hl : y.2.2.2.2.length ≤ c) :
    output (L,inputLen,c,xs)=clipped c y := by
  apply output_eq hbank y hroom hfit _ hf hm hl
  intro j hj
  rw [htape _ (by omega),hprefix j hj]

-- Sketch: If every encoded natural fits the cap, the complete
-- encoded record survives the clamp. Parsing recovers its original
-- value, rather than only the capped observation.
theorem clipped_eq (y : Return.Output) (c : Nat)
    (h : ∀ v∈Code.encode (Value := Nat) y,v ≤ c) : clipped c y=y := by
  have hf : y.2.2.1.length ≤ c := h _ (by rw [code_packet]; simp [packet])
  have hm : y.2.2.2.1.length ≤ c := h _ (by rw [code_packet]; simp [packet])
  have hl : y.2.2.2.2.length ≤ c := h _ (by rw [code_packet]; simp [packet])
  have he : (Code.encode (Value := Nat) y).map (min c)=Code.encode (Value := Nat) y := by
    calc
      _ = (Code.encode (Value := Nat) y).map id := by
        apply List.map_congr_left
        intro v hv
        exact min_eq_right (h _ hv)
      _ = _ := List.map_id _
  have hc := code_clipped y c hf hm hl
  rw [he] at hc
  have ht := parse_code (clipped c y) []
  rw [hc,parse_code y []] at ht
  exact ht.symm

end BlockFlow.MaxFlow.Public.Read
