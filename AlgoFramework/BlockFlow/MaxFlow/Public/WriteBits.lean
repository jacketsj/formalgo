import BlockFlow.MaxFlow.Public.WritePlan
import BlockFlow.MaxFlow.Public.WritePacket

/-! Per-cell correctness and exact initial bank. The proof can
use the original large setting as a natural value. In the
executable plan it is introduced solely as an index equality. -/
namespace BlockFlow.MaxFlow.Public.Write
open Engine Engine.Wide MachineKit.Wide

-- Sketch: After d single divisions the ordinary scalar is its
-- quotient by the place value. This power is only a proof term.
theorem quotient_eq (v d : Nat) : quotient v d=v/2^d := by
  induction d with
  | zero => simp [quotient]
  | succ d ih =>
    unfold quotient
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change quotient v d/2=_
    rw [ih,Nat.div_div_eq_div_mul,pow_succ]

-- Sketch: Removing one encoded head performs the same division.
theorem encode_digit (w v d : Nat) (hd : d<w) :
    Coordinates.read (Bits.encode w v) d=quotient v d%2 := by
  induction w generalizing v d with
  | zero => omega
  | succ w ih =>
    cases d with
    | zero => rfl
    | succ d =>
      change Coordinates.read (Bits.encode w (v/2)) d=quotient v (d+1)%2
      rw [ih _ _ (by omega),quotient_eq,quotient_eq,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2]

-- Sketch: A single power of two has exactly its exponent digit
-- set. This also covers a power beyond the supplied bit width.
theorem power_digit (v d : Nat) : quotient (2^v) d%2=(if d=v then 1 else 0) := by
  rw [quotient_eq]
  rcases lt_trichotomy d v with h|rfl|h
  · have he : v=d+(v-d) := by omega
    obtain ⟨k,hk⟩ : ∃ k, v-d=k+1 := ⟨v-d-1,by omega⟩
    conv_lhs => rw [he,pow_add,hk]
    rw [Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),pow_succ,Nat.mul_mod_left]
    simp [show d≠v by omega]
  · rw [Nat.div_self (Nat.pow_pos (by decide : 0<2))]
    simp
  · have hg : 2^v<2^d := Nat.pow_lt_pow_right (by decide) h
    rw [Nat.div_eq_of_lt hg]
    simp [show d≠v by omega]

-- Sketch: The ordinary digit uses the quotient scan. The
-- distinguished setting uses the same singleton digit as the
-- mathematical encoding of the power.
theorem cell_exact (x : Data) (i : Nat) (hL : 0<L x.2) :
    cell x i=Coordinates.read (Bits.encode (L x.2)
      (seedValue (T x.2) (payload x) (slot (x,i)))) (digit (x,i)) := by
  have hd : digit (x,i)<L x.2 := Nat.mod_lt _ hL
  rw [encode_digit _ _ _ hd,seed_word]
  by_cases hc : capWord x.2 (slot (x,i))
  · rw [if_pos hc,power_digit]
    unfold cell selector finishCell
    rw [if_pos hc]
    by_cases h : digit (x,i)=W x.2 <;> simp [h]
  · rw [if_neg hc]
    unfold cell selector finishCell
    rw [if_neg hc]
    rfl

-- Sketch: Each flat cell belongs to the unique quotient/remainder
-- block and digit. The existing packed-slice theorem identifies
-- that same coordinate of the source bank.
theorem bank_exact (x : Data) :
    bank x=seed (L x.2) (T x.2) (payload x) := by
  apply List.ext_getElem
  · simp [bank,seed_length,size]
  · intro i hi hj
    let l := L x.2
    let t := T x.2
    let n := 16+t+t
    have hi' : i<n*l := by simpa [bank,size,l,t,n] using hi
    have hl : 0<l := by
      by_contra! hn
      have hz : l=0 := by omega
      simp [hz] at hi'
    let s := slot (x,i)
    let d := digit (x,i)
    have hs : s<n := (Nat.div_lt_iff_lt_mul hl).2 hi'
    have hd : d<l := Nat.mod_lt _ hl
    have he : s*l+d=i := by
      change (i/l)*l+i%l=i
      have hh := Nat.mod_add_div i l
      rw [Nat.mul_comm]
      omega
    let f := seedValue t (payload x)
    have hslice := packBits_slice l n f hs
    have hread := congrArg (fun ys : List Nat=>Coordinates.read ys d) hslice
    change Coordinates.read (((packBits l n f).drop (s*l)).take l) d=Coordinates.read (Bits.encode l (f s)) d at hread
    unfold Coordinates.read at hread
    rw [List.getElem?_take_of_lt hd,List.getElem?_drop,he] at hread
    change (seed l t (payload x))[i]?.getD 0=Coordinates.read (Bits.encode l (f s)) d at hread
    rw [List.getElem?_eq_getElem hj] at hread
    simp only [Option.getD_some] at hread
    change (bank x)[i]=(seed l t (payload x))[i]
    simp only [bank,List.getElem_map,List.getElem_range]
    exact (cell_exact x i hl).trans hread.symm

end BlockFlow.MaxFlow.Public.Write
