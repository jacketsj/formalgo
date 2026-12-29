import Engine.Wide.ArithmeticDispatch

/-! # Arithmetic dispatch correctness

For represented, nonoverflowing mathematical operands, each
selected region returns the exact fixed-width encoding. The final
all-path bit clamp fixes such an answer. Zero width is covered:
both operands are zero, so comparison cannot return a one-bit value.
-/
namespace Engine.Wide.VM

open Engine

private theorem add_encode {L a b : Nat} (ha : a < 2^L) (hb : b < 2^L) (hs : a+b < 2^L) :
    Bits.add (Bits.encode L a,Bits.encode L b)=Bits.encode L (a+b) := by
  have h := Bits.add_exact _ (Bits.pair_encode L a b)
  have he : Bits.decode (Bits.add (Bits.encode L a,Bits.encode L b))=a+b := by
    simpa only [Bits.decode_encode ha,Bits.decode_encode hb,Bits.length_encode,Nat.mod_eq_of_lt hs] using h.2
  calc
    _ = Bits.encode (Bits.add (Bits.encode L a,Bits.encode L b)).length
        (Bits.decode (Bits.add (Bits.encode L a,Bits.encode L b))) := (Bits.encode_decode h.1).symm
    _ = _ := by rw [Bits.add_length,Bits.length_encode,he]

private theorem sub_encode {L a b : Nat} (ha : a < 2^L) (hb : b < 2^L) (hs : b ≤ a) :
    Bits.sub (Bits.encode L a,Bits.encode L b)=Bits.encode L (a-b) := by
  have h := Bits.sub_exact _ (Bits.pair_encode L a b) (by rwa [Bits.decode_encode ha,Bits.decode_encode hb])
  have he : Bits.decode (Bits.sub (Bits.encode L a,Bits.encode L b))=a-b := by
    simpa only [Bits.decode_encode ha,Bits.decode_encode hb] using h.2
  calc
    _ = Bits.encode (Bits.sub (Bits.encode L a,Bits.encode L b)).length
        (Bits.decode (Bits.sub (Bits.encode L a,Bits.encode L b))) := (Bits.encode_decode h.1).symm
    _ = _ := by rw [Bits.sub_length,Bits.length_encode,he]

private theorem less_encode {L a b : Nat} (ha : a < 2^L) (hb : b < 2^L) :
    Bits.less (Bits.encode L a,Bits.encode L b)=Bits.encode L (if a < b then 1 else 0) := by
  cases L with
  | zero => rfl
  | succ L =>
    have h := Bits.less_exact _ (Bits.pair_encode (L+1) a b) (by simp)
    simpa only [Bits.decode_encode ha,Bits.decode_encode hb,Bits.length_encode] using h

-- Sketch: Every branch is instantiated with its own exact operation
-- law. The explicit subtraction premise rules out only underflow.
theorem raw_dispatch_exact (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·))
    (op c L a b : Nat) (ha : a < 2^L) (hb : b < 2^L)
    (hs : op=2 → b ≤ a) (hc : calculate op c a b < 2^L) :
    rawDispatch mul div (op,c,L,Bits.encode L a,Bits.encode L b)=result op c L a b := by
  by_cases h0 : op=0
  · subst op
    rfl
  by_cases h1 : op=1
  · subst op
    have he : a+b < 2^L := by simpa [calculate] using hc
    simpa [rawDispatch,operandReply,arithmeticPair,withFlag,result,calculate] using
      congrArg withFlag (add_encode ha hb he)
  by_cases h2 : op=2
  · subst op
    simpa [rawDispatch,operandReply,arithmeticPair,withFlag,result,calculate] using
      congrArg withFlag (sub_encode ha hb (hs rfl))
  by_cases h3 : op=3
  · subst op
    have he : a*b < 2^L := by simpa [calculate] using hc
    simpa [rawDispatch,operandReply,arithmeticPair,withFlag,result,calculate] using
      congrArg withFlag (mul.exact L a b ha hb he)
  by_cases h4 : op=4
  · subst op
    have he : a/b < 2^L := by simpa [calculate] using hc
    simpa [rawDispatch,operandReply,arithmeticPair,withFlag,result,calculate] using
      congrArg withFlag (div.exact L a b ha hb he)
  by_cases h5 : op=5
  · subst op
    simpa [rawDispatch,operandReply,arithmeticPair,withFlag,result,calculate] using
      congrArg withFlag (less_encode ha hb)
  by_cases h11 : op=11
  · subst op
    simpa [rawDispatch,equalityReply,arithmeticPair,result,calculate] using equal_reply_encode ha hb
  · simp [rawDispatch,result,calculate,copyReply,h0,h1,h2,h3,h4,h5,h11]

theorem dispatch_exact (mul : BinaryProvider (·*·)) (div : BinaryProvider (·/·))
    (op c L a b : Nat) (ha : a < 2^L) (hb : b < 2^L)
    (hs : op=2 → b ≤ a) (hc : calculate op c a b < 2^L) :
    dispatch mul div (op,c,L,Bits.encode L a,Bits.encode L b)=result op c L a b := by
  unfold dispatch
  rw [raw_dispatch_exact mul div op c L a b ha hb hs hc]
  unfold result
  exact clamp_encode _ _ _ (by split <;> decide)

end Engine.Wide.VM
