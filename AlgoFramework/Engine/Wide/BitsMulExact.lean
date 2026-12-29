import Engine.Wide.BitsMul

/-! The shifting addend represents the corresponding power of two
times the first operand, and the accumulator represents its product
with the occupied low prefix of the multiplier, modulo the radix. -/
namespace Engine.Wide.Bits.Mul
open Engine Engine.Wide.Bits

private theorem bit_le (p : Env) (i : Nat) : bit p i≤1 := min_le_left ..

private theorem selected_eq (v : Visit) (h : Binary v.2.1.1) :
    selected v=if bit v.1 v.2.2=0 then List.replicate v.2.1.1.length 0 else v.2.1.1 := by
  by_cases hb : bit v.1 v.2.2=0
  · rw [if_pos hb]
    unfold selected
    have he : maskCell v=(fun _=>0) := by funext j; unfold maskCell; rw [hb,zero_mul]
    rw [he]
    simp [List.map_const']
  · have h1 := bit_le v.1 v.2.2
    have he : bit v.1 v.2.2=1 := by omega
    rw [if_neg hb]
    apply List.ext_getElem
    · simp [selected]
    · intro i hi hj
      have hread : min 1 (Coordinates.read v.2.1.1 i)=v.2.1.1[i] := by
        rw [Coordinates.read,List.getElem?_eq_getElem hj]
        exact min_eq_right (h _ (List.getElem_mem hj))
      simp only [selected,List.getElem_map,List.getElem_range,maskCell,he,one_mul,hread]

private theorem selected_len (v : Visit) : (selected v).length=v.2.1.1.length := by simp [selected]

private theorem selected_binary (v : Visit) (h : Binary v.2.1.1) : Binary (selected v) := by
  rw [selected_eq v h]
  split
  · intro b hb
    have he := List.eq_of_mem_replicate hb
    omega
  · exact h

private theorem selected_decode (v : Visit) (h : Binary v.2.1.1) :
    decode (selected v)=bit v.1 v.2.2*decode v.2.1.1 := by
  have hbit := bit_le v.1 v.2.2
  rw [selected_eq v h]
  split
  · simp_all
  · have hh : bit v.1 v.2.2=1 := by omega
    simp [hh]

structure Inv (x : Pair) (i : Nat) (z : State) : Prop where
  base : Binary z.1
  acc : Binary z.2
  baseValue : decode z.1=(2^i * decode x.1)%2^x.1.length
  accValue : decode z.2=(decode x.1 * decode (x.2.take i))%2^x.1.length

private theorem start_inv (x : Pair) (h : PairOK x) : Inv x 0 (start x) := by
  refine ⟨h.2.1,?_,?_,?_⟩
  · intro b hb
    have he := List.eq_of_mem_replicate hb
    omega
  · simp [start,Nat.mod_eq_of_lt (decode_lt h.2.1)]
  · simp [start,decode]

-- Sketch: The selected addend equals the current multiplier digit
-- times the shifting operand. Both updates discard only radix
-- multiples, preserving the prefix multiplication invariant.
private theorem step_inv (x : Pair) (h : PairOK x) (i : Nat) (hi : i<x.1.length)
    (hz : Inv x i (scanned x i)) : Inv x (i+1) (step (env x) (scanned x i) i) := by
  let z := scanned x i
  let L := x.1.length
  let M := 2^L
  let a := decode x.1
  let p := decode (x.2.take i)
  let b := bit (env x) i
  let v : Visit := (env x,z,i)
  have hs := scanned_shape x i
  have hb := selected_binary v hz.base
  have hlen := selected_len v
  have he : PairOK (z.2,selected v) := ⟨by change (selected v).length=z.2.length; rw [hlen]; exact hs.1.trans hs.2.symm,hz.acc,hb⟩
  have hAdd := add_exact _ he
  have hi' : i<x.2.length := by rw [h.1]; exact hi
  have hread : b=Coordinates.read x.2 i := by
    change min 1 (Coordinates.read x.2 i)=_
    apply min_eq_right
    rw [Coordinates.read,List.getElem?_eq_getElem hi']
    exact h.2.2 _ (List.getElem_mem hi')
  refine ⟨shift_binary _ hz.base,hAdd.1,?_,?_⟩
  · change decode (shift (0,z.1))=(2^(i+1)*a)%M
    rw [shift_exact _ hz.base]
    change (2*decode z.1+min 1 0)%2^z.1.length=_
    rw [show z.1.length=L from hs.1,hz.baseValue]
    simp only [Nat.min_zero,Nat.add_zero,pow_succ]
    change 2*((2^i*a)%M)%M=(2^i*2*a)%M
    rw [Nat.mul_mod_mod,show 2*(2^i*a)=2^i*2*a by ring]
  · change decode (add (z.2,selected v))=(a*decode (x.2.take (i+1)))%M
    rw [hAdd.2]
    change (decode z.2+decode (selected v))%2^z.2.length=_
    rw [show z.2.length=L from hs.2,selected_decode v hz.base,hz.accValue,hz.baseValue]
    change ((a*p)%M+b*((2^i*a)%M))%M=_
    calc
      _ = (a*p+b*((2^i*a)%M))%M := Nat.mod_add_mod ..
      _ = (a*p+(b*((2^i*a)%M))%M)%M := (Nat.add_mod_mod ..).symm
      _ = (a*p+(b*(2^i*a))%M)%M := by rw [Nat.mul_mod_mod]
      _ = (a*p+b*(2^i*a))%M := Nat.add_mod_mod ..
      _ = _ := by rw [hread,decode_take_succ _ _ hi']; congr 1; ring

-- Sketch: Induction over the real controller's indexed fold.
theorem scanned_inv (x : Pair) (h : PairOK x) (i : Nat) (hi : i≤x.1.length) :
    Inv x i (scanned x i) := by
  induction i with
  | zero => exact start_inv x h
  | succ i ih =>
    unfold scanned
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact step_inv x h i (by omega) (ih (by omega))

theorem exact_output (x : Pair) (h : PairOK x) :
    Binary (output x) ∧ (output x).length=x.1.length ∧
      decode (output x)=(decode x.1*decode x.2)%2^x.1.length := by
  have hi := scanned_inv x h x.1.length le_rfl
  have hs := hi.accValue
  rw [← h.1,List.take_length,h.1] at hs
  exact ⟨hi.acc,(scanned_shape x _).2,hs⟩

end Engine.Wide.Bits.Mul

namespace Engine.Wide.Bits
open Engine MachineKit.Control

def mul := Mul.output
noncomputable def mulRegion : VerifiedRegion mul := Mul.region

theorem mulCost (x : Pair) : mulRegion.plan.cost x≤40*(x.1.length+1)^2 := le_rfl

-- Sketch: A fitting product needs no high-digit truncation.
theorem mul_exact (L a b : Nat) (ha : a<2^L) (hb : b<2^L) (hc : a*b<2^L) :
    mul (encode L a,encode L b)=encode L (a*b) := by
  obtain ⟨hd,hl,he⟩ := Mul.exact_output _ (pair_encode L a b)
  simp only [length_encode] at hl he
  rw [decode_encode ha,decode_encode hb,Nat.mod_eq_of_lt hc] at he
  have hh := encode_decode hd
  rw [hl,he] at hh
  exact hh.symm

end Engine.Wide.Bits
