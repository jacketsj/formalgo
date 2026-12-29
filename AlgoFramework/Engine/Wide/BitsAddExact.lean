import Engine.Wide.BitsAdd

/-! The fixed-width operation laws apply to arbitrary binary
columns of the same length, including the internal accumulators
and shifted operands of multiplication and division. -/
namespace Engine.Wide.Bits
open Engine MachineKit.Control

def Binary (xs : List Nat) : Prop := ∀ b∈xs,b≤1

def PairOK (x : Pair) : Prop := x.2.length=x.1.length ∧ Binary x.1 ∧ Binary x.2

-- Sketch: Every fixed-width encoding is a binary column.
theorem pair_encode (L a b : Nat) : PairOK (encode L a,encode L b) :=
  ⟨by simp,fun _ hb=>mem_encode hb,fun _ hb=>mem_encode hb⟩

namespace Ripple
-- Sketch: The ripple writes only existing positions, even on
-- arbitrary nonbinary input.
theorem scanned_length (x : Input) (i : Nat) : (scanned x i).1.length=width x := by
  induction i with
  | zero => simp [scanned,start]
  | succ i ih =>
    unfold scanned
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (((scanned x i).1.set i _).length)=_
    rw [List.length_set,ih]

theorem output_length (x : Input) : (output x).1.length=width x := scanned_length x _
end Ripple

theorem add_length (x : Pair) : (add x).length=x.1.length := Ripple.output_length (0,x)
theorem sub_length (x : Pair) : (sub x).length=x.1.length := Ripple.output_length (1,x)

-- Sketch: The mode-zero ripple reads the original digits.
private theorem rhs_add (x : Pair) (h : PairOK x) : Ripple.rhs (0,x)=x.2 := by
  unfold Ripple.rhs
  calc
    _ = x.2.map id := by
      apply List.map_congr_left
      intro b hb
      exact min_eq_right (h.2.2 _ hb)
    _ = _ := List.map_id _

theorem add_exact (x : Pair) (h : PairOK x) :
    Binary (add x) ∧ decode (add x)=(decode x.1+decode x.2)%2^x.1.length := by
  obtain ⟨hl,hb,hc,he⟩ := Ripple.exact_output (0,x) h
  rw [rhs_add x h] at he
  change decode (add x)+2^x.1.length*(addCarry x).2=decode x.1+decode x.2+0 at he
  rw [Nat.add_zero] at he
  refine ⟨hb,?_⟩
  rw [← he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  rw [← add_length x]
  exact decode_lt hb

-- Sketch: Complementing the second operand and supplying the
-- initial one adds precisely the full radix minus that operand.
theorem sub_carry_exact (x : Pair) (h : PairOK x) :
    Binary (sub x) ∧ (subCarry x).2≤1 ∧
    decode (sub x)+2^x.1.length*(subCarry x).2+decode x.2=decode x.1+2^x.1.length := by
  obtain ⟨hl,hb,hc,he⟩ := Ripple.exact_output (1,x) h
  have hr : Ripple.rhs (1,x)=x.2.map (fun b=>1-b) := by
    unfold Ripple.rhs
    apply List.map_congr_left
    intro b hb
    simp [Ripple.rhsBit,min_eq_right (h.2.2 _ hb)]
  rw [hr] at he
  have hh := complement_sum x.2 h.2.2
  rw [h.1] at hh
  change decode (sub x)+2^x.1.length*(subCarry x).2 =
    decode x.1+decode (x.2.map fun b=>1-b)+1 at he
  exact ⟨hb,hc,by omega⟩

-- Sketch: The final carry detects whether the complemented sum
-- crossed the radix. The retained low column lies below that radix.
theorem sub_carry_zero (x : Pair) (h : PairOK x) :
    (subCarry x).2=0 ↔ decode x.1<decode x.2 := by
  obtain ⟨hb,hc,he⟩ := sub_carry_exact x h
  have hl := decode_lt hb
  rw [sub_length] at hl
  have hc' : (subCarry x).2=0 ∨ (subCarry x).2=1 := by omega
  rcases hc' with hc' | hc'
  · rw [hc',mul_zero] at he
    simp [hc']
    omega
  · rw [hc',mul_one] at he
    simp [hc']
    omega

-- Sketch: In the non-underflow case the carry is one, leaving
-- the exact ordinary difference in the low column.
theorem sub_exact (x : Pair) (h : PairOK x) (hle : decode x.2≤decode x.1) :
    Binary (sub x) ∧ decode (sub x)=decode x.1-decode x.2 := by
  obtain ⟨hb,hc,he⟩ := sub_carry_exact x h
  have hn : (subCarry x).2≠0 := fun hz => by have hr := (sub_carry_zero x h).mp hz; omega
  have hc' : (subCarry x).2=1 := by omega
  rw [hc',mul_one] at he
  exact ⟨hb,by omega⟩

-- Sketch: Expose the leading comparison digit and its padding
-- through the exact consecutive-index list.
private theorem flag_shape (z : Ripple.State) (h : z.1.length>0) :
    flagOutput z=(1-z.2)::List.replicate (z.1.length-1) 0 := by
  cases hz : z.1.length with
  | zero => omega
  | succ L =>
    unfold flagOutput
    rw [hz,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp [flagCell,Function.comp_def,List.map_const',List.length_range]

-- Sketch: With a positive width, the flag's first cell is its
-- complete decoded value and all later cells are zero.
theorem less_exact (x : Pair) (h : PairOK x) (hp : 0<x.1.length) :
    less x=encode x.1.length (if decode x.1<decode x.2 then 1 else 0) := by
  have hz := Ripple.output_length (1,x)
  have hf : (subCarry x).1.length=x.1.length := hz
  have hc := (sub_carry_exact x h).2.1
  have hq := sub_carry_zero x h
  have hflag : 1-(subCarry x).2=(if decode x.1<decode x.2 then 1 else 0) := by
    by_cases ht : decode x.1<decode x.2
    · rw [hq.mpr ht,if_pos ht]
    · have hn := fun h => ht (hq.mp h)
      rw [show (subCarry x).2=1 by omega,if_neg ht]
  unfold less
  rw [flag_shape _ (by rw [hf]; exact hp),hf]
  cases hL : x.1.length with
  | zero => omega
  | succ L =>
    rw [hflag]
    split <;> simp [encode,encode_zero]

theorem lessCost (x : Pair) : lessRegion.plan.cost x≤6*x.1.length+13 := by
  change 1+(3*x.1.length+7)+(3*(subCarry x).1.length+5)≤_
  rw [show (subCarry x).1.length=x.1.length from Ripple.output_length _]
  omega

end Engine.Wide.Bits
