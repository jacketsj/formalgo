import Engine.Wide.BitsAddExact

/-! The two fixed-width column operations used by binary schoolbook
multiplication and restoring division are fresh indexed fills.
Their lengths, including a single padding cell, are explicit. -/
namespace Engine.Wide.Bits
open Engine MachineKit.Control

abbrev ShiftInput := Nat × List Nat

def shiftCell (x : ShiftInput) (i : Nat) := if i=0 then min 1 x.1 else Coordinates.read x.2 (i-1)
def shift (x : ShiftInput) := (List.range x.2.length).map (shiftCell x)
def shiftPlan : Algorithm shift := Algorithm.tabulateAction (fun x : ShiftInput=>x.2.length) shiftCell
def shiftWork (x : ShiftInput) := 3*x.2.length+5

theorem shift_cost (x : ShiftInput) : shiftPlan.cost x ≤ shiftWork x := by
  change x.2.length+1+(2*x.2.length+3)+1≤_
  unfold shiftWork
  omega

instance : Growth shiftWork := by unfold shiftWork; infer_instance
noncomputable def shiftRegion : VerifiedRegion shift := verified_bounded(shiftPlan,shiftWork,shift_cost)

def pad (xs : List Nat) := (List.range (xs.length+1)).map (Coordinates.read xs)
def padPlan : Algorithm pad := Algorithm.tabulateAction (fun xs : List Nat=>xs.length+1) Coordinates.read
def padWork (xs : List Nat) := 3*xs.length+8

theorem pad_cost (xs : List Nat) : padPlan.cost xs≤padWork xs := by
  change xs.length+1+1+(2*(xs.length+1)+3)+1≤_
  unfold padWork
  omega

instance : Growth padWork := by unfold padWork; infer_instance
noncomputable def padRegion : VerifiedRegion pad := verified_bounded(padPlan,padWork,pad_cost)

@[simp] theorem shift_length (x : ShiftInput) : (shift x).length=x.2.length := by simp [shift]

-- Sketch: The high cells are copied from the preceding places,
-- and the newly introduced least significant digit is bounded.
theorem shift_binary (x : ShiftInput) (h : Binary x.2) : Binary (shift x) := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  have hi' : i<x.2.length := List.mem_range.mp hi
  unfold shiftCell
  split
  · omega
  · rw [Coordinates.read,List.getElem?_eq_getElem (by omega : i-1<x.2.length)]
    exact h _ (List.getElem_mem (by omega))

-- Sketch: The fresh shift writes the low bit followed by all
-- but the previous most significant place.
theorem shift_shape (x : ShiftInput) (h : 0<x.2.length) :
    shift x=min 1 x.1::x.2.take (x.2.length-1) := by
  apply List.ext_getElem
  · simp [shift,List.length_take,min_eq_left (show x.2.length-1≤x.2.length by omega)]
    omega
  · intro i hi hj
    have hk : i<x.2.length := by simpa using hi
    simp only [shift,List.getElem_map,List.getElem_range,shiftCell]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      rw [Coordinates.read,List.getElem?_eq_getElem (by omega : i<x.2.length)]
      simp

-- Sketch: Shifting one place doubles the low prefix, and adds
-- the new bit. Reduction modulo the radix discards the old high bit.
theorem shift_exact (x : ShiftInput) (h : Binary x.2) :
    decode (shift x)=(2*decode x.2+min 1 x.1)%2^x.2.length := by
  cases hL : x.2.length with
  | zero =>
    have hz : shift x=[] := List.length_eq_zero_iff.mp (by rw [shift_length,hL])
    rw [hz,decode,pow_zero,Nat.mod_one]
  | succ L =>
    rw [shift_shape x (by omega),hL,Nat.add_sub_cancel,decode]
    have hp : L≤x.2.length := by omega
    rw [decode_take_mod _ _ hp h,pow_succ]
    let a := decode x.2
    let q := 2^L
    let b := min 1 x.1
    have hb : b≤1 := min_le_left ..
    have hq : 0<q := Nat.pow_pos (by decide)
    have hr : b+2*(a%q)<q*2 := by have hh := Nat.mod_lt a hq; omega
    have he : 2*a+b=(b+2*(a%q))+(q*2)*(a/q) := by
      have hh := Nat.mod_add_div a q
      calc
        _ = 2*(a%q+q*(a/q))+b := by rw [hh]
        _ = _ := by ring
    change b+2*(a%q)=(2*a+b)%(q*2)
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

-- Sketch: The extra place copies default zero precisely at
-- the original length, while earlier cells are unchanged.
theorem pad_eq (xs : List Nat) : pad xs=xs++[0] := by
  unfold pad
  rw [List.range_succ,List.map_append,List.map_singleton]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [Coordinates.read,List.getElem?_eq_getElem hj]
  · simp [Coordinates.read]

@[simp] theorem pad_length (xs : List Nat) : (pad xs).length=xs.length+1 := by simp [pad_eq]
@[simp] theorem pad_decode (xs : List Nat) : decode (pad xs)=decode xs := by simp [pad_eq,decode_append,decode]

theorem pad_binary {xs : List Nat} (h : Binary xs) : Binary (pad xs) := by
  intro b hb
  rw [pad_eq,List.mem_append,List.mem_singleton] at hb
  exact hb.elim (h b) (fun e=>by rw [e]; decide)

end Engine.Wide.Bits
