import Engine.Wide.BitsDivDigit
import Engine.Wide.BitsUpdate

/-! Exact quotient and remainder induction for the restoring
controller. Its physical quotient occupies high positions.
The unvisited low suffix remains zero, so writing the next
digit adds its place value without shifting the whole column. -/
namespace Engine.Wide.Bits.Div
open Engine Engine.Wide.Bits

structure Inv (x : Pair) (i : Nat) (s : State) : Prop where
  rem : Binary s.1
  quo : Binary s.2
  unvisited : ∀ j<x.1.length-i, Coordinates.read s.2 j=0
  remBound : decode s.1<decode x.2
  value : ∃ q : Nat, decode s.2=2^(x.1.length-i)*q ∧
    decode (x.1.drop (x.1.length-i))=q*decode x.2+decode s.1

private theorem zeros_binary (L : Nat) : Binary (List.replicate L 0) := by
  intro b hb
  have he := List.eq_of_mem_replicate hb
  omega

private theorem initial (x : Pair) (hd : 0<decode x.2) : Inv x 0 (start x) := by
  refine ⟨zeros_binary _,zeros_binary _,?_,?_,0,?_,?_⟩
  · intro j hj
    have hj' : j<x.1.length := by omega
    simp [start,Coordinates.read,List.getElem?_replicate,hj']
  · simpa [start] using hd
  · simp [start]
  · simp [start,decode]

-- Sketch: The dividend suffix grows by one place. The quotient
-- digit is committed at that same position, previously zero.
-- The restored remainder equation supplies the new Euclidean
-- decomposition of the scanned prefix.
private theorem advance (x : Pair) (h : PairOK x) (hd : 0<decode x.2)
    (i : Nat) (hi : i<x.1.length) (hs : Inv x i (scanned x i)) :
    Inv x (i+1) (step (env x) (scanned x i) i) := by
  let z := scanned x i
  let p := env x
  let y := step p z i
  let j := pos p i
  let L := x.1.length
  have hj : j=L-(i+1) := by change x.1.length-1-i=x.1.length-(i+1); omega
  have hnext : j+1=L-i := by omega
  have hfit : j<L := by omega
  have hu : j<L-i := by omega
  have hshape := scanned_shape x i
  obtain ⟨b,hb,hr,hrBound,hrest,hwrite⟩ := digit_step x h hd z i hshape.1 hs.rem hs.remBound
  change y.2=z.2.set j b at hwrite
  change decode y.1+b*decode x.2=2*decode z.1+bit p i at hrest
  obtain ⟨q,hq,hval⟩ := hs.value
  refine ⟨hr,?_,?_,hrBound,2*q+b,?_,?_⟩
  · rw [hwrite]
    exact binary_set hs.quo j b hb
  · intro k hk
    have hne : j≠k := by omega
    change Coordinates.read y.2 k=0
    rw [hwrite,Coordinates.read,List.getElem?_set_ne hne]
    exact hs.unvisited k (by omega)
  · change decode y.2=2^(L-(i+1))*(2*q+b)
    rw [hwrite,decode_set_zero _ _ _ (by rw [hshape.2]; exact hfit) (hs.unvisited j hu)]
    change decode z.2+2^j*b=_
    rw [hq,← hnext,← hj,pow_succ]
    ring
  · have hread : bit p i=Coordinates.read x.1 j := by
      change min 1 (Coordinates.read x.1 j)=_
      apply min_eq_right
      rw [Coordinates.read,List.getElem?_eq_getElem hfit]
      exact h.2.1 _ (List.getElem_mem hfit)
    change decode (x.1.drop (L-(i+1)))=(2*q+b)*decode x.2+decode y.1
    rw [← hj,decode_drop_step _ _ hfit,← hread,hnext,hval]
    calc
      _ = (2*q)*decode x.2+(2*decode z.1+bit p i) := by ring
      _ = (2*q)*decode x.2+(decode y.1+b*decode x.2) := by rw [hrest]
      _ = _ := by ring

-- Sketch: A positive divisor preserves the invariant at every
-- actual controller visit until the entire dividend is scanned.
theorem scanned_inv (x : Pair) (h : PairOK x) (hd : 0<decode x.2) (i : Nat)
    (hi : i≤x.1.length) : Inv x i (scanned x i) := by
  induction i with
  | zero => exact initial x hd
  | succ i ih =>
    unfold scanned
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact advance x h hd i (by omega) (ih (by omega))

-- Sketch: A zero divisor makes every quotient decision reject,
-- hence each written cell remains equal to its initialized zero.
theorem zero_output (x : Pair) (h : PairOK x) (hd : decode x.2=0) :
    output x=List.replicate x.1.length 0 := by
  have hm : (env x).2.2=0 := by
    change mass (pad x.2)=0
    exact (mass_eq_zero _ (pad_binary h.2.2)).mpr (by rw [pad_decode,hd])
  have hn (i : Nat) : (scanned x i).2=List.replicate x.1.length 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      unfold scanned
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      change (step (env x) (scanned x i) i).2=_
      rw [step_eq]
      simp [hm,ih,List.set_replicate_self]
  exact hn _

-- Sketch: At full width the quotient is no longer shifted and
-- the scanned suffix is the entire dividend. A bounded nonnegative
-- remainder uniquely determines the natural quotient.
theorem exact_output (x : Pair) (h : PairOK x) :
    Binary (output x) ∧ (output x).length=x.1.length ∧
      decode (output x)=decode x.1/decode x.2 := by
  by_cases hd : decode x.2=0
  · rw [zero_output x h hd,hd]
    exact ⟨zeros_binary _,by simp,by simp⟩
  · have hpos : 0<decode x.2 := by omega
    have hs := scanned_inv x h hpos x.1.length le_rfl
    obtain ⟨q,hq,hval⟩ := hs.value
    change decode (output x)=2^(x.1.length-x.1.length)*q at hq
    simp only [Nat.sub_self,pow_zero,one_mul] at hq
    simp only [Nat.sub_self,List.drop_zero] at hval
    refine ⟨hs.quo,(scanned_shape x _).2,?_⟩
    rw [hq]
    symm
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul]
      simp only [one_mul]
      have hh := hs.remBound
      omega

end Engine.Wide.Bits.Div

namespace Engine.Wide.Bits
open Engine MachineKit.Control

def div := Div.output
noncomputable def divRegion : VerifiedRegion div := Div.region

theorem divCost (x : Pair) : divRegion.plan.cost x≤60*(x.1.length+x.2.length+1)^2 := le_rfl

-- Sketch: The padded remainder is private to division; only
-- the same-width canonical quotient is returned to the caller.
-- Natural division by zero uses the all-zero quotient.
theorem div_exact (L a b : Nat) (ha : a<2^L) (hb : b<2^L) :
    div (encode L a,encode L b)=encode L (a/b) := by
  obtain ⟨hd,hl,he⟩ := Div.exact_output _ (pair_encode L a b)
  simp only [length_encode] at hl
  rw [decode_encode ha,decode_encode hb] at he
  have hh := encode_decode hd
  rw [hl,he] at hh
  exact hh.symm

end Engine.Wide.Bits
