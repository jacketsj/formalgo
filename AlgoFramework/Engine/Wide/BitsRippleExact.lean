import Engine.Wide.BitsRipple

/-! Exact arithmetic conservation for the executed ripple loop.
The mathematical invariant is on the occupied low prefix and
the single carry bit, with all higher output cells still zero. -/
namespace Engine.Wide.Bits.Ripple
open Engine

def rhs (x : Input) := x.2.2.map (rhsBit x.1)

def Valid (x : Input) : Prop :=
  x.2.2.length=width x ∧ (∀ b∈x.2.1,b≤1) ∧ (∀ b∈x.2.2,b≤1)

private theorem rhs_le (mode b : Nat) : rhsBit mode b≤1 := by
  unfold rhsBit
  split <;> omega

-- Sketch: The mode-specific second operand uses a pointwise bit
-- complement. Each indexed row uses the same value.
private theorem read_rhs (x : Input) {i : Nat} (hi : i<x.2.2.length) :
    Coordinates.read (rhs x) i=rhsBit x.1 (Coordinates.read x.2.2 i) := by
  have hj : i<(rhs x).length := by simpa [rhs] using hi
  simp [rhs,Coordinates.read,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]

structure Invariant (x : Input) (i : Nat) (z : State) : Prop where
  carry : z.2≤1
  done : ∃ ys : List Nat,
    ys.length=i ∧ z.1=ys++List.replicate (width x-i) 0 ∧ (∀ b∈ys,b≤1) ∧
    decode ys+2^i*z.2 =
      decode (x.2.1.take i)+decode ((rhs x).take i)+initial x

private theorem start_inv (x : Input) : Invariant x 0 (start x) := by
  refine ⟨?_,[],rfl,rfl,by simp,?_⟩
  · unfold start initial
    split <;> simp
  · simp [start,decode]

-- Sketch: The next occupied place splits the sum of the two input
-- digits and old carry into its residue and quotient modulo two.
private theorem step_inv {x : Input} (h : Valid x) {i : Nat} {z : State}
    (hz : Invariant x i z) (hi : i<width x) : Invariant x (i+1) (step x z i) := by
  obtain ⟨hc,ys,hl,ho,hbits,hval⟩ := hz
  let s := cellSum x z i
  have hi' : i<x.2.1.length := hi
  have hj : i<x.2.2.length := by rw [h.1]; exact hi
  have hk : i<(rhs x).length := by simpa [rhs] using hj
  have ha : Coordinates.read x.2.1 i≤1 := by
    rw [Coordinates.read,List.getElem?_eq_getElem hi']
    exact h.2.1 _ (List.getElem_mem hi')
  have he : s=Coordinates.read x.2.1 i+Coordinates.read (rhs x) i+z.2 := by
    unfold s cellSum
    rw [min_eq_right ha,read_rhs x hj]
  have hs : s≤3 := by
    unfold s cellSum
    have hb := rhs_le x.1 (Coordinates.read x.2.2 i)
    omega
  have hdiv : s/2≤1 := by omega
  have hmod : s%2≤1 := by omega
  refine ⟨hdiv,ys++[s%2],by simp [hl],?_,?_,?_⟩
  · change z.1.set i (s%2)=_
    rw [ho,List.set_append_right _ _ (by omega),hl,Nat.sub_self]
    rw [show width x-i=width x-(i+1)+1 by omega,List.replicate_succ]
    simp [List.append_assoc]
  · intro b hb
    rw [List.mem_append,List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hbits _ hb
    · exact hmod
  · change decode (ys++[s%2])+2^(i+1)*(s/2)=_
    rw [decode_append,hl,pow_succ,decode_take_succ _ _ hi',decode_take_succ _ _ hk]
    simp only [decode,mul_zero,add_zero]
    calc
      decode ys+2^i*(s%2)+2^i*2*(s/2) =
          decode ys+2^i*(s%2+2*(s/2)) := by ring
      _ = decode ys+2^i*s := by rw [Nat.mod_add_div]
      _ = decode ys+2^i*z.2+2^i*Coordinates.read x.2.1 i+2^i*Coordinates.read (rhs x) i := by rw [he]; ring
      _ = _ := by rw [hval]; ring

-- Sketch: Each scanned prefix obeys the single carry invariant.
theorem scanned_inv (x : Input) (h : Valid x) (i : Nat) (hi : i≤width x) :
    Invariant x i (scanned x i) := by
  induction i with
  | zero => exact start_inv x
  | succ i ih =>
    unfold scanned
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact step_inv h (ih (by omega)) (by omega)

-- Sketch: All positions are occupied at the end of the traversal,
-- so the carry equation is conservation for the complete operands.
theorem exact_output (x : Input) (h : Valid x) :
    (output x).1.length=width x ∧ (∀ b∈(output x).1,b≤1) ∧ (output x).2≤1 ∧
    decode (output x).1+2^(width x)*(output x).2=decode x.2.1+decode (rhs x)+initial x := by
  obtain ⟨hc,ys,hl,ho,hbits,hval⟩ := scanned_inv x h (width x) le_rfl
  change (output x).1=ys++List.replicate (width x-width x) 0 at ho
  simp only [Nat.sub_self,List.replicate_zero,List.append_nil] at ho
  have hr : (rhs x).length=width x := by simpa [rhs] using h.1
  rw [← hr,List.take_length,hr,show x.2.1.take (width x)=x.2.1 from List.take_length] at hval
  exact ⟨ho.symm ▸ hl,ho.symm ▸ hbits,hc,by rw [ho]; exact hval⟩

end Engine.Wide.Bits.Ripple
