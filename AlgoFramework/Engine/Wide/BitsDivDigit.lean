import Engine.Wide.BitsDiv

/-! One restoring-division visit for a positive divisor. The
extra remainder cell makes the doubled value fit, while the
subtraction's carry identifies the exact quotient digit. -/
namespace Engine.Wide.Bits.Div
open Engine Engine.Wide.Bits

-- Sketch: The old remainder is below the divisor, so doubling
-- and adjoining the next bit yields a value below twice the
-- divisor. The complemented subtraction either removes exactly
-- one divisor or leaves it unchanged.
theorem digit_step (x : Pair) (h : PairOK x) (hd : 0<decode x.2)
    (s : State) (i : Nat) (hlen : s.1.length=x.1.length+1)
    (hbin : Binary s.1) (hr : decode s.1<decode x.2) :
    let y := step (env x) s i
    ∃ b : Nat, b≤1 ∧ Binary y.1 ∧ decode y.1<decode x.2 ∧
      decode y.1+b*decode x.2=2*decode s.1+bit (env x) i ∧
      y.2=s.2.set (pos (env x) i) b := by
  let p := env x
  let t := bit p i
  let r := shift (t,s.1)
  let z := subCarry (r,p.2.1)
  have ht : t≤1 := min_le_left ..
  have hdlt := decode_lt h.2.2
  rw [h.1] at hdlt
  have hbound : 2*decode s.1+t<2^s.1.length := by rw [hlen,pow_succ]; omega
  have hr' : decode r=2*decode s.1+t := by
    unfold r
    rw [shift_exact _ hbin]
    change (2*decode s.1+min 1 t)%2^s.1.length=_
    rw [min_eq_right ht,Nat.mod_eq_of_lt hbound]
  have hp : PairOK (r,p.2.1) := by
    refine ⟨?_,shift_binary _ hbin,?_⟩
    · change (pad x.2).length=(shift (t,s.1)).length
      rw [pad_length,shift_length,hlen,h.1]
    · exact pad_binary h.2.2
  have hpv : decode p.2.1=decode x.2 := pad_decode x.2
  have hmass : 0<p.2.2 := by
    change 0<mass (pad x.2)
    by_contra! hn
    have hh := (mass_eq_zero _ (pad_binary h.2.2)).mp (by omega : mass (pad x.2)=0)
    rw [pad_decode] at hh
    omega
  have hc := (sub_carry_exact _ hp).2.1
  change z.2≤1 at hc
  have hb := sub_carry_zero _ hp
  change z.2=0 ↔ decode r<decode p.2.1 at hb
  rw [hpv] at hb
  change ∃ b, b≤1 ∧ Binary (step p s i).1 ∧ decode (step p s i).1<decode x.2 ∧
    decode (step p s i).1+b*decode x.2=2*decode s.1+t ∧
    (step p s i).2=s.2.set (pos p i) b
  rw [step_eq]
  change ∃ b, b≤1 ∧ Binary (if 0<p.2.2 ∧ z.2=1 then z.1 else r) ∧
    decode (if 0<p.2.2 ∧ z.2=1 then z.1 else r)<decode x.2 ∧
    decode (if 0<p.2.2 ∧ z.2=1 then z.1 else r)+b*decode x.2=2*decode s.1+t ∧
    s.2.set (pos p i) (if 0<p.2.2 ∧ z.2=1 then 1 else 0)=s.2.set (pos p i) b
  by_cases hh : decode r<decode x.2
  · have hz : z.2=0 := hb.mpr hh
    have hn : ¬(0<p.2.2 ∧ z.2=1) := by simp [hz]
    simp only [if_neg hn]
    exact ⟨0,by decide,shift_binary _ hbin,hh,by rw [zero_mul,add_zero,hr'],rfl⟩
  · have hn : z.2≠0 := fun hz=>hh (hb.mp hz)
    have hz : z.2=1 := by omega
    simp only [if_pos (And.intro hmass hz)]
    have hle : decode p.2.1≤decode r := by rw [hpv]; omega
    obtain ⟨hbinary,hsub⟩ := sub_exact _ hp hle
    change Binary z.1 at hbinary
    change decode z.1=decode r-decode p.2.1 at hsub
    rw [hpv] at hsub
    refine ⟨1,by decide,hbinary,?_,?_,rfl⟩
    · omega
    · omega

end Engine.Wide.Bits.Div
