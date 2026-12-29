import BlockFlow.Impl.CMGSelector.PrefixWords

/-! Exact scalar meaning of the physical selector prefix.
The cap assumptions apply to the actual row circuit operands
and ordered prefix sums. They are supplied by the existing
common-denominator width estimates for the selector scans. -/

namespace BlockFlow.Impl.CMGSelector.PrefixWords

open Engine Engine.RationalWords

variable {n : Nat}

def mass (d : Fin n → ℚ) (active : List (Fin n)) : ℚ := (active.map d).sum
def moment (d p : Fin n → ℚ) (active : List (Fin n)) : ℚ := (active.map (fun v => d v*p v)).sum
def center (d p : Fin n → ℚ) (active : List (Fin n)) : ℚ := moment d p active / mass d active
def energySum (d p : Fin n → ℚ) (μ : ℚ) (active : List (Fin n)) : ℚ :=
  (active.map (fun v => d v*(p v-μ)^2)).sum
def negativeSum (d p : Fin n → ℚ) (μ : ℚ) (active : List (Fin n)) : ℚ :=
  (active.map (fun v => if p v-μ < 0 then d v*(p v-μ)^2 else 0)).sum

structure Fits (C : Nat) (d p : Fin n → ℚ) (active : List (Fin n)) : Prop where
  weight : ∀ v ∈ active, Guard.within C (encode (d v))
  projection : ∀ v ∈ active, Guard.within C (encode (p v))
  product : ∀ v ∈ active, Guard.within C (encode (d v*p v))
  momentPrefix : ∀ i ≤ active.length, Guard.within C (encode (mass d (active.take i))) ∧
    Guard.within C (encode (moment d p (active.take i)))
  mean : Guard.within C (encode (center d p active))
  centered : ∀ v ∈ active, Guard.within C (encode (p v-center d p active))
  square : ∀ v ∈ active, Guard.within C (encode ((p v-center d p active)^2))
  weighted : ∀ v ∈ active, Guard.within C (encode (d v*(p v-center d p active)^2))
  energyPrefix : ∀ i ≤ active.length,
    Guard.within C (encode (energySum d p (center d p active) (active.take i))) ∧
    Guard.within C (encode (negativeSum d p (center d p active) (active.take i)))

-- Sketch: Apply the exact first-moment sums, then the
-- checked scalar division at their encoded values. The
-- centered mean supplies the exact inputs of the energy
-- circuit and its two ordered reductions.
theorem output_exact (C : Nat) (d p : Fin n → ℚ) (active : List (Fin n)) (h : Fits C d p active) :
    output (MomentWords.source C d p active) =
      (MomentWords.source C d p active,1,encode (mass d active),encode (center d p active),
        encode (energySum d p (center d p active) active),encode (negativeSum d p (center d p active) active)) := by
  let x := MomentWords.source C d p active
  have hm := MomentWords.sums_exact C d p active h.weight h.projection h.product h.momentPrefix
  have hmass : Guard.within C (encode (mass d active)) := by simpa using (h.momentPrefix active.length le_rfl).1
  have hmom : Guard.within C (encode (moment d p active)) := by simpa using (h.momentPrefix active.length le_rfl).2
  have hm' : MomentWords.sums x = (x,1,encode (mass d active),encode (moment d p active)) := Prod.ext rfl hm
  have hreply : Service.reply (4,encode (moment d p active),encode (mass d active)) =
      Service.scalar (encode (center d p active)) := by
    change Service.scalar (div (encode (moment d p active),encode (mass d active))) = _
    rw [div_encode]
    rfl
  have hguard := Guard.run_exact (x := (C,4,encode (moment d p active),encode (mass d active))) hmom hmass
    (by rw [hreply]; exact h.mean)
  have hmean : mean (MomentWords.sums x) = (x,1,encode (mass d active),encode (center d p active)) := by
    rw [hm']
    unfold mean meanPrepare meanFinish
    change (x,min (Guard.run (C,4,encode (moment d p active),encode (mass d active))).1 1,
      encode (mass d active),(Guard.run (C,4,encode (moment d p active),encode (mass d active))).2.1) = _
    rw [hguard,hreply]
    rfl
  let μ := center d p active
  have he := EnergyWords.sums_exact C d p μ active h.weight h.projection h.mean h.centered h.square h.weighted h.energyPrefix
  have he' : EnergyWords.sums (EnergyWords.source C d p μ active) =
      (EnergyWords.source C d p μ active,1,encode (energySum d p μ active),encode (negativeSum d p μ active)) :=
    Prod.ext rfl he
  change energy (mean (MomentWords.sums x)) = _
  rw [hmean]
  unfold energy energyPrepare
  change energyFinish (EnergyWords.sums (EnergyWords.source C d p μ active),1,encode (mass d active)) = _
  rw [he']
  rfl

end BlockFlow.Impl.CMGSelector.PrefixWords
