import BlockFlow.Impl.Sampling.Fees

/-!
# Structural charge of paired-draw tape generation

Each bit appends one binary place. Pair-table construction performs
one indexed append per pair, and repeated trials write one list cell
per table. The final ticket includes the common dyadic alphabet.
The bit guard alone would leave uncharged pair writes if the alphabet
had one element, and uncharged empty trial headers when it has zero
iterations. The retained charge explicitly pays all these visits.
-/

namespace BlockFlow.Impl.Sampling

open Engine BlockFlow.Gen

variable {V : Type} {v : ℕ}

/-- Structural allowance for the generated table records, digit
operations, trial list cells, fixed guard and alphabet construction. -/
def drawStructuralBill (bits it trials : ℕ) : ℕ :=
  16 * trials * it * (bits + 1) + 8 * trials + 8 * (bits + 1) + 32

-- Sketch: The recursive repeatDraw adds exactly one list cell per
-- completed draw, even when the draw has no requests.
theorem repeatDraw_length {Q A : Type} {R : Q → Type} (p : Method R A) (t : ℕ) :
    (repeatDraw p t).Ensures (fun xs => xs.length = t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [repeatDraw, Method.ensures_bind]
    apply Method.any_reply
    intro x
    rw [Method.ensures_bind]
    exact ih.weaken fun xs h => (Method.ensures_pure _ _).mpr (by simp [h])

/-- Execute the actual ticket generator, retaining its structural
allowance including zero-iteration trial tables. -/
def generateMeasured (limit t : ℕ) (f : Family v) (d : Settings V) :
    Method (Answer V) (Option (BlockFlow.Impl.Runtime.Ticket V) × ℕ) := do
  if d.cost t ≤ limit then
    let bit : Method (Answer V) (Fin 2) := Method.ask (R := Answer V) .bit
    let gs ← repeatDraw (Coin.pairs bit d.bits d.it) t
    pure (some (assemble f d gs), drawStructuralBill d.bits d.it gs.length)
  else pure (none, 8)

-- Sketch: Both methods use the same bit guard and actual
-- paired-draw table. Erasing the meter keeps the ticket intact.
theorem generateMeasured_value (limit t : ℕ) (f : Family v) (d : Settings V) :
    Prod.fst <$> generateMeasured limit t f d = generate limit t f d := by
  unfold generateMeasured generate
  by_cases h : d.cost t ≤ limit
  · simp only [h, if_true, ← bind_pure_comp, bind_assoc, pure_bind]
  · simp only [h, if_false]
    rfl

-- Sketch: One or more bits per word ensure that each marked pair and
-- all its digit appends fit the bit allowance. Empty trial headers
-- and alphabet construction have independent linear charges.
theorem drawStructuralBill_le (bits it t limit : ℕ) (hb : 0 < bits)
    (hcap : t * (it * (bits + bits)) ≤ limit) :
    drawStructuralBill bits it t ≤ 16 * limit + 8 * t + 8 * (bits + 1) + 32 := by
  unfold drawStructuralBill
  have hs : bits + 1 ≤ bits + bits := by omega
  have h : 16 * t * it * (bits + 1) ≤ 16 * limit := calc
    _ ≤ 16 * t * it * (bits + bits) := Nat.mul_le_mul_left _ hs
    _ = 16 * (t * (it * (bits + bits))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcap
  omega

-- Sketch: On acceptance the generated trial list has precisely t
-- entries, and the prepaid bit guard pays the table records. A
-- rejection incurs only the small guard charge.
theorem generateMeasured_work (limit t : ℕ) (f : Family v) (d : Settings V)
    (hb : 0 < d.bits) :
    (generateMeasured limit t f d).Ensures (fun out =>
      out.2 ≤ 16 * limit + 8 * t + 8 * (d.bits + 1) + 32) := by
  unfold generateMeasured
  split
  · rename_i h
    rw [Method.ensures_bind]
    refine (repeatDraw_length (Coin.pairs (Method.ask (R := Answer V) .bit) d.bits d.it)
      t).weaken ?_
    intro gs hgs
    apply (Method.ensures_pure _ _).mpr
    change drawStructuralBill d.bits d.it gs.length ≤ _
    rw [hgs]
    exact drawStructuralBill_le d.bits d.it t limit hb h
  · exact (Method.ensures_pure _ _).mpr (by omega)

end BlockFlow.Impl.Sampling
