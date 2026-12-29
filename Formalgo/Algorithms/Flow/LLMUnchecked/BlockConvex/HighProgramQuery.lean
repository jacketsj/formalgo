import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighProgramTape
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.ScaledProgramEnvelope

set_option linter.all false

/-! # A fresh trial in the mixed field-and-tape method

The exact reply certificate ensures that every candidate, including
an initial-flow fallback, lies in the interior. A malformed supplied
tape is rejected immediately. Under the fair-tape interpreter this
extra length guard never rejects a draw.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.PowerInput

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise
open Engine Ipm.Nonlinear.Execution.Field HighProgram

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
variable (x : PowerInput N F p L ε) (c : Services.BaseCosts F) {T : ℕ}
    (hc : ∀ u, c.Priced u T)

private def candidate (z : Option (Ipm.Driver.ExitResult (F.problem N p r hr)) × ℕ)
    (start : Fin m → ℝ) : Fin m → ℝ :=
  (z.1.map Ipm.Driver.ExitResult.flow).getD start

private theorem trial_interior (a : ℕ) {r : ℝ} (hr : 0 < r) (bits : List Bool)
    (hb : bits.length = bitBudget (x.valid hr) a) :
    N.Interior (candidate (run (x.trialProgram c hc a hr bits)) x.start) := by
  unfold candidate
  generalize he : (run (x.trialProgram c hc a hr bits)).1 = out
  cases out with
  | none => exact x.interior
  | some o =>
    have hz := runWithBits_certified (x.valid hr) a bits (o := o) (by
      rw [← program_eq (x.valid hr) a (Services.costs c N p hr) bits hb,
        ← fieldProgram_eq (x.valid hr) a (Services.costs c N p hr)
          (fun u => Services.costs_priced c N p hr u T (hc u))]
      exact he)
    exact hz.1

/-- Request a new independent fair tape and perform an actual clipped
field solve. The proof carried by a reply only certifies interiority. -/
noncomputable def trialM (a : ℕ) {r : ℝ} (hr : 0 < r) : HighProgram.Code {f : Fin m → ℝ // N.Interior f} := do
  let b := bitBudget (x.valid hr) a
  let bits ← Method.ask (R := HighProgram.Reply) (.inr b)
  if hb : bits.length = b then
    let z ← lift (checked (x.trialProgram c hc a hr bits)
      (fun z => N.Interior (candidate z x.start)) (x.trial_interior c hc a hr bits hb))
    pure ⟨candidate z.val x.start,z.property⟩
  else pure ⟨x.start,x.interior⟩

-- Sketch: The fresh fair draw has the requested length. The checked
-- deterministic computation has the identical candidate as the
-- pushforward of the field solver law.
theorem trialM_law (a : ℕ) {r : ℝ} (hr : 0 < r) :
    ((x.trialM c hc a hr).interpret provide).map Subtype.val = x.query a r := by
  rw [← x.fieldQuery_law c hc a r,fieldQuery,dif_pos hr]
  unfold trialM
  rw [Method.interpret_bind, Method.interpret_ask]
  change ((fairBits (bitBudget (x.valid hr) a)).bind _).map Subtype.val = _
  rw [PMF.map_bind,PMF.map]
  ext y
  rw [PMF.bind_apply,PMF.bind_apply]
  refine tsum_congr fun bits => ?_
  by_cases hb : bits ∈ (fairBits (bitBudget (x.valid hr) a)).support
  · rw [dif_pos (fairBits_length hb),Method.interpret_bind,lift_law,checked_run]
    congr 1
    let z : {z : Option (Ipm.Driver.ExitResult (F.problem N p r hr)) × ℕ //
        N.Interior (candidate z x.start)} := ⟨run (x.trialProgram c hc a hr bits),
          x.trial_interior c hc a hr bits (fairBits_length hb)⟩
    change (((PMF.pure z).bind _).map Subtype.val) y = _
    rw [PMF.pure_bind]
    change ((PMF.pure _).map Subtype.val) y = _
    rw [PMF.pure_map]
    rfl
  · have hz : fairBits (bitBudget (x.valid hr) a) bits = 0 := not_ne_iff.mp hb
    simp [hz]

/-- A pointwise trial allowance covers all replies to the tape query. -/
theorem trialM_within (a : ℕ) {r : ℝ} (hr : 0 < r) (A : ℕ)
    (h : ∀ bits, bits.length = bitBudget (x.valid hr) a →
      (x.trialProgram c hc a hr bits).Within (fun _ => 1) A) :
    (x.trialM c hc a hr).Within scalarFee A := by
  unfold trialM
  unfold Method.Within
  rw [Method.accounts_bind]
  intro bits
  change Method.Accounts (R := HighProgram.Reply) (A := {f : Fin m → ℝ // N.Interior f})
    (if hb : bits.length = bitBudget (x.valid hr) a then _ else _) scalarFee (fun _ v => 0+v ≤ A)
  simp only [Nat.zero_add]
  split
  next hb =>
    exact (lift_within (checked_within (h bits hb) _ _)).bind (m := 0)
      (fun _ => Method.within_pure _ _)
  next => exact Method.within_pure _ _

theorem trialM_draw (a : ℕ) {r : ℝ} (hr : 0 < r) :
    (x.trialM c hc a hr).Within drawFee 1 := by
  unfold trialM
  refine (Method.within_ask (R := HighProgram.Reply) (.inr (bitBudget (x.valid hr) a)) drawFee).bind (m := 0) ?_
  intro bits
  split
  · exact (lift_draw _).bind (m := 0) (fun _ => Method.within_pure _ _)
  · exact Method.within_pure _ _

end Formalgo.Algorithms.BlockConvexFlow.PowerInput
