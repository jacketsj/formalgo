import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighProgramArithmetic
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighProgramQuery

set_option linter.all false

/-! # One actual search step

The new scale is formed arithmetically, a fresh clipped trial is
performed, and its clipped cost determines the next cached endpoint.
The interval proof holds even on exceptional solver tapes.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.PowerInput

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise Engine
open HighProgram Ipm.Nonlinear.Execution.Field

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
variable (x : PowerInput N F p L ε) (c : Services.BaseCosts F) {T : ℕ}
    (hc : ∀ u, c.Priced u T)

abbrev SearchState (lower upper : ℝ) :=
  {s : Search.Bracket (Fin m → ℝ) // InRange lower upper s}

/-- The actual midpoint test produces exactly the mathematical update. -/
noncomputable def recordM (s : Search.Bracket (Fin m → ℝ))
    (r : {r : ℝ // r = s.mid}) (hr : 0 < r.val)
    (f : {f : Fin m → ℝ // N.Interior f}) :
    Basic {t // t = s.record (F.loads N) p f.val} := do
  let b ← checked (acceptProgram (N := N) (p := p) c hc r.val f.val)
    (fun b => b = decide (trial p r.val (F.loads N f.val) ≤ 1/2))
    (acceptProgram_eval x c hc hr f.property)
  let t := if b.val then (⟨s.a,s.rejected,r.val,f.val⟩ : Search.Bracket _)
    else ⟨r.val,f.val,s.b,s.accepted⟩
  pure ⟨t,by
    by_cases he : trial p s.mid (F.loads N f.val) ≤ 1/2 <;>
      simp [t,b.property,r.property,Search.Bracket.record,he]⟩

theorem recordM_within (s : Search.Bracket (Fin m → ℝ))
    (r : {r : ℝ // r = s.mid}) (hr : 0 < r.val)
    (f : {f : Fin m → ℝ // N.Interior f}) :
    (x.recordM c hc s r hr f).Within (fun _ => 1) (acceptFee m J K p T) :=
  (checked_within (acceptProgram_within (N := N) (p := p) c hc r.val f.val) _ _).bind
    (m := 0) (fun _ => Method.within_pure _ _)

private theorem mid_pos {lower upper : ℝ} (hl : 0 < lower)
    (s : SearchState (m := m) lower upper) (r : {r : ℝ // r = s.val.mid}) : 0 < r.val :=
  by rw [r.property]; exact lt_of_lt_of_le (by linarith : 0 < lower/2) (mid_range s.property).1

noncomputable def stepM (a : ℕ) {lower upper : ℝ} (hl : 0 < lower)
    (s : SearchState (m := m) lower upper) : HighProgram.Code (SearchState (m := m) lower upper) := do
  let r ← lift (midM s.val)
  let f ← x.trialM c hc a (mid_pos hl s r)
  let t ← lift (x.recordM c hc s.val r (mid_pos hl s r) f)
  pure ⟨t.val,t.property.symm ▸ record_range (F.loads N) p s.property f.val⟩

-- Sketch: The exact midpoint and acceptance operations are
-- deterministic, and the trial law supplies the fresh random reply.
theorem stepM_law (a : ℕ) {lower upper : ℝ} (hl : 0 < lower)
    (s : SearchState (m := m) lower upper) :
    ((x.stepM c hc a hl s).interpret provide).map Subtype.val =
      (x.query a s.val.mid).map (s.val.record (F.loads N) p) := by
  unfold stepM
  simp only [Method.interpret_bind,lift_law]
  change ((PMF.pure (run (midM s.val))).bind _).map Subtype.val = _
  rw [PMF.pure_bind]
  have hr : run (midM s.val) = ⟨s.val.mid,rfl⟩ := Subtype.ext (run (midM s.val)).property
  rw [hr]
  change (( (x.trialM c hc a (mid_pos hl s ⟨s.val.mid,rfl⟩)).interpret provide).bind _).map Subtype.val = _
  rw [PMF.map_bind,← x.trialM_law c hc a (mid_pos hl s ⟨s.val.mid,rfl⟩),PMF.map_comp,PMF.map]
  congr 1
  funext f
  change ((PMF.pure (run (x.recordM c hc s.val ⟨s.val.mid,rfl⟩ _ f))).bind _).map Subtype.val = _
  rw [PMF.pure_bind]
  change (PMF.pure _).map Subtype.val = _
  rw [PMF.pure_map]
  exact congrArg PMF.pure (run (x.recordM c hc s.val ⟨s.val.mid,rfl⟩ _ f)).property

-- Sketch: Every actual midpoint is above the positive initial lower
-- scale, so one uniform trial allowance suffices on every tape path.
theorem stepM_within (a : ℕ) {lower upper : ℝ} (hl : 0 < lower)
    (s : SearchState (m := m) lower upper) (A : ℕ)
    (h : ∀ r (hr : 0 < r), lower/2 ≤ r → ∀ bits,
      bits.length = bitBudget (x.valid hr) a →
      (x.trialProgram c hc a hr bits).Within (fun _ => 1) A) :
    (x.stepM c hc a hl s).Within scalarFee (3 + A + acceptFee m J K p T) := by
  unfold stepM
  refine ((lift_within (midM_within s.val)).bind (m := A+acceptFee m J K p T) ?_).mono (by omega)
  intro r
  refine (x.trialM_within c hc a (mid_pos hl s r) A (h r.val _ ?_)).bind ?_
  · rw [r.property]; exact (mid_range s.property).1
  · intro f
    exact (lift_within (x.recordM_within c hc s.val r (mid_pos hl s r) f)).bind (m := 0)
      (fun _ => Method.within_pure _ _)

theorem stepM_draw (a : ℕ) {lower upper : ℝ} (hl : 0 < lower)
    (s : SearchState (m := m) lower upper) :
    (x.stepM c hc a hl s).Within drawFee 1 := by
  unfold stepM
  refine (lift_draw _).bind (m := 1) ?_
  intro r
  exact (x.trialM_draw c hc a (mid_pos hl s r)).bind (m := 0) (fun _ =>
    (lift_draw _).bind (m := 0) (fun _ => Method.within_pure _ _))

end Formalgo.Algorithms.BlockConvexFlow.PowerInput
