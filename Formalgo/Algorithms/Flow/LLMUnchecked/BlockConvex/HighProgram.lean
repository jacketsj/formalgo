import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighProgramStart
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighProgramLaw

set_option linter.all false

/-! # Adaptive high-power field program

The deterministic controller retains its cached bracket. Each of its
fresh tape requests runs the actual tangent-clipped field program.
The public schedules `Search.steps` and `bitBudget` prescribe the
number of iterations and requested tape lengths, respectively.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.PowerInput

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise Engine
open HighProgram Ipm.Nonlinear.Execution.Field

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
variable (x : PowerInput N F p L ε) (c : Services.BaseCosts F) {T : ℕ}
    (hc : ∀ u, c.Priced u T)

noncomputable def loopM (a : ℕ) {lower upper : ℝ} (hl : 0 < lower) :
    ℕ → SearchState (m := m) lower upper → HighProgram.Code (SearchState (m := m) lower upper)
  | 0,s => pure s
  | k+1,s => do
    let t ← x.stepM c hc a hl s
    loopM a hl k t

-- Sketch: Project the proof of bracket geometry away after each
-- actual midpoint step, and apply the induction hypothesis to its
-- continuation at the resulting bracket.
theorem loopM_law (a : ℕ) {lower upper : ℝ} (hl : 0 < lower) (k : ℕ)
    (s : SearchState (m := m) lower upper) :
    ((x.loopM c hc a hl k s).interpret provide).map Subtype.val =
      Search.loop (F.loads N) p (x.query a) k s.val := by
  induction k generalizing s with
  | zero => exact PMF.pure_map _ _
  | succ k ih =>
    rw [loopM,Method.interpret_bind]
    change (((x.stepM c hc a hl s).interpret provide).bind _).map Subtype.val = _
    rw [PMF.map_bind]
    simp only [ih, Search.loop]
    calc
      _ = (((x.stepM c hc a hl s).interpret provide).map Subtype.val).bind
          (Search.loop (F.loads N) p (x.query a) k) := (PMF.bind_map _ _ _).symm
      _ = _ := by rw [x.stepM_law c hc a hl s,PMF.bind_map]; rfl


noncomputable def fixedProgram {lower upper : ℝ} (risk : ℕ) (hl : 0 < lower) (hu : lower ≤ upper) :
    HighProgram.Code (Fin m → ℝ) := do
  let s ← x.startM c hc risk hl hu
  let t ← x.loopM c hc risk hl (Search.steps p lower upper) s
  pure t.val.accepted

/-- Exact distributional agreement with the verified probabilistic
search, including when individual trials reject their tapes. -/
theorem fixedProgram_law {lower upper : ℝ} (risk : ℕ) (hl : 0 < lower) (hu : lower ≤ upper) :
    (x.fixedProgram c hc risk hl hu).interpret provide =
      Search.search (F.loads N) p (x.query risk) lower upper := by
  unfold fixedProgram
  rw [Method.interpret_bind]
  change ((x.startM c hc risk hl hu).interpret provide).bind _ = _
  simp only [Method.interpret_bind]
  have hlaw (s : SearchState (m := m) lower upper) :
      ((x.loopM c hc risk hl (Search.steps p lower upper) s).interpret provide).bind
        (fun t => PMF.pure t.val.accepted) =
        (Search.loop (F.loads N) p (x.query risk) (Search.steps p lower upper) s.val).map
          Search.Bracket.accepted := by
    rw [← x.loopM_law c hc risk hl,PMF.map_comp]
    rfl
  change ((x.startM c hc risk hl hu).interpret provide).bind
    (fun s => ((x.loopM c hc risk hl (Search.steps p lower upper) s).interpret provide).bind
      (fun t => PMF.pure t.val.accepted)) = _
  simp only [hlaw]
  calc
    _ = (((x.startM c hc risk hl hu).interpret provide).map Subtype.val).bind
        (fun s => (Search.loop (F.loads N) p (x.query risk) (Search.steps p lower upper) s).map
          Search.Bracket.accepted) := (PMF.bind_map _ _ _).symm
    _ = _ := by rw [x.startM_law c hc risk hl hu]; rfl


noncomputable def highProgram {lower upper : ℝ} (a : ℕ) (hl : 0 < lower) (hu : lower ≤ upper) :
    HighProgram.Code (Fin m → ℝ) :=
  x.fixedProgram c hc (searchRisk p lower upper a) hl hu

theorem highProgram_law {lower upper : ℝ} (a : ℕ) (hl : 0 < lower) (hu : lower ≤ upper) :
    (x.highProgram c hc a hl hu).interpret provide = scaledFlow x lower upper a :=
  x.fixedProgram_law c hc (searchRisk p lower upper a) hl hu

theorem highProgram_almost {lower upper : ℝ} (a : ℕ) (hl : 0 < lower)
    (hb : (sInf (Search.costSet N.Feasible (F.loads N) p)) ^ (1 / (p : ℝ)) ∈
      Set.Icc lower upper) :
    Almost ((x.highProgram c hc a hl (hb.1.trans hb.2)).interpret provide)
      (fun f => N.Feasible f ∧ ∀ g, N.Feasible g →
        ∑ B, (F.loads N f B) ^ p ≤ (1 + ε) * ∑ B, (F.loads N g B) ^ p)
      (ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a)) := by
  rw [x.highProgram_law c hc]
  exact highPowers x lower upper a hl hb

end Formalgo.Algorithms.BlockConvexFlow.PowerInput
