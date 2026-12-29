import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.ScaledProgram

set_option linter.all false

/-! # Actual arithmetic for the acceptance test

The search evaluates the clipped cost on the returned interior flow,
using the same local callbacks as its solver. A failed trial returns
the interior start, so the base oracle's positive-domain guarantee
also applies to that fallback.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.PowerInput

open BlockFlow BlockFlow.Spec BlockFlow.Applications Scaling Scaling.Piecewise
open Engine Ipm.Nonlinear Ipm.Nonlinear.Execution Field CostTable

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
variable (x : PowerInput N F p L ε) (c : Services.BaseCosts F) {T : ℕ}
    (hc : ∀ u, c.Priced u T)

/-- The acceptance test uses a sparse load accumulation followed by
one full clipped value-gradient pass and a comparison. -/
def acceptM (r : ℝ) (f : Fin m → ℝ) : Method (OpRet ℝ) Bool := do
  let z ← Concrete.loadM P.group N.lower P.coeff f
  let val ← fullM c.layout (Piecewise.Arithmetic.clippedCalls c.layout p r c.calls) z
  let half ← Method.ask (R := OpRet ℝ) (.const (1/2))
  Method.ask (R := OpRet ℝ) (.le val.1 half)

def acceptFee (m J K p T : ℕ) : ℕ :=
  3 + 3*m + Piecewise.Arithmetic.clippedFullFee J K p (fun _ => T)

include hc in
theorem acceptM_within (u : ℕ) (r : ℝ) (f : Fin m → ℝ) :
    (acceptM (N := N) (p := p) c r f).Within (opFee u) (acceptFee m J K p T) := by
  unfold acceptM acceptFee
  refine ((Concrete.loadM_within P.group N.lower P.coeff f u).bind
    (m := Piecewise.Arithmetic.clippedFullFee J K p (fun _ => T) + (1+1)) ?_).mono ?_
  · intro z
    exact (Piecewise.Arithmetic.clippedFullM_within c.valid p r c.calls z u
      (fun _ => T) (hc u)).bind (m := 1+1) (fun val =>
        (Method.within_ask (R := OpRet ℝ) (.const (1/2)) (opFee u)).bind (m := 1) (fun half =>
          Method.within_ask (R := OpRet ℝ) (.le val.1 half) (opFee u)))
  · omega

-- Sketch: The full provider's value is the original clipped objective
-- at the positive load of the interior reply.
include x in
theorem acceptM_eval {r : ℝ} (hr : 0 < r) {f : Fin m → ℝ} (hf : N.Interior f) :
    evalExact (acceptM (N := N) (p := p) c r f) = decide (trial p r (F.loads N f) ≤ 1/2) := by
  let I := F.problem N p r hr
  have hf' : I.StrictlyFeasible f := hf
  unfold acceptM
  rw [evalExact_bind]
  have hl : evalExact (Concrete.loadM P.group N.lower P.coeff f) = I.load f :=
    Concrete.loadM_eval I f
  rw [hl,evalExact_bind,
    Piecewise.Arithmetic.clippedFullM_correct F c.valid c.ranks c.ranked N p hr
      x.exponent x.curvature x.powered c.correct (I.load f) hf'.positive]
  rw [evalExact_bind,evalExact_ask]
  change evalExact (Method.ask (R := OpRet ℝ) (.le (I.objective f) ((1/2 : ℚ) : ℝ))) = _
  rw [evalExact_ask]
  change decide (I.objective f ≤ ((1/2 : ℚ) : ℝ)) = _
  rw [F.objective N hr]
  norm_num

/-- The base uniform price excludes regularizer requests even in
this additional evaluation outside the IPM. -/
noncomputable def acceptProgram (r : ℝ) (f : Fin m → ℝ) : Basic Bool :=
  restrict ((acceptM (N := N) (p := p) c r f).link exact)
    (Safe.uniform (fun u => link_exact_within (acceptM_within (N := N) (p := p) c hc u r f)))

include x in
theorem acceptProgram_eval {r : ℝ} (hr : 0 < r) {f : Fin m → ℝ} (hf : N.Interior f) :
    run (acceptProgram (N := N) (p := p) c hc r f) = decide (trial p r (F.loads N f) ≤ 1/2) := by
  unfold acceptProgram run
  rw [restrict_link,observe_link,acceptM_eval x c hr hf]

theorem acceptProgram_within (r : ℝ) (f : Fin m → ℝ) :
    (acceptProgram (N := N) (p := p) c hc r f).Within (fun _ => 1) (acceptFee m J K p T) :=
  restrict_within _ (link_exact_within (acceptM_within (N := N) (p := p) c hc 1 r f))

end Formalgo.Algorithms.BlockConvexFlow.PowerInput
