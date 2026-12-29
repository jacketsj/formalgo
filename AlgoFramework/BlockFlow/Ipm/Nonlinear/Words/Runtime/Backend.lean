import BlockFlow.Ipm.Nonlinear.Words.Runtime.Guarantee
import BlockFlow.Ipm.Nonlinear.Cap.Stored.OfCall

/-! # The nonlinear driver with retained integer trials

The solver interface receives an accepted iterate only after the
Boolean residual check succeeds. Its random law uses the actual
capped execution and a fresh reset image on every attempt. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cap.Stored

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    {c : Call d q overlap} {hk : BlockWidth I k}

structure Service (c : Call d q overlap) (hk : BlockWidth I k) where
  response : Response c.saddle
  approximate : CallApprox c k response
  program : Program
  installed : Installed (ofCall c k hk response approximate) program

namespace Service

variable (u : Service c hk)

abbrev Tapes (c : Call d q overlap) (k : ℕ) :=
  List (Refine.Trial (callPlan c k).D (callPlan c k).K)

noncomputable def decode (gs : Tapes c k) : Option c.Accepted :=
  match h : u.program.execute gs with
  | none => none
  | some y => some ⟨observe c.saddle u.program.grid y,u.installed.sound gs h⟩

theorem decode_none (gs : Tapes c k) :
    u.decode gs = none ↔ u.program.execute gs = none := by
  unfold decode
  split <;> simp_all

noncomputable def law (r : ℕ) : PMF (Option c.Accepted) :=
  (tape (callPlan c k).D (callPlan c k).K (2*r)).map u.decode

theorem law_almost (r : ℕ) :
    Almost (u.law r) (fun o => o ≠ none) (ENNReal.ofReal ((1/4 : ℝ)^r)) := by
  have hx := u.installed.almost r
  unfold law tape Almost
  unfold Almost at hx
  rw [PMF.toOuterMeasure_map_apply] at hx ⊢
  simpa only [Set.preimage_setOf_eq,ne_eq,decode_none] using hx

end Service

noncomputable def backend (r : ℕ) (services : ∀ c : Call d q overlap, Service c hk) :
    Solver d q overlap r where
  draw c := (services c).law r
  almost c := (services c).law_almost r

end BlockFlow.Ipm.Nonlinear.Words.Runtime
