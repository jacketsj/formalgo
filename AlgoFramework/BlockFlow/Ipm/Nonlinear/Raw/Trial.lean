import BlockFlow.Ipm.Nonlinear.Raw.Input
import BlockFlow.Ipm.Nonlinear.Cap.Backend
import BlockFlow.Ipm.Transport

/-! # Capped trials on arbitrary hierarchy replies -/
namespace BlockFlow.Ipm.Nonlinear.Raw

open Driver Loop Saddle Gen.Curvature Rbcd Rbcd.Budget Rbcd.BlockSolver Refine Spec

variable {I : BlockInstance} (d : Problem I) {s : IpmState I} {q : ℝ}

noncomputable abbrev systemOf (h : Ready d s) (hq : 0 ≤ q) (cs : Cuts I) :=
  systemWith (point d s).X s.y s.st (costGrad I.totalCost) cs (coordNum I) (cutNum I cs.length)
    (blockNum I) (safe d h hq cs) h.scale

/-- Everything needed by a rounded response and the coordinate sampler. -/
structure Settings where
  initial : ℝ
  b : Plan
  radius : ℝ
  lip : ℝ

noncomputable def settings (h : Ready d s) (hq : 0 ≤ q) (cs : Cuts I) (overlap k : ℕ) :
    Settings :=
  let S := systemOf d h hq cs
  let p := params d s q cs
  let row : ℝ := 2 * overlap + 1
  let U := refinementU I cs.length p row
  let base := 200 * I.m / d.ε
  let localU := p.alpha * p.h^2 * (3 * U^2)
  let b := plan S U row k (priceBound U) (Local.radius p.h d.L localU)
    (Local.lip I p.alpha d.L localU base) p.eta (k * (2 * overlap + 1))
  let blockU := p.alpha * p.h^2 * localPairBound U row k
  ⟨U, b, Local.radius p.h d.L blockU, Local.lip I p.alpha d.L blockU base⟩

noncomputable def Settings.precision (u : Settings) (k : ℕ)
    (S : SaddleSystem) (i : Fin S.q) :=
  bits S i (responseBound u.initial) (rootError u.initial k u.b) u.radius u.lip

noncomputable def response (h : Ready d s) (hq : 0 ≤ q) (cs : Cuts I) (overlap k : ℕ) :
    Response (systemOf d h hq cs) :=
  let S := systemOf d h hq cs
  let u := settings d h hq cs overlap k
  fun r v i =>
    let a := Arithmetic.implementation S i r v
      (Oracle.referenceBlockMap (safe d h hq cs) h.scale i)
      (Oracle.referenceBlockMap_spec (safe d h hq cs) h.scale i)
    a.response (responseBound u.initial) (rootError u.initial k u.b) u.radius u.lip

/-- The call budget, rounded block response and retry law need
only the list of cuts and the numeric parameters. -/
noncomputable def trial (h : Ready d s) (hq : 0 ≤ q) (cs : Cuts I) (overlap k t : ℕ) :
    PMF (Option (IpmState I)) :=
  let S := systemOf d h hq cs
  let p := params d s q cs
  let row : ℝ := 2 * overlap + 1
  let u := settings d h hq cs overlap k
  let U := u.initial
  let b := u.b
  let select := S.sel2 (rate U (row * k)) b.D
  let fee := fun (z : Iter S) g => if Cap.IsBlock S (select z.1 z.2 g) then 1 else 0
  let P := S.genProcess select (response d h hq cs overlap k) (cutoff U)
  let run := Cap.draw P fee (0,0)
    (Algo.Passes S p.eta) (2 / (k : ℝ)) b.K t
  run.map (Option.map fun z => refineResultNum (point d s) cs p z.val.1 z.val.2)

-- Sketch: On every good reply the two numerical processes are
-- identical. Only the refinement evidence is erased on return.
theorem trial_eq {overlap : ℕ} (c : ActiveCall d q overlap) (k t : ℕ) :
    trial d (ready d c.active) c.quality c.cuts overlap k t =
      (Cap.attemptLaw c.toCall k t).map (Option.map fun z => (c.update z).val) := by
  rfl

end BlockFlow.Ipm.Nonlinear.Raw
