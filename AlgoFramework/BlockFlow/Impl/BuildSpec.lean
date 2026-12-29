import BlockFlow.Impl.BuildData
import BlockFlow.Spec.Eval

/-!
# Shared definitions for the correctness of `buildDataM` (tasks L3r*)

`buildVal x` is the exact evaluation of the build; `sysE …` is the explicitly numbered system it
must represent. Each component of `SysData.Rep` and of the coefficient equations is proved in its
own module (`Impl/BuildRep/*.lean`); `Impl/BuildDataRep.lean` assembles them.

Frozen (manager-written).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle

/-- The exact output of the build. -/
noncomputable def buildVal {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) :=
  evalExact (buildDataM x)

/-- The explicitly numbered saddle system the build represents. -/
noncomputable def sysE (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau) : SaddleSystem :=
  (system X y st (fun _ => w) 𝒞 hyp hτ).reindexE
    ((Fintype.equivFin I.Coord).symm.trans (numC I))
    ((Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm.trans (numP I 𝒞.length))
    ((Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I))

end BlockFlow.Impl
