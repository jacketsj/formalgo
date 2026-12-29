import BlockFlow.Algo.Refine
import BlockFlow.Ipm.RefineStep

/-!
# A3n: from the solver's accepted iterate to A3c's hypotheses (task A3n; part of C-A3)

A2's `refineStepM_spec` returns `solveVal` on the RENUMBERED saddle system (`reindexE` with the
explicit numberings `numC`, `numP`, `numB`); an accepted iterate passes `Passes` there
(`solveVal_passes`). This transfers `Passes` back to the original system in the indexing A3c
(`refine_step_inv`) uses, and identifies the moved point and prices of A2's output with A3c's.

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Loop

open BlockFlow BlockFlow.Ipm.Saddle BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo BlockFlow.Spec

variable {I : BlockInstance}

-- Sketch: `reindexE_priceResidual`, `reindexE_primalResidual`, `reindexE_dom` with
-- eN := (equivFin Coord).symm.trans (numC I), ep := (equivFin _).symm.trans (numP I _); Dom of
-- `system` is −1/h < r c (its `lo`). The moved point / prices: r (equivFin c) = s.1 (numC I c) and
-- v (equivFin k) = s.2 (numP I _ k) by `Equiv.symm_apply_apply` (funext).
theorem passes_transfer (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau) (η : ℝ)
    (s : Iter ((system X y st (fun _ => w) 𝒞 hyp hτ).reindexE
      ((Fintype.equivFin I.Coord).symm.trans (numC I))
      ((Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm.trans (numP I 𝒞.length))
      ((Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I))))
    (hs : Passes _ η s) :
    let r : Fin (Fintype.card I.Coord) → ℝ :=
      fun d => s.1 (numC I ((Fintype.equivFin I.Coord).symm d))
    let v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ :=
      fun j => s.2 (numP I 𝒞.length ((Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm j))
    (∀ j, |(system X y st (fun _ => w) 𝒞 hyp hτ).priceResidual r v j| ≤ η) ∧
      (∀ c, |(system X y st (fun _ => w) 𝒞 hyp hτ).primalResidual r v c| ≤ η) ∧
      (∀ c, -1 / h < r c) ∧
      moved I X h (fun d => r (Fintype.equivFin I.Coord d)) =
        moved I X h (fun c => s.1 (numC I c)) ∧
      movedPrices I X 𝒞 y α h (fun k => v (Fintype.equivFin _ k)) =
        movedPrices I X 𝒞 y α h (fun k => s.2 (numP I 𝒞.length k)) := by
  classical
  let S : Rbcd.SaddleSystem := system X y st (fun _ => w) 𝒞 hyp hτ
  let eN : Fin S.N ≃ Fin (I.m + (I.m + I.J)) :=
    (Fintype.equivFin I.Coord).symm.trans (numC I)
  let ep : Fin S.p ≃ Fin (𝒞.length + I.J) :=
    (Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm.trans (numP I 𝒞.length)
  let eq : Fin S.q ≃ Fin (I.m + (I.m + I.K)) :=
    (Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I)
  have hs' := hs
  change Passes (S.reindexE eN ep eq) η s at hs'
  rcases hs' with ⟨hRp, hRpr, hRdom⟩
  let r : Fin (Fintype.card I.Coord) → ℝ :=
    fun d => s.1 (numC I ((Fintype.equivFin I.Coord).symm d))
  let v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ :=
    fun j => s.2 (numP I 𝒞.length ((Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm j))
  have hfun_r : (fun d : Fin S.N => s.1 (eN d)) = r := by
    funext d
    rfl
  have hfun_v :
      (fun j : Fin S.p => s.2 (ep j)) = v := by
    funext j
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj := hRp (ep j)
    rw [Rbcd.SaddleSystem.reindexE_priceResidual] at hj
    rw [hfun_r, hfun_v] at hj
    simpa using hj
  · intro c
    have hc := hRpr (eN c)
    rw [Rbcd.SaddleSystem.reindexE_primalResidual] at hc
    rw [hfun_r, hfun_v] at hc
    simpa using hc
  · intro c
    have hdom : S.Dom (fun d => s.1 (eN d)) :=
      (Rbcd.SaddleSystem.reindexE_dom (S := S) eN ep eq s.1).mp hRdom
    have hc := hdom c
    rw [hfun_r] at hc
    simpa [S, system, systemWith] using hc
  · apply congrArg (moved I X h)
    funext c
    simp
  · apply congrArg (movedPrices I X 𝒞 y α h)
    funext k
    simp

end BlockFlow.Ipm.Loop
