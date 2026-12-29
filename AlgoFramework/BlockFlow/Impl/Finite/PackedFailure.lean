import BlockFlow.Impl.Finite.LaunchRep

/-!
# Conditional success of the packed numerical trial

Use the grid and drift hypotheses of the finite trial analysis.
All static offsets and the initial mutable state are generated
inside the packed setup. The event refers to the original residual
condition on the decoded final vectors. Checking that condition
with outward rounding remains a separate specification.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo
open BlockFlow.Rbcd.Budget Finset Engine.Independent Engine.Stochastic
open BlockFlow.Ipm.Driver

variable {S : SaddleSystem}

-- Sketch: The setup computes a valid environment for every tape.
-- Substitution of the pathwise equality transfers the original
-- failure event without paying for an extra approximation.
theorem packed_trial_failure (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {R U Bmin Bmax ε η ζ : ℝ} {k g n s D K : Nat} [NeZero D] (hR : 2 ≤ R)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs) (hu : Initial S rs vs U)
    (hUB : U ≤ dyadicScale R ^ (k + 20)) (hs : (s : ℝ) ≤ dyadicScale R ^ (k + 2))
    (hrow : ∀ c, ∑ j, |S.M c j| ≤ s) (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ s)
    (hh : 1 / dyadicScale R ^ 85 ≤ a.h) (hhmax : a.h ≤ 15)
    (hb : a.Bounds Bmin Bmax) (hmin : 1 / dyadicScale R ^ (k + 10) ≤ Bmin)
    (hmax : Bmax ≤ dyadicScale R ^ 87)
    (hε : 1 / dyadicScale R ^ (33 * k + 1366) ≤ ε) (hgrid : blockGridMin R k ≤ n)
    (hgu : n ≤ BlockFlow.Ipm.GridTrim.gridAt R g) (hn : 0 < n)
    (b : TrialBudget S U s (a.priceBound (cutoff U)) (a.radius U s Bmin Bmax)
      (a.lipschitz U s Bmin Bmax) η ζ ε s D K)
    (resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i)) :
    (Law.uniform (Fin D × Fin D)).probability K
      (fun xs => ¬ Passes S η (decoded n (runPacked S
        (launchInput a d R k g n D U s Bmin Bmax) xs))) ≤ 1 / 4 := by
  have hp : 0 < U := lt_of_lt_of_le zero_lt_one hu.one_le
  simp only [runPacked_eq a hd R k g hn hp (Nat.cast_nonneg s)]
  exact finite_trial_failure a hd hR hsol hu hUB hs hrow hL hh hhmax hb hmin hmax
    hε hgrid hgu hn b resp hresp

end BlockFlow.Impl.Finite
