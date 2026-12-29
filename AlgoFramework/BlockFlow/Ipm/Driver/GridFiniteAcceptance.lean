import BlockFlow.Ipm.Driver.GridFiniteTrial
import BlockFlow.Rbcd.Scalar.GridPasses

/-! The actual numerical trial satisfies the original acceptance test
with probability at least three quarters. Its result is the decoded
finite state, not an exact scalar response witness. The final residual
checker can consume that state with its own outward error allowance. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo
open BlockFlow.Rbcd.Budget Finset Engine.Independent Engine.Stochastic

variable {S : SaddleSystem}

/-- Failure to pass the original residual test for the actual finite
numerical source. The law still uses the original independent draw
alphabet and full trial length. -/
theorem finite_trial_failure (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {R U Bmin Bmax ε η ζ : ℝ} {k g n s D K : Nat} [NeZero D] (hR : 2 ≤ R)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs) (hu : Initial S rs vs U)
    (hUB : U ≤ dyadicScale R^(k+20)) (hs : (s : ℝ) ≤ dyadicScale R^(k+2))
    (hrow : ∀ c, ∑ j, |S.M c j| ≤ s) (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ s)
    (hh : 1/dyadicScale R^85 ≤ a.h) (hhmax : a.h ≤ 15)
    (hb : a.Bounds Bmin Bmax) (hmin : 1/dyadicScale R^(k+10) ≤ Bmin) (hmax : Bmax ≤ dyadicScale R^87)
    (hε : 1/dyadicScale R^(33*k+1366) ≤ ε) (hgrid : blockGridMin R k ≤ n)
    (hgu : n ≤ BlockFlow.Ipm.GridTrim.gridAt R g) (hn : 0 < n)
    (b : TrialBudget S U s (a.priceBound (cutoff U)) (a.radius U s Bmin Bmax)
      (a.lipschitz U s Bmin Bmax) η ζ ε s D K)
    (resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i)) :
    let P := finiteProcess a d R k g n D U s Bmin Bmax hn
    let start : FiniteState S := (fun _ => (0,0),fun _ => (0,0))
    (Law.uniform (Fin D × Fin D)).probability K
      (fun xs => ¬ BlockFlow.Algo.Passes S η (decoded n (P.run xs start))) ≤ 1/4 := by
  classical
  intro P start
  have ht := finite_trial_tail a hd hR hsol hu hUB hs hrow hL hh hhmax hb hmin hmax hε hgrid hgu hn b resp hresp
  let Q (xs : List (Fin D × Fin D)) : Prop := P.stop (P.run xs start)=true ∨
    ζ ≤ S.lyap rs vs (decoded n (P.run xs start)).1 (decoded n (P.run xs start)).2
  change ((Law.uniform (Fin D × Fin D)).probability K Q : ℝ) ≤ 1/4 at ht
  have hinc (xs : List (Fin D × Fin D)) (_ : xs.length=K)
      (h : ¬ BlockFlow.Algo.Passes S η (decoded n (P.run xs start))) : Q xs := by
    by_contra hnQ
    have hstop : P.stop (P.run xs start)=false := Bool.eq_false_of_not_eq_true (fun hh => hnQ (Or.inl hh))
    have hreg : (∑ c, |(decoded n (P.run xs start)).1 c|) +
        ∑ j, |(decoded n (P.run xs start)).2 j| < cutoff U :=
      not_le.mp (of_decide_eq_false hstop)
    have hgap : S.lyap rs vs (decoded n (P.run xs start)).1 (decoded n (P.run xs start)).2 ≤ ζ :=
      (lt_of_not_ge (fun hh => hnQ (Or.inr hh))).le
    exact h (a.grid_passes_of_lyap hsol hu hrow (Nat.cast_nonneg _) b.target hb b.gap.le b.gap_le hreg hgap)
  have hm := (Law.uniform (Fin D × Fin D)).probability_mono K hinc
  refine hm.trans ?_
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact ht

end BlockFlow.Ipm.Driver
