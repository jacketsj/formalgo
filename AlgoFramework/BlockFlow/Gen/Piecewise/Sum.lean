import BlockFlow.Gen.Piecewise.Basic

/-! # Finite sums of piecewise-curvature costs

Each summand has a finite exceptional set on a given positive
segment. Their union excludes exactly the points where a
summand's local certificate need not hold. The smooth
second-derivative formulas add on the remaining pieces.
-/
namespace BlockFlow.Gen.Piecewise

open Set
open Curvature (posOrthant posOrthant_convex)

variable {J : ℕ}

theorem curvatureBound_finsum {ι : Type*} [Fintype ι] {L : ℝ} (hL : 1 ≤ L)
    {C : ι → (Fin J → ℝ) → ℝ} (hC : ∀ i, CurvatureBound L (C i)) :
    CurvatureBound L (fun x => ∑ i, C i x) := by
  classical
  refine ⟨hL,ContDiffOn.sum fun i _ => (hC i).c1,
    fun x hx => Finset.sum_nonneg fun i _ => (hC i).nonneg x hx,?_,?_⟩
  · refine ⟨posOrthant_convex,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (hC i).convex.2 hx hy ha hb hab
  · intro x h a b hseg
    choose bad hb using fun i => (hC i).pieces x h a b hseg
    refine ⟨Finset.univ.biUnion bad,fun t ht htb => ?_⟩
    have hs (i : ι) := hb i t ht (fun hi =>
      htb (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩))
    refine ⟨ContDiffAt.sum fun i _ => (hs i).1,?_⟩
    intro k hk hd
    rw [iteratedDeriv_fun_sum (I := Finset.univ)
      (f := fun i s => C i (x+s•h)) (fun i _ => (hs i).1)]
    calc
      _ ≤ ∑ i, (k*L)^2*C i (x+t•h) :=
        Finset.sum_le_sum fun i _ => (hs i).2 k hk hd
      _ = _ := by rw [Finset.mul_sum]

end BlockFlow.Gen.Piecewise
