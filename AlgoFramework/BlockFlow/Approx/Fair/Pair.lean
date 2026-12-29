import BlockFlow.Approx.Fair.Finalize
import BlockFlow.Approx.Fair.Iteration

/-!
# L8: a fair pair using only a fixed auxiliary approximator

The D26 model combines the residual algorithm of Li and Li §2
with a fixed-family progress row and exact imbalance correction.
The lower-level routing theorem is used only through Fixed. All
calls use the same cut family on the original capacities.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.ForestRouting

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (cuts : List (Finset (Fin n))) (s t : Fin n) (ε q δ : ℝ)

/-- Use a positive budget even when the initial cut already suffices. -/
noncomputable def calls : ℕ := iterationBudget c (ε / 4) δ + 1

/-- The complete mathematical algorithm for a supplied maximum
spanning forest. The lower bound δ concerns positive edges only. -/
noncomputable def withForest (F : Finset (Fin m)) : Finset (Fin n) × (Fin m → ℝ) :=
  let N := calls c ε δ
  let a := iteration G c cuts s t (ε / 4) (accuracy ε q N) N
  (a.cut, finish G c cuts s t ε q F a)

/-- Reference model choosing any maximum spanning forest. The
forest construction and its work are a separate implementation task. -/
noncomputable def fixedPair : Finset (Fin n) × (Fin m → ℝ) :=
  withForest G c cuts s t ε q δ (Classical.choose (exists_maxSpanningForest G c))

variable {G c cuts s t ε q δ}

-- Sketch: Choose the uniform accuracy, run the bounded iteration,
-- and apply the fair-pair conclusion with its correction.
theorem withForest_fair (h : Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e)
    (hq : 1 ≤ q) (hst : s ≠ t) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : 0 < δ) (hgap : ∀ e, 0 < c e → δ ≤ c e) {F : Finset (Fin m)}
    (hF : MaxSpanningForest G c F) :
    let o := withForest G c cuts s t ε q δ F
    FairPair G c s t (1 + ε) o.1 o.2 := by
  have hn : 0 < calls c ε δ := Nat.succ_pos _
  obtain ⟨ha, ha1, ha'⟩ := accuracy_bounds he he1 hq hn
  have hrun := iteration_correct G c cuts s t _ _ hst hc (by positivity : 0 < ε / 4)
    hd hgap ha ha1 ha' (Nat.le_succ _)
  exact hrun.fair h hc hq hF he he1 hn

-- Sketch: Instantiate the parametric result with a maximum forest.
theorem fixedPair_fair (h : Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e)
    (hq : 1 ≤ q) (hst : s ≠ t) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : 0 < δ) (hgap : ∀ e, 0 < c e → δ ≤ c e) :
    let o := fixedPair G c cuts s t ε q δ
    FairPair G c s t (1 + ε) o.1 o.2 :=
  withForest_fair h hc hq hst he he1 hd hgap
    (Classical.choose_spec (exists_maxSpanningForest G c))

end BlockFlow.Approx.Fair
