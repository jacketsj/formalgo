import BlockFlow.Impl.Fair.RationalFinalize
import BlockFlow.Impl.Fair.HierarchyPair

/-!
# Exact transfer for the public fair pair

Residual and correction routes may have distinct iteration counts.
All capacities, demands and scales are translated by pointwise cast.
The postorder is computed from an identical comparison trace.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

open Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

open BlockFlow.Gen.ForestRouting

theorem parameters (ε q : ℚ) (k : ℕ) :
    Mapped pair (pairParamsM ε q k) (pairParamsM (real ε) (real q) k) := by
  unfold pairParamsM
  refine (const 4).bind fun t => ?_
  refine (div ε t).bind fun θ => ?_
  refine (const 24).bind fun w => ?_
  refine (const k).bind fun v => ?_
  refine (mul w v).bind fun a => ?_
  refine (mul a q).bind fun d => ?_
  refine (div ε d).bind fun η => ?_
  exact Mapped.pure _

theorem forest (x : Euler.Input n m) (c : Fin m → ℚ) :
    Mapped id (maxForestM x c) (maxForestM x (tableMap real c)) := by
  unfold maxForestM Mapped
  refine RatLink.bind_eq (sortPlanM_rat _ _ ?_ _) fun _ => RatLink.pure rfl
  intro i j
  exact le (c j) (c i)

theorem pairWith (x : Euler.Input n m) (c : Fin m → ℚ)
    {p f : RouteCall ℚ n m} {r g : RouteCall ℝ n m} (hp : Routes p r) (hf : Routes f g)
    (s t : Fin n) (ε q : ℚ) (k : ℕ) :
    Mapped (Option.map (Prod.map id (tableMap real)))
      (pairMWith x c p f s t ε q k)
      (pairMWith x (tableMap real c) r g s t (real ε) (real q) k) := by
  unfold pairMWith
  refine (parameters ε q k).bind fun z => ?_
  refine (iteration (storedGraph x) c s t z.1 z.2 hp k).bind fun y => ?_
  cases y with
  | none => exact Mapped.pure _
  | some a =>
    refine (forest x c).bind fun h => ?_
    refine (finish x h.value c hf s t ε q a).bind fun out => ?_
    cases out <;> exact Mapped.pure _

theorem hierarchyPair (x : Euler.Input n m) (d : RowData n m L) (B r : ℕ)
    (c : Fin m → ℚ) (s t : Fin n) (ε q : ℚ) :
    Mapped (Option.map (Prod.map id (tableMap real)))
      (hierarchyPairM x d B r c s t ε q)
      (hierarchyPairM x d B r (tableMap real c) s t (real ε) (real q)) :=
  pairWith x c (routing (storedGraph x) d (publicCounts B r).residual)
    (routing (storedGraph x) d (publicCounts B r).correction) s t ε q _

end BlockFlow.Impl.Fair.Rational
