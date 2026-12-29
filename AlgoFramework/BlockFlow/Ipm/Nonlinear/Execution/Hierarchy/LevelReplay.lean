import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.SplitReplay
import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.PublicBracket
import BlockFlow.Impl.Level.RationalDriverWidth
import BlockFlow.Impl.Level.RoundedPublicLevel
import BlockFlow.Impl.Level.PublicWork

/-!
# Preserve the exact sign program of a hierarchy level

Scalar interpretation erases the extra comparison-round operations
while retaining every sign request and continuation. The local
split equality therefore yields pointwise equality of sign methods.
Compact dimensions and capacities inherit the original envelope on
every structural parent, independent of earlier random outcomes.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Level BlockFlow.Impl.CMGGame BlockFlow.Impl.PackedGraph
open BlockFlow.Gen.IncidentPack

-- Sketch: Exact scalar elimination preserves method sequencing.
theorem signEq_bind {A B : Type} {p q : Method (Ret ℝ) A}
    {f g : A → Method (Ret ℝ) B} (hp : realSigns p = realSigns q)
    (hf : ∀ a, realSigns (f a) = realSigns (g a)) :
    realSigns (p >>= f) = realSigns (q >>= g) := by
  rw [realSigns_bind,realSigns_bind,hp,funext hf]

-- Sketch: Separate the common zero-volume test from a tape-indexed
-- opaque callback, and eliminate the callback's exact scalar replies.
theorem signEq_tested {A : Type} (n T : ℕ) (test : Method (OpRet ℝ) Bool)
    (p q : List (Fin n → Bool) → Method (OpRet ℝ) (Option A))
    (h : ∀ tape, evalExact (p tape) = evalExact (q tape)) :
    realSigns (do
      let done ← liftScalar test
      if done then pure none else
        let tape ← Method.ask (R := Ret ℝ) (.signs n T)
        liftScalar (p tape)) =
    realSigns (do
      let done ← liftScalar test
      if done then pure none else
        let tape ← Method.ask (R := Ret ℝ) (.signs n T)
        liftScalar (q tape)) := by
  apply signEq_bind rfl
  intro done
  cases done
  · simp only [Bool.false_eq_true,if_false]
    apply signEq_bind rfl
    intro tape
    rw [realSigns_lift,realSigns_lift,h tape]
  · rfl

-- Sketch: The node is exactly the tested sign program, with the
-- actual split callback substituted for its arbitrary scalar method.
theorem nodeCore_signEq {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (P : Fin n → ℕ) (parent : Fin n → Bool) (φ ε : ℝ) (T : ℕ)
    (game repair : FairCall ℝ n m) (round₁ round₂ : ℝ → Method (OpRet ℝ) ℝ)
    (h : ∀ tape, evalExact (BlockFlow.Impl.Repair.roundedSplitM G c P parent φ ε T round₁ game repair tape) =
      evalExact (BlockFlow.Impl.Repair.roundedSplitM G c P parent φ ε T round₂ game repair tape)) :
    realSigns (roundedNodeCore G c P parent φ ε T round₁ game repair) =
      realSigns (roundedNodeCore G c P parent φ ε T round₂ game repair) :=
  signEq_tested n T (zeroWeightM G c P parent)
    (BlockFlow.Impl.Repair.roundedSplitM G c P parent φ ε T round₁ game repair)
    (BlockFlow.Impl.Repair.roundedSplitM G c P parent φ ε T round₂ game repair) h

-- Sketch: The local split equality applies directly at the public
-- degree and bracket bounds.
theorem nodeCore_roundM {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (P : Fin n → ℕ) (parent : Fin n → Bool) (φ ε : ℝ) (B r T : ℕ)
    (game repair : FairCall ℝ n m) (hn : n ≤ B) (hm : m ≤ B)
    (hT : T ≤ roundBound B r) (hc : ∀ e, 0 ≤ c e ∧ c e ≤ (B:ℝ)+1) :
    realSigns (roundedNodeCore G c P parent φ ε T (roundM (bracketBits B r) (cmgGrid B r T)) game repair) =
      realSigns (roundedNodeCore G c P parent φ ε T (fun x => pure (gridFloorReal (cmgGrid B r T) x)) game repair) :=
  nodeCore_signEq G c P parent φ ε T game repair _ _ (fun tape =>
    roundedSplitM_roundM G c P parent φ ε T _ _ game repair tape
      ((B:ℝ)+1) (by positivity) hc (by unfold cmgGrid; positivity) (bracketBits_fits B r n m T hn hm hT))

section Level

variable {n m L : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}
variable (x : BlockFlow.Impl.Level.Input ℝ G cuts L)

/-- Local sign-program congruence on every actual prepared parent. -/
def NodeSignEq (node₁ node₂ : NodeCall (Ret ℝ) ℝ n m) : Prop :=
  ∀ vs (hn : vs.Nodup) scratch,
    realSigns (node₁ (x.prepare vs hn scratch).1.2) =
      realSigns (node₂ (x.prepare vs hn scratch).1.2)

-- Sketch: Same parent node sign programs produce equal split masks
-- and identical child recursion. Induct over the remaining depth.
theorem runM_signEq (node₁ node₂ : NodeCall (Ret ℝ) ℝ n m)
    (hnode : NodeSignEq x node₁ node₂) (fuel : ℕ) (vs : List (Fin n))
    (hn : vs.Nodup) (scratch : Scratch n) :
    realSigns (BlockFlow.Impl.Level.runM x node₁ fuel vs hn scratch) = realSigns (BlockFlow.Impl.Level.runM x node₂ fuel vs hn scratch) := by
  induction fuel generalizing vs scratch with
  | zero => rfl
  | succ fuel ih =>
    unfold BlockFlow.Impl.Level.runM
    split
    · rfl
    · apply signEq_bind (hnode vs hn scratch)
      intro out
      cases out with
      | none => rfl
      | some s =>
        apply signEq_bind (ih _ _ _)
        intro left
        by_cases hr : s.recurRight
        · simp only [hr,if_true]
          exact signEq_bind (ih _ _ _) (fun _ => rfl)
        · simp only [hr,Bool.false_eq_true,if_false]

-- Sketch: The pure scatter sees exactly the same root label results.
theorem levelM_signEq (node₁ node₂ : NodeCall (Ret ℝ) ℝ n m)
    (hnode : NodeSignEq x node₁ node₂) (depth : ℕ) :
    realSigns (levelM x node₁ depth) = realSigns (levelM x node₂ depth) := by
  unfold levelM
  exact signEq_bind (runM_signEq x node₁ node₂ hnode _ _ _ _) (fun _ => rfl)

-- Sketch: The constant preparation is unchanged, and both local
-- node callbacks are instantiated with its exact same result.
theorem roundedPublicLevel_signEq (B r : ℕ) (round₁ round₂ : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (h : let a := (levelCountsPlan n m B r).value
      ∀ c : Constants ℝ, NodeSignEq x
        (roundedConcreteNode c.φ c.ε a.rounds (round₁ (cmgGrid B r a.rounds))
          ((BlockFlow.Impl.Fair.hierarchyProviderPlan (n:=n) (m:=m) B r c.ε c.roundQ c.repairQ).value))
        (roundedConcreteNode c.φ c.ε a.rounds (round₂ (cmgGrid B r a.rounds))
          ((BlockFlow.Impl.Fair.hierarchyProviderPlan (n:=n) (m:=m) B r c.ε c.roundQ c.repairQ).value))) :
    realSigns (roundedPublicLevelM round₁ x B r) = realSigns (roundedPublicLevelM round₂ x B r) := by
  unfold roundedPublicLevelM
  apply signEq_bind rfl
  intro c
  exact levelM_signEq x _ _ (h c) _

-- Sketch: The packed graph inherits the original edge capacity by
-- the retained edge map. The existing dimensions theorem supplies
-- the local graph bounds used by the public bracket calculation.
theorem roundedPublicLevel_roundM (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hc : ∀ e, 0 ≤ x.capacity e ∧ x.capacity e ≤ (B:ℝ)+1) :
    realSigns (roundedPublicLevelM (roundM (bracketBits B r)) x B r) =
      realSigns (roundedPublicLevelM (fun D z => pure (gridFloorReal D z)) x B r) := by
  apply roundedPublicLevel_signEq
  dsimp only
  intro c vs hv scratch
  let a := (levelCountsPlan n m B r).value
  let d := (x.prepare vs hv scratch).1.2
  obtain ⟨p,hp⟩ := x.prepare_rep vs hv scratch
  have hdim := preparedDims_le x vs hv scratch
  have hcap : ∀ e, 0 ≤ d.geometry.cap e ∧ d.geometry.cap e ≤ (B:ℝ)+1 := by
    dsimp only [d]
    rw [hp.cap]
    intro e
    exact hc (p.edge e)
  unfold roundedConcreteNode
  exact nodeCore_roundM d.geometry.graph d.geometry.cap d.geometry.labels _ c.φ c.ε
    B r a.rounds _ _ (hdim.1.trans hn) (hdim.2.trans hm)
    (publicCounts_le B r n m hn hm).1 hcap

end Level
end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
