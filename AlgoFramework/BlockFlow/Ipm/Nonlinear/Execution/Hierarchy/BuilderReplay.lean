import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.LevelReplay
import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.Replay

/-!
# Exact sign replay throughout the hierarchy prefix

The charged comparison floor has the same sign program on any
represented prefix. Each completed level consequently produces the
same appended label vector and continuation. Equality includes the
order, dimensions, and number of actual sign requests, so replay on
any deterministic bit tape preserves the final cursor.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Gen
open BlockFlow.Impl.Level BlockFlow.Impl.Hierarchy BlockFlow.Gen.IncidentPack

variable {n m : ℕ} {G : Digraph n m}

-- Sketch: The same level output is committed by the same pure prefix
-- push. Work with arbitrary round callbacks before specializing them.
theorem advance_signEq (inc : Incidence G) (c : Fin m → ℝ) (B r : ℕ)
    (round₁ round₂ : ℕ → ℝ → Method (OpRet ℝ) ℝ) (s : PrefixData n)
    (h : realSigns (roundedPublicLevelM round₁ ((refinementDataPlan s).value.input inc c) B r) =
      realSigns (roundedPublicLevelM round₂ ((refinementDataPlan s).value.input inc c) B r)) :
    realSigns (roundedAdvanceM round₁ inc c B r s) =
      realSigns (roundedAdvanceM round₂ inc c B r s) := by
  exact signEq_bind h (fun _ => rfl)

-- Sketch: Exact sign interpretation of the level agrees under the
-- public bracket, and the same prefix frame is formed from its result.
theorem advance_roundM (inc : Incidence G) (c : Fin m → ℝ) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hc : ∀ e, 0 ≤ c e ∧ c e ≤ (B:ℝ)+1)
    (s : PrefixData n) :
    realSigns (roundedAdvanceM (roundM (bracketBits B r)) inc c B r s) =
      realSigns (roundedAdvanceM (fun D z => pure (gridFloorReal D z)) inc c B r s) := by
  exact advance_signEq inc c B r _ _ s
    (roundedPublicLevel_roundM ((refinementDataPlan s).value.input inc c) B r hn hm hc)

-- Sketch: Induct on remaining prefix slots using an arbitrary
-- pointwise equality of the two advance programs.
theorem hierarchyRun_signEq (inc : Incidence G) (c : Fin m → ℝ) (B r : ℕ)
    (round₁ round₂ : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (h : ∀ s, realSigns (roundedAdvanceM round₁ inc c B r s) =
      realSigns (roundedAdvanceM round₂ inc c B r s)) (k : ℕ) (s : PrefixData n) :
    realSigns (roundedHierarchyRunM round₁ inc c B r k s) =
      realSigns (roundedHierarchyRunM round₂ inc c B r k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    exact signEq_bind (h s) ih

-- Sketch: Both controllers consume a public level slot and use
-- identical sign continuations. Induct over the remaining slots.
theorem hierarchyRun_roundM (inc : Incidence G) (c : Fin m → ℝ) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hc : ∀ e, 0 ≤ c e ∧ c e ≤ (B:ℝ)+1)
    (k : ℕ) (s : PrefixData n) :
    realSigns (roundedHierarchyRunM (roundM (bracketBits B r)) inc c B r k s) =
      realSigns (roundedHierarchyRunM (fun D z => pure (gridFloorReal D z)) inc c B r k s) :=
  hierarchyRun_signEq inc c B r _ _ (advance_roundM inc c B r hn hm hc) k s

-- Sketch: Final family assembly is a shared pure postprocessing of
-- the two supplied prefix methods.
theorem builder_signEq (G : Digraph n m) (c : Fin m → ℝ) (B a : ℕ)
    (round₁ round₂ : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (h : realSigns (roundedPrefixM round₁ G c B (gameExponent a)) =
      realSigns (roundedPrefixM round₂ G c B (gameExponent a))) :
    realSigns (roundedBuilderM round₁ G c B a) = realSigns (roundedBuilderM round₂ G c B a) :=
  signEq_bind h (fun _ => rfl)

-- Sketch: The prefix start and end assembly have no scalar or
-- sign requests. Use the exact prefix coupling for the full builder.
theorem builder_roundM (G : Digraph n m) (c : Fin m → ℝ) (B a : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hc : ∀ e, 0 ≤ c e ∧ c e ≤ (B:ℝ)+1) :
    realSigns (roundedBuilderM (roundM (bracketBits B (gameExponent a))) G c B a) =
      realSigns (roundedBuilderReal G c B a) := by
  exact builder_signEq G c B a _ _ (hierarchyRun_roundM (Incidence.make G) c B _ hn hm hc _ _)

/-- Lower a fresh sign request to its existing binary table. -/
def signReduction : Method.Reduction SignRet BinaryReplay.Ret :=
  fun q => signTape Tape.bitDraw q.vertices q.rounds

-- Sketch: Scalar elimination and binary expansion commute. Both
-- take the exact scalar answer, and both expand the original local
-- sign request into the same binary table before continuing.
theorem realSigns_bitReduction {A : Type} (p : Method (Ret ℝ) A) :
    (realSigns p).link signReduction = p.link Tape.Installed.bitReduction := by
  induction p with
  | done a => rfl
  | call q next ih =>
    cases q with
    | scalar q => exact ih (evalOp q)
    | signs n t =>
      change (signTape Tape.bitDraw n t >>= fun tape => (realSigns (next tape)).link signReduction) =
        (signTape Tape.bitDraw n t >>= fun tape => (next tape).link Tape.Installed.bitReduction)
      exact congrArg (fun k : List (Fin n → Bool) → Method BinaryReplay.Ret A =>
        signTape Tape.bitDraw n t >>= k) (funext fun tape => ih tape)

-- Sketch: Equal sign programs have equal binary programs, hence
-- the exact supplied-bit evaluation yields equal cursor/result pairs.
theorem replayM_signEq {A : Type} (xs : List ℕ) (p q : Method (Ret ℝ) A) (i : ℕ)
    (h : realSigns p = realSigns q) :
    evalExact (replayM xs p i) = evalExact (replayM xs q i) := by
  rw [replayM_eval,replayM_eval,← realSigns_bitReduction p,← realSigns_bitReduction q,h]

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
