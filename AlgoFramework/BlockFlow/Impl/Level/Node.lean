import BlockFlow.Impl.Level.DriverCorrect
import BlockFlow.Impl.Level.DriverWork

/-!
# Scalar and fresh-tape requests at a clustering node

A represented node consumes opaque scalar operations and a fresh local
sign tape. A zero-volume parent completes immediately after its degree
test. Otherwise the packed game and repair method consumes the tape
with its two fixed-family fair providers. Requests refer only to the
local graph dimensions.
-/

namespace BlockFlow.Impl.Level

open Engine Engine.Independent BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.CutCoords
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.CMGGame BlockFlow.Approx BlockFlow.Approx.Level Finset
open scoped ENNReal

/-- Scalar requests and a fresh independent local sign tape. -/
inductive Query (V : Type) where
  | scalar (q : OpQ V)
  | signs (n T : ℕ)

/-- Reply shapes. The supplied tape is bounded by the actual game fuel,
regardless of its shape-level response. -/
def Ret (V : Type) : Query V → Type
  | .scalar q => OpRet V q
  | .signs n _ => List (Fin n → Bool)

/-- Lift an opaque scalar method into the level's request interface. -/
def liftScalar {V A : Type} (a : Method (OpRet V) A) : Method (Ret V) A :=
  a.link (fun q => Method.ask (R := Ret V) (.scalar q))

/-- Exact scalar answers and independent local sign tapes. -/
noncomputable def provide : (q : Query ℝ) → PMF (Ret ℝ q)
  | .scalar q => PMF.pure (evalOp q)
  | .signs n T => tapePMF (Law.uniform (Fin n → Bool)) T

/-- Scalar operation counts plus the number of sign bits requested. -/
def queryFee {V : Type} (hCost : ℕ) : Query V → ℕ
  | .scalar q => opFee hCost q
  | .signs n T => n * T

-- Sketch: Each scalar request is replaced by one scalar-shaped
-- request with the same fee.
theorem liftScalar_within {V A : Type} {a : Method (OpRet V) A} {hCost fee : ℕ}
    (h : a.Within (opFee hCost) fee) : (liftScalar a).Within (queryFee hCost) fee :=
  h.link _ (fun _ => Method.within_ask _ _)

-- Sketch: A pure exact answer in PMF evaluates the same recursive
-- method tree as evalExact.
theorem scalar_interpret {A : Type} (a : Method (OpRet ℝ) A) :
    a.interpret (fun q => PMF.pure (evalOp q)) = PMF.pure (evalExact a) := by
  induction a with
  | done => rfl
  | call q k ih =>
    rw [Method.interpret]
    change (PMF.pure (evalOp q)).bind (fun x => (k x).interpret _) = _
    rw [PMF.pure_bind, ih]
    rfl

-- Sketch: Linking scalar requests and interpreting the level interface
-- gives the pure exact scalar interpretation.
theorem liftScalar_interpret {A : Type} (a : Method (OpRet ℝ) A) :
    (liftScalar a).interpret provide = PMF.pure (evalExact a) := by
  rw [liftScalar, Method.interpret_link]
  simp only [Method.interpret_ask, provide]
  exact scalar_interpret a

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Test whether the packed parent's degree volume has vanished. -/
def zeroWeightM (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool) :
    Method (OpRet V) Bool := do
  let w ← CMGPrep.weightsM G c P parent
  let zero ← Method.ask (R := OpRet V) (.const 0)
  Method.ask (R := OpRet V) (.le w.total zero)

-- Sketch: The degree preprocessing and two scalar requests pay the test.
theorem zeroWeightM_within (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool) (hCost : ℕ) :
    (zeroWeightM G c P parent).Within (opFee hCost) (2 * m + 2 * n + 5) := by
  unfold zeroWeightM
  refine ((CMGPrep.weightsM_within G c P parent hCost).bind (m := 2) ?_).mono (by omega)
  intro w
  exact fun _ _ => Nat.le_refl _

/-- Actual node on a compact graph, sharing its two fair providers. -/
def nodeCore (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (game repair : FairCall V n m) :
    Method (Ret V) (Option (BlockFlow.Impl.Repair.SplitData n)) := do
  let done ← liftScalar (zeroWeightM G c P parent)
  if done then pure none
  else
    let tape ← Method.ask (R := Ret V) (.signs n T)
    liftScalar (BlockFlow.Impl.Repair.splitM G c P parent φ ε T game repair tape)

/-- Local fee includes the zero-volume scan, the fresh tape bits,
and a single bounded game/repair split. -/
def nodeFee (n m T gameFee repairFee : ℕ) : ℕ :=
  (2 * m + 2 * n + 5) + (n * T + BlockFlow.Impl.Repair.splitFee n m T gameFee repairFee)

-- Sketch: Compose the exact scalar allowances and the explicit
-- local sign-tape fee. A completed leaf makes no tape request.
theorem nodeCore_within (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (game repair : FairCall V n m) (hCost gameFee repairFee : ℕ)
    (hg : ∀ caps, (game caps).Within (opFee hCost) gameFee)
    (hr : ∀ caps, (repair caps).Within (opFee hCost) repairFee) :
    (nodeCore G c P parent φ ε T game repair).Within (queryFee hCost)
      (nodeFee n m T gameFee repairFee) := by
  unfold nodeCore nodeFee
  refine (liftScalar_within (zeroWeightM_within G c P parent hCost)).bind ?_
  intro done
  cases done with
  | true => exact Method.within_pure _ _
  | false =>
    exact (Method.within_ask _ _).bind (fun tape =>
      liftScalar_within (BlockFlow.Impl.Repair.splitM_within G c P parent φ ε T game repair
        tape hCost gameFee repairFee hg hr))

variable {G} {c : Fin m → ℝ}

/- Sketch: The degree total in the exact test is the original context's
parent volume. -/
theorem zeroWeightM_eval (C : CMGContext G c) (parent : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A)) :
    evalExact (zeroWeightM G c C.Ptop parent) = decide (C.volume C.A ≤ 0) := by
  rw [zeroWeightM, evalExact_bind, CMGPrep.weightsM_eval G c C.Ptop C.A parent hp]
  rw [evalExact_bind, evalExact_ask]
  change decide (C.volume C.A ≤ ((0 : ℚ) : ℝ)) = _
  simp only [Rat.cast_zero]

-- Sketch: Interpret the zero-volume test with exact arithmetic.
-- Otherwise the single fresh tape draw produces the pure split
-- evaluation on each tape.
theorem nodeCore_law (C : CMGContext G c) (parent : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A)) (game repair : FairCall ℝ n m) :
    (nodeCore G c C.Ptop parent C.φ C.ε C.T game repair).interpret provide =
      if C.volume C.A ≤ 0 then PMF.pure none
      else (cmgTape C).map (fun tape => evalExact
        (BlockFlow.Impl.Repair.splitM G c C.Ptop parent C.φ C.ε C.T game repair tape)) := by
  rw [nodeCore, Method.interpret_bind, liftScalar_interpret, zeroWeightM_eval C parent hp]
  change (PMF.pure (decide (C.volume C.A ≤ 0))).bind _ = _
  rw [PMF.pure_bind]
  by_cases hz : C.volume C.A ≤ 0
  · simp [hz]; rfl
  · simp only [hz, decide_false, Bool.false_eq_true, if_false, Method.interpret_bind,
      Method.interpret_ask, provide, liftScalar_interpret]
    rw [cmgTape, PMF.map]
    rfl

end BlockFlow.Impl.Level
