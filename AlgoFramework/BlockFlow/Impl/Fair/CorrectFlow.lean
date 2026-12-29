import BlockFlow.Impl.Fair.Contraction
import BlockFlow.Impl.Fair.Remainder
import BlockFlow.Impl.Fair.ForestRouteCorrect
import BlockFlow.Approx.Fair.Correction

/-!
# L8: represented exact correction from partial routing

Repeated directed calls on symmetric boxes halve the remaining
routable congestion. The stored maximum forest routes the
last residual exactly by postorder. Every partial flow is
added to the returned correction by a linear indexed gather.
No scalar arithmetic occurs outside the opaque requests.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRouting
open BlockFlow.Approx BlockFlow.Approx.Fair Finset

variable {n m : ℕ}

/-- Materialize the sum of two represented flow vectors. -/
def addRoutingM {V : Type} [Inhabited V] (f g : Fin m → V) :
    Method (OpRet V) (Fin m → V) :=
  Method.gather fun e => Method.ask (R := OpRet V) (.add (f e) (g e))

/-- Exact evaluation is the pointwise flow sum. -/
-- Sketch: Evaluate the indexed addition gather.
theorem addRoutingM_eval (f g : Fin m → ℝ) :
    evalExact (addRoutingM f g) = f + g := by
  rw [addRoutingM, eval_gather]
  rfl

/-- The addition pass needs one scalar request per edge. -/
-- Sketch: Apply the uniform gather allowance.
theorem addRoutingM_within {V : Type} [Inhabited V] (f g : Fin m → V)
    (hCost : ℕ) : (addRoutingM f g).Within (opFee hCost) m := by
  simpa [addRoutingM] using (gather_within (hCost := hCost) (b := 1)
    (fun e : Fin m => Method.within_ask (R := OpRet V) (.add (f e) (g e)) (opFee hCost)))

/-- The bounded correction loop. At a contraction failure return
none. At the leaf use the actual opaque scalar postorder route. -/
def correctLoopM {V : Type} [Inhabited V] (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : RouteCall V n m) (two η : V) :
    ℕ → V → (Fin n → V) → Method (OpRet V) (Option (Fin m → V))
  | 0, _, b => do
    let z ← scalarRouteM x p b
    pure (some (vectorFn z.value))
  | k + 1, κ, b => do
    match ← contractM call c κ η b with
    | none => pure none
    | some f =>
      let d ← remainderM (storedGraph x) b f
      let next ← Method.ask (R := OpRet V) (.div κ two)
      match ← correctLoopM x p c call two η k next d with
      | none => pure none
      | some g =>
        let out ← addRoutingM f g
        pure (some out)

/-- Compute the shared constants once, then run the bounded
geometric correction to its forest-routing leaf. -/
def correctFlowM {V : Type} [Inhabited V] (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : RouteCall V n m) (q κ : V) (k : ℕ) (b : Fin n → V) :
    Method (OpRet V) (Option (Fin m → V)) := do
  let two ← Method.ask (R := OpRet V) (.const 2)
  let one ← Method.ask (R := OpRet V) (.const 1)
  let den ← Method.ask (R := OpRet V) (.mul two q)
  let η ← Method.ask (R := OpRet V) (.div one den)
  correctLoopM x p c call two η k κ b

/-- Request budget of the recursive correction after preparing
the two shared scalar parameters. -/
def correctLoopBudget (p : Postorder n m) (k B : ℕ) :=
  1 + 2 * p.vertices.length + k * (B + 4 * m + n + 2)

/-- Every scalar path of the correction loop uses the prescribed
budget for a leaf plus one contraction, remainder, division and
addition per recursive level. -/
-- Sketch: Induct on the public depth; early failure reduces the
-- work relative to the full path.
theorem correctLoopM_within {V : Type} [Inhabited V] (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : RouteCall V n m) (two η κ : V) (k : ℕ) (b : Fin n → V)
    (hCost B : ℕ) (hcall : ∀ b u caps S η, (call b u caps S η).Within (opFee hCost) B) :
    (correctLoopM x p c call two η k κ b).Within (opFee hCost) (correctLoopBudget p k B) := by
  induction k generalizing κ b with
  | zero =>
    simpa only [correctLoopM, correctLoopBudget, Nat.zero_mul, Nat.add_zero] using
      (scalarRouteM_within x p b hCost).bind (m := 0)
        (fun z => Method.within_pure (some (vectorFn z.value)) _)
  | succ k ih =>
    unfold correctLoopM
    refine ((contractM_within call c κ η b hCost B hcall).bind
      (m := (1 + 2 * m + n) + (1 + (correctLoopBudget p k B + m))) ?_).mono ?_
    · intro o
      cases o with
      | none => exact Method.within_pure _ _
      | some f =>
        refine (remainderM_within (storedGraph x) b f hCost).bind ?_
        intro d
        refine (Method.within_ask (R := OpRet V) (.div κ two) (opFee hCost)).bind ?_
        intro next
        refine (ih next d).bind (m := m) ?_
        intro z
        cases z with
        | none => exact Method.within_pure _ _
        | some g =>
          exact (addRoutingM_within f g hCost).bind (m := 0) (fun _ => Method.within_pure _ _)
    · unfold correctLoopBudget
      simp only [Nat.add_mul, Nat.one_mul]
      omega

/-- Common constants add four requests to the correction allowance. -/
-- Sketch: Count their requests and apply the correction-loop budget.
theorem correctFlowM_within {V : Type} [Inhabited V] (x : Euler.Input n m) (p : Postorder n m)
    (c : Fin m → V) (call : RouteCall V n m) (q κ : V) (k : ℕ) (b : Fin n → V)
    (hCost B : ℕ) (hcall : ∀ b u caps S η, (call b u caps S η).Within (opFee hCost) B) :
    (correctFlowM x p c call q κ k b).Within (opFee hCost) (4 + correctLoopBudget p k B) := by
  unfold correctFlowM
  refine ((Method.within_ask (R := OpRet V) (.const 2) (opFee hCost)).bind
    (m := 1 + (1 + (1 + correctLoopBudget p k B))) ?_).mono (by simp only [opFee]; omega)
  intro two
  refine (Method.within_ask (R := OpRet V) (.const 1) (opFee hCost)).bind ?_
  intro one
  refine (Method.within_ask (R := OpRet V) (.mul two q) (opFee hCost)).bind ?_
  intro den
  exact (Method.within_ask (R := OpRet V) (.div one den) (opFee hCost)).bind
    (fun η => correctLoopM_within x p c call two η κ k b hCost B hcall)

/-- Exact correction through a represented forest, with the
geometric congestion bound after k partial routing calls. -/
-- Sketch: The leaf is the unique supported exact forest route.
-- Each contraction fits the current congestion, halves the
-- remaining congestion, and its addition restores the exact demand.
theorem correctLoopM_spec {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (hp : p.Rep x F) {G : Digraph n m} (hx : storedGraph x = G)
    {c : Fin m → ℝ} {cuts : List (Finset (Fin n))} {q : ℝ}
    (h : BlockFlow.Approx.Fair.Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e) (hq : 1 ≤ q)
    (hF : MaxSpanningForest G c F) (call : RouteCall ℝ n m)
    (hcall : RouteCall.Correct G cuts call) (k : ℕ) {κ : ℝ} (hk : 0 < κ)
    {b : Fin n → ℝ} (hb : Routable G c b κ) :
    ∃ r, evalExact (correctLoopM x p c call 2 (1 / (2 * q)) k κ b) = some r ∧
      G.inflow r = b ∧
      ∀ e, |r e| ≤ (2 + m * (1 / 2 : ℝ) ^ k) * κ * c e := by
  induction k generalizing κ b with
  | zero =>
    obtain ⟨hf, ha⟩ := forest_correction hc hF hk.le hb
    obtain ⟨g, hg, _⟩ := hb
    have hsum := (zeroSumPerComponent_iff_exists_inflow G b).mpr ⟨g, funext hg⟩
    have hroute := routeOnForest_routes G hF.1 hF.2.1 hsum
    have he := scalarRouteM_correct hp b (routeOnForest G F b)
      (by rw [hx]; exact hf) hroute.1
    refine ⟨routeOnForest G F b, ?_, hf, fun e => (ha e).trans ?_⟩
    · simp only [correctLoopM, evalExact_bind, evalExact_pure, he]
    · rw [pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hk.le) (hc e)
  | succ k ih =>
    obtain ⟨f, he, hf, hr⟩ := contractM_correct call hcall h hc hq hk hb
    obtain ⟨g, hg, hbal, hbound⟩ := ih (by positivity) hr
    refine ⟨f + g, ?_, ?_, ?_⟩
    · simp only [correctLoopM, evalExact_bind, he, remainderM_eval, hx,
        evalExact_ask, evalOp, hg, addRoutingM_eval, evalExact_pure]
    · funext v
      rw [G.inflow_add, hbal, remainder]
      ring
    · intro e
      rw [Pi.add_apply]
      refine (abs_add_le _ _).trans ((add_le_add (hf e) (hbound e)).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by ring)

/-- At the public logarithmic correction depth the represented
method returns an exactly balanced correction of congestion ≤3κ. -/
-- Sketch: The dyadic inequality m·2^(-clog₂ m)≤1 absorbs
-- the last forest term in the recursive correction estimate.
theorem correctFlowM_exact {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (hp : p.Rep x F) {G : Digraph n m} (hx : storedGraph x = G)
    {c : Fin m → ℝ} {cuts : List (Finset (Fin n))} {q : ℝ}
    (h : BlockFlow.Approx.Fair.Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e) (hq : 1 ≤ q)
    (hF : MaxSpanningForest G c F) (call : RouteCall ℝ n m)
    (hcall : RouteCall.Correct G cuts call) {κ : ℝ} (hk : 0 < κ)
    {b : Fin n → ℝ} (hb : Routable G c b κ) :
    ∃ r, evalExact (correctFlowM x p c call q κ (Nat.clog 2 m) b) = some r ∧
      G.inflow r = b ∧ ∀ e, |r e| ≤ 3 * κ * c e := by
  obtain ⟨r, he, hbal, hr⟩ :=
    correctLoopM_spec hp hx h hc hq hF call hcall (Nat.clog 2 m) hk hb
  have hm : (m : ℝ) * (1 / 2 : ℝ) ^ Nat.clog 2 m ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  refine ⟨r, ?_, hbal, fun e => (hr e).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hk.le) (hc e))⟩
  simp only [correctFlowM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_one, Rat.cast_ofNat]
  exact he

end BlockFlow.Impl.Fair
