import BlockFlow.Impl.Fair.Interface
import BlockFlow.Approx.Fair.Contraction

/-!
# D12: partial routing on a symmetric correction box

Materialize scaled capacities once, and use them both for the
symmetric flow box and for the fixed reference rows. A successful
routing reply fits the current congestion and halves the required
residual congestion. A cut reply is impossible for a routable demand.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Fair
open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

/-- Materialize all scaled capacities by opaque products. -/
def scaleCapsM {V : Type} [Inhabited V] (κ : V) (c : Fin m → V) :
    Method (OpRet V) (Fin m → V) :=
  Method.gather fun e => Method.ask (R := OpRet V) (.mul κ (c e))

/-- The exact interpretation is ordinary scalar multiplication. -/
-- Sketch: Evaluate the indexed product gather.
theorem scaleCapsM_eval (κ : ℝ) (c : Fin m → ℝ) :
    evalExact (scaleCapsM κ c) = κ • c := by
  rw [scaleCapsM, eval_gather]
  rfl

/-- The scaling gather asks once at each edge. -/
-- Sketch: Apply the uniform per-entry allowance.
theorem scaleCapsM_within {V : Type} [Inhabited V] (κ : V) (c : Fin m → V)
    (hCost : ℕ) : (scaleCapsM κ c).Within (opFee hCost) m := by
  simpa [scaleCapsM] using (gather_within (hCost := hCost) (b := 1)
    (fun e : Fin m => Method.within_ask (R := OpRet V) (.mul κ (c e)) (opFee hCost)))

/-- One partial routing at a symmetric scaled box. The supplied
accuracy is fixed at 1/(2q) in the exact contraction. -/
def contractM {V : Type} [Inhabited V] (call : RouteCall V n m)
    (c : Fin m → V) (κ η : V) (b : Fin n → V) :
    Method (OpRet V) (Option (Fin m → V)) := do
  let caps ← scaleCapsM κ c
  let reply ← call b ⟨caps, caps⟩ caps (Vector.replicate n false) η
  match reply with
  | some (.inr f) => pure (some f)
  | _ => pure none

/-- With a uniformly bounded callback, contraction pays one
edge gather plus the callback's allowance. -/
-- Sketch: Both terminal branches return immediately.
theorem contractM_within {V : Type} [Inhabited V] (call : RouteCall V n m)
    (c : Fin m → V) (κ η : V) (b : Fin n → V) (hCost B : ℕ)
    (hcall : ∀ b u caps S η, (call b u caps S η).Within (opFee hCost) B) :
    (contractM call c κ η b).Within (opFee hCost) (m + B) := by
  unfold contractM
  exact (scaleCapsM_within κ c hCost).bind (m := B) fun caps =>
    (hcall b ⟨caps, caps⟩ caps _ η).bind (m := 0) fun out => by
      cases out with
      | none => exact Method.within_pure _ _
      | some o => cases o <;> exact Method.within_pure _ _

/-- The exact partial route accepts every routable correction
demand and leaves a residual routable at half the congestion. -/
-- Sketch: Apply the directed callback contract on the symmetric
-- scaled box. A violating cut contradicts routability; an accepted
-- flow satisfies the fixed-row accuracy required by Fixed.half.
theorem contractM_correct {G : Digraph n m} {c : Fin m → ℝ}
    {cuts : List (Finset (Fin n))} {q κ : ℝ} {b : Fin n → ℝ}
    (call : RouteCall ℝ n m) (hcall : RouteCall.Correct G cuts call)
    (h : BlockFlow.Approx.Fair.Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e)
    (hq : 1 ≤ q) (hk : 0 < κ) (hb : Routable G c b κ) :
    ∃ f, evalExact (contractM call c κ (1 / (2 * q)) b) = some f ∧
      (∀ e, |f e| ≤ κ * c e) ∧ Routable G c (remainder G b f) (κ / 2) := by
  let caps : Fin m → ℝ := κ • c
  let box : BoxData ℝ m := ⟨caps, caps⟩
  have hu : box.model.Valid caps := symmetric_valid hc hk.le
  have hq0 : 0 < q := by linarith
  have hη : 0 < 1 / (2 * q) := by positivity
  have hη1 : 1 / (2 * q) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨o, he, ho⟩ := hcall b box caps (Vector.replicate n false) _ hu
    (sum_zero_of_route hb) hη hη1
  simp only [contractM, evalExact_bind, scaleCapsM_eval]
  change evalExact (call b box caps (Vector.replicate n false) (1 / (2 * q))) = some o at he
  rw [he]
  cases o with
  | inl X =>
    exact (symmetric_no_violation hb (cutSet X) ho).elim
  | inr f =>
    refine ⟨f, rfl, ?_, ?_⟩
    · intro e
      exact abs_le.mpr (ho.1 e)
    · apply h.half hq hk hb
      intro C hC
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hC
      exact ho.2 (some i)

end BlockFlow.Impl.Fair
