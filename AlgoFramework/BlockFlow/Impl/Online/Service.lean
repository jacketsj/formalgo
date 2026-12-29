import BlockFlow.Spec.Eval
import BlockFlow.Impl.Runtime.Ticket

/-!
# Online numerical service interface

The scalar channel has exactly the original operations. The second
channel receives a graph and its current split weights, the problem
scale in bits and the refinement countdown. It supplies a single
numerical ticket. Each such call has a separate explicit price.
-/

namespace BlockFlow.Impl.Online

open Engine BlockFlow.Spec BlockFlow.Impl.Runtime

/-- A request on the reduced graph. The number of groups and blocks
in the max-flow instance is the number of reduced edges. -/
structure Request (V : Type) where
  n : ℕ
  m : ℕ
  graph : Digraph n m
  weights : Fin (m + m) → V
  ell : ℕ
  left : ℕ

abbrev Query (V : Type) := OpQ V ⊕ Request V

/-- Replies include no solver iterates or oracle certificates. -/
def Reply (V : Type) : Query V → Type
  | .inl q => OpRet V q
  | .inr _ => Option (Ticket V)

variable {V A : Type}

/-- Embed the scalar-only calculations. -/
def scalar : Method.Reduction (OpRet V) (Reply V) :=
  fun q => Method.ask (R := Reply V) (.inl q)

/-- Scalar prices plus one charge per numerical request. -/
def price (hCost c : ℕ) : Query V → ℕ := Sum.elim (opFee hCost) (fun _ => c)

-- Sketch: Each scalar request is forwarded once with unchanged price.
theorem scalar_within (c : ℕ) {m : Method (OpRet V) A} {hCost b : ℕ}
    (h : m.Within (opFee hCost) b) : (m.link scalar).Within (price hCost c) b :=
  h.link scalar fun _ => Method.within_ask _ _

variable (draw : Request ℝ → PMF (Option (Ticket ℝ)))

/-- Interpret scalar questions exactly and draw a fresh numerical
input conditionally on each explicit request. -/
noncomputable def provide : ∀ q, PMF (Reply ℝ q)
  | .inl q => PMF.pure (evalOp q)
  | .inr r => draw r

-- Sketch: Linking forwards only scalar questions. All replies are
-- point masses, so the resulting distribution is deterministic.
theorem scalar_law (m : Method (OpRet ℝ) A) :
    (m.link scalar).interpret (provide draw) = PMF.pure (evalExact m) := by
  rw [Method.interpret_link]
  have he (q : OpQ ℝ) : (scalar q).interpret (provide draw) = PMF.pure (evalOp q) :=
    Method.interpret_ask (R := Reply ℝ) (.inl q) (provide draw)
  simp only [he]
  induction m with
  | done a => rfl
  | call q k ih =>
    rw [Method.interpret]
    simp only [bind, PMF.pure_bind]
    exact ih _

end BlockFlow.Impl.Online
