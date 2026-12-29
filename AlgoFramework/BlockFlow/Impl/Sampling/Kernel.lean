import BlockFlow.Impl.Sampling.Interface

/-!
# Distribution of service replies and independently generated trials

A service model specifies a cut sampler and deterministic parameter
choices. The bit channel is fixed to fair binary draws. Linking
the three channels yields a single conditional law at every request.
-/

namespace BlockFlow.Impl.Sampling

open Engine BlockFlow.Spec BlockFlow.Impl.Runtime BlockFlow.Impl.Online

/-- Only the graph sampler and the deterministic shape settings vary. -/
structure Kernel where
  family : ∀ r : Request ℝ, PMF (Option (Family (r.n + r.m)))
  settings : Shape → Settings ℝ

namespace Kernel

variable (s : Kernel)

/-- Model interpretation of the four open channels. -/
noncomputable def serve : ∀ q, PMF (Answer ℝ q)
  | .op q => PMF.pure (evalOp q)
  | .cuts r => s.family r
  | .settings x => PMF.pure (s.settings x)
  | .bit => PMF.uniformOfFintype (Fin 2)

/-- Model law of a ticket when the limit permits all requested bits. -/
noncomputable def tape {v : ℕ} (t : ℕ) (f : Family v) (d : Settings ℝ) :=
  (Gen.tapePMF (Independent.Law.uniform (Fin d.it → Fin (2 ^ d.bits) × Fin (2 ^ d.bits))) t).map
    fun gs => some (assemble f d gs)

/-- Bit guard in the model, including for families of arbitrary size. -/
noncomputable def guarded {v : ℕ} (limit t : ℕ) (f : Family v) (d : Settings ℝ) :=
  if d.cost t ≤ limit then tape t f d else PMF.pure none

/-- Conditional distribution obtained by sampling a family and
then, on a successful reply, consulting only its shape. -/
noncomputable def draw (a limit : ℕ) (r : Request ℝ) : PMF (Option (Ticket ℝ)) :=
  (s.family r).bind fun
    | none => PMF.pure none
    | some rows => guarded limit ((a + 15) * r.ell) rows
        (s.settings ⟨r.m, r.ell, r.left, rows.count⟩)

-- Sketch: Replace the fresh fair-bit draws by their exact joint
-- law on full tables, and then on lists of independent tables.
theorem generate_law {v : ℕ} (limit t : ℕ) (f : Family v) (d : Settings ℝ) :
    (generate limit t f d).interpret s.serve = guarded limit t f d := by
  unfold generate guarded
  split
  · let bit : Method (Answer ℝ) (Fin 2) := Method.ask (R := Answer ℝ) .bit
    have hbit : bit.interpret s.serve = PMF.uniformOfFintype (Fin 2) :=
      Method.interpret_ask (R := Answer ℝ) .bit s.serve
    have h := Gen.repeatDraw_law _ s.serve (Coin.pairs_uniform bit s.serve hbit d.bits d.it) t
    rw [Method.interpret_bind, h]
    rfl
  · rfl

-- Sketch: The second question is deterministic, even though the
-- family length is random. Only the guard or trial sampler remains.
theorem supply_law (a limit : ℕ) (r : Request ℝ) :
    (supply a limit r).interpret s.serve = s.draw a limit r := by
  rw [supply, Method.interpret_bind, Method.interpret_ask, draw]
  simp only [serve]
  apply congrArg (PMF.bind (s.family r))
  funext f
  cases f with
  | none => rfl
  | some rows =>
    dsimp only
    rw [Method.interpret_bind, Method.interpret_ask]
    simp only [serve, bind, PMF.pure_bind]
    exact s.generate_law _ _ _ _

-- Sketch: Use the one-question identification at every node of
-- the open program, including subsequent adaptive requests.
theorem lower_law {A : Type} (a limit : ℕ) (m : Method (Reply ℝ) A) :
    (m.link (lower a limit)).interpret s.serve =
      m.interpret (provide (s.draw a limit)) := by
  rw [Method.interpret_link]
  congr 1
  funext q
  cases q with
  | inl q => exact Method.interpret_ask (R := Answer ℝ) (.op q) s.serve
  | inr r => exact s.supply_law a limit r

end Kernel

end BlockFlow.Impl.Sampling
