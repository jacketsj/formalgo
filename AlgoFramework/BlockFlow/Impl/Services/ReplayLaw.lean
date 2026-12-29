import BlockFlow.Impl.Services.Replay

/-!
# The law of the finite tape evaluator

A deterministic scalar interpreter with a sufficiently long tape of
independent bits has exactly the law of the adaptive method. The
combined scalar and bit bill bounds the entire tape, even when a
scalar operation has zero fee because its interpretation costs zero.
-/

namespace BlockFlow.Impl.Services

open Engine Engine.Independent BlockFlow.Spec BlockFlow.Gen

/-- One independent bit per cell. -/
noncomputable def randomTape (n : ℕ) := tapePMF (Law.uniform (Fin 2)) n

-- Sketch: Split the tape at its head and use the unit-bit charge.
-- A scalar call consumes no bits. The unspent suffix is ignored at
-- every terminal answer, including rejection.
theorem replay_law {A : Type} {m : Method (Reply ℝ) A} {hCost n : ℕ}
    (h : m.Within (fee hCost) n) :
    (randomTape n).map (fun xs => evalExact (replay m xs)) = m.interpret exactService := by
  induction m generalizing n with
  | done a => exact PMF.map_const _ a
  | call q k ih =>
    cases q with
    | scalar q =>
      have hk : (k (evalOp q)).Within (fee hCost) n :=
        Method.Accounts.weaken (h (evalOp q)) (fun _ t ht =>
          (Nat.le_add_left t _).trans ht)
      rw [Method.interpret]
      change _ = (PMF.pure (evalOp q)).bind _
      rw [PMF.pure_bind]
      exact ih (evalOp q) hk
    | bit =>
      cases n with
      | zero =>
        have hn : ∀ q, Nonempty (Reply ℝ q) := by
          rintro (q | _)
          · exact ⟨evalOp q⟩
          · exact ⟨(0 : Fin 2)⟩
        obtain ⟨a, t, ht⟩ := Method.Accounts.exists_result hn (h (0 : Fin 2))
        exact False.elim (by change 1 + t ≤ 0 at ht; omega)
      | succ n =>
        rw [randomTape, tapePMF, ← uniform_lawPMF, PMF.map_bind, Method.interpret]
        change _ = (PMF.uniformOfFintype (Fin 2)).bind _
        congr 1
        funext x
        rw [PMF.map_comp]
        have hk : (k x).Within (fee hCost) n :=
          Method.Accounts.weaken (h x) (fun _ t ht => by
            change 1 + t ≤ n + 1 at ht
            omega)
        exact ih x hk

end BlockFlow.Impl.Services
