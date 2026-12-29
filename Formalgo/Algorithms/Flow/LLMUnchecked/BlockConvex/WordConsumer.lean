import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordSpec

set_option linter.all false

/-! # Publishing a verified word-RAM run

The conditional step from one machine witness to a public statement. The
witness supplies the program, the answer it computes on every trial, its
running time, its word width, and a counted set covering every rejection.
This is the analogue of `MaxFlow/Public/Trials` and `Width`.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.Word

/-- Everything an implementation must prove about one fixed program. -/
structure Witness (α : Type) [PublicInput α] (accepts : α → Output → Prop) (a : ℕ) where
  time : Budget
  bits : Budget
  bad : Trial α bits.eval → Prop
  run : List ℕ × List ℕ → Output
  pSol : Formalgo.Lib.IR.Prog
  solBudget : List ℕ × List ℕ → ℕ
  cert : MachineKit.Portable.Certificate pSol ⟨fun z y => y = run z⟩ solBudget
  halts : ∀ t : Trial α bits.eval,
    solBudget (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
      (List.ofFn t.bits).map Fin.val) ≤ time.eval t.input
  accepted : ∀ t : Trial α bits.eval,
    (run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
      (List.ofFn t.bits).map Fin.val)).1 = 1 →
    accepts t.input (run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
      (List.ofFn t.bits).map Fin.val))
  coverage : ∀ t : Trial α bits.eval,
    (run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
      (List.ofFn t.bits).map Fin.val)).1 ≠ 1 →
    (run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
      (List.ofFn t.bits).map Fin.val)).1 = 0 ∧ bad t
  rare : ∀ x : α, failureProbability bad x ≤ 1 / (PublicInput.R x : ℚ) ^ a
  bits_le : ∀ x : α, bits.eval x ≤ time.eval x

variable {α : Type} [PublicInput α] {accepts : α → Output → Prop} {a : ℕ}

theorem Witness.solves (w : Witness α accepts a) : SolvesNearLinear α accepts a := by
  refine ⟨w.time, w.bits, w.bad, w.run, w.pSol, w.solBudget, ⟨w.cert⟩, w.bits_le, w.rare,
    fun t => ?_, w.halts⟩
  by_cases h : (w.run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode t.input),
      (List.ofFn t.bits).map Fin.val)).1 = 1
  · exact Or.inl ⟨h, w.accepted t h⟩
  · exact Or.inr (w.coverage t h)

theorem tCirc_of_witness (w : Witness CircInput CircInput.accepts a) : TCirc a := w.solves

theorem tLin_of_witness (w : Witness (EdgeInput 1) EdgeInput.acceptsLinear a) : TLin a :=
  w.solves

theorem tQuad_of_witness (w : Witness (EdgeInput 2) EdgeInput.acceptsQuadratic a) : TQuad a :=
  w.solves

theorem tPow_of_witness (w : Witness PowInput PowInput.accepts a) : TPow a := w.solves

theorem tHigh_of_witness (w : Witness HighInput HighInput.accepts a) : THigh a := w.solves

theorem tMinCost_of_witness (w : Witness MinCostInput MinCostInput.accepts a) : TMinCost a :=
  w.solves

theorem tSquareOverLinear_of_witness
    (w : Witness SqOverLinInput SqOverLinInput.accepts a) : TSquareOverLinear a :=
  w.solves

theorem tKCommodity_of_witness
    (w : Witness KCommodityInput KCommodityInput.accepts a) : TKCommodity a :=
  w.solves

theorem tKMultiflow_of_witness
    (w : Witness KMultiflowInput KMultiflowInput.accepts a) : TKMultiflow a :=
  w.solves

end Formalgo.Algorithms.BlockConvexFlow.Word
