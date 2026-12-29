import Formalgo.Lib.IR.Semantics
import Formalgo.Core.Code
import Formalgo.Core.IOSpec

/-!
# Source obligations for AlgoIR algorithms

LLM-generated; not checked by a human.

Use this module and `Sugar` to prove execution and cost results. Only the final
application of a target theorem needs to import `Compile`.
-/

namespace Formalgo.Lib.IR

/-- The maximum of the encoded length and all encoded natural numbers. -/
def inputMetric {Input : Type*} [Code Input ℕ] (x : Input) : ℕ :=
  let words := Code.encode (Value := ℕ) x
  words.foldr max words.length

private theorem le_foldr_max_init (words : List ℕ) (init : ℕ) :
    init ≤ words.foldr max init := by
  induction words with
  | nil => exact le_rfl
  | cons _ rest ih => exact ih.trans (Nat.le_max_right _ _)

private theorem le_foldr_max_of_mem {words : List ℕ} {n init : ℕ} (hn : n ∈ words) :
    n ≤ words.foldr max init := by
  induction words with
  | nil => simp at hn
  | cons a rest ih =>
    rcases List.mem_cons.mp hn with rfl | hn
    · exact Nat.le_max_left _ _
    · exact (ih hn).trans (Nat.le_max_right _ _)

theorem length_le_inputMetric {Input : Type*} [Code Input ℕ] (x : Input) :
    (Code.encode (Value := ℕ) x).length ≤ inputMetric x :=
  le_foldr_max_init _ _

theorem le_inputMetric {Input : Type*} [Code Input ℕ] (x : Input) {n : ℕ}
    (hn : n ∈ Code.encode (Value := ℕ) x) : n ≤ inputMetric x :=
  le_foldr_max_of_mem hn

/-- A successful execution consumes exactly the encoded input and produces a valid output. -/
def AlgoIR.Realizes {Input Output : Type*} [Code Input ℕ] [Code Output ℕ]
    (prog : Prog) (spec : IOSpec Input Output) (W T : Input → ℕ) : Prop :=
  ∀ x, ∃ y st k,
    Exec prog.procs (W x) prog.main ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st k ∧
    k ≤ T x ∧ st.inStream = [] ∧ st.outStream = Code.encode (Value := ℕ) y ∧ spec.valid x y

section
variable {ps : List Proc} {W k : ℕ} {s : Stmt} {a b : State}

/-- Each consumed word is paid for by a source step. -/
theorem Exec.inputCost (h : Exec ps W s a b k) :
    a.inStream.length ≤ b.inStream.length + k := by
  induction h with
  | readIn st hin _ => simp [hin]
  | _ => (try dsimp only at *)
         omega

/-- Writes preserve the value bound, including inside calls and arenas. -/
theorem Exec.outputBound (h : Exec ps W s a b k) (ha : ∀ v ∈ a.outStream, v < W) :
    ∀ v ∈ b.outStream, v < W := by
  induction h with
  | seq _ _ ih₁ ih₂ | whileTrue _ _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ ha)
  | ifTrue _ _ _ ih | ifFalse _ _ ih | call _ _ _ _ _ _ ih | withArena _ ih => exact ih ha
  | writeOut st hv =>
    intro v hmem
    rcases List.mem_append.mp hmem with hm | hm
    · exact ha v hm
    · rw [List.mem_singleton.mp hm]
      exact evalExpr_lt hv
  | _ => exact ha
end

end Formalgo.Lib.IR
