import Engine.Run
import CompilerLab.Lower

/-! From an executable specification to an actual TD Word RAM bound.
The evaluation limit and the cost are independent. Only actual steps are
charged. LLM-generated, unreviewed. -/

open Formalgo Formalgo.Lib.IR
namespace Engine

def plain : Stmt → Bool
  | .call .. => false
  | .seq a b | .ifThenElse _ a b => plain a && plain b
  | .whileLoop _ a | .withArena a => plain a
  | _ => true

theorem noCalls {s : Stmt} (h : plain s) : s.wfCalls [] := by
  induction s <;> simp_all [plain, Stmt.wfCalls]

def program (s : Stmt) : Prog := ⟨[], s.maxVar, s⟩

theorem formed {s : Stmt} (h : plain s) : (program s).wf :=
  ⟨le_rfl, noCalls h, by simp [program]⟩

variable {I O : Type*} [Code I ℕ] [Code O ℕ]

/-- A successful evaluation on each input. The cap bounds both values
and charged steps. A smaller client budget may be used independently. -/
def Correct (p : Prog) (spec : IOSpec I O) (budget : I → ℕ) (degree : ℕ) : Prop :=
  ∀ x, let cap := (inputMetric x + 2) ^ degree
       ∃ y k fuel, execute p cap fuel (Code.encode x) = some (Code.encode y, k) ∧
         k ≤ min (budget x) cap ∧ spec.valid x y

def operations (p : Prog) := CompilerLab.Word.operations (compileNat (compileBlock p))

variable [∀ w, Code I (BitVec w)] [∀ w, Code O (BitVec w)] [WordCodeCompat I] [WordCodeCompat O]

theorem lift {p : Prog} {spec : IOSpec I O} {budget : I → ℕ} {degree : ℕ}
    (h : Correct p spec budget degree) (hwf : p.wf) :
    ∃ C : ℕ, (tdWordRAM (operations p)).SolvableWithin spec (fun x => C * budget x) := by
  let cap := fun x : I => (inputMetric x + 2) ^ degree
  apply AlgoIR.solvableWithin_of_supported _ p (CompilerLab.Word.supports _) hwf spec cap
    (fun x => min (budget x) (cap x)) _ _ _ budget (fun _ => min_le_left _ _)
  · intro x
    exact Nat.one_le_pow degree _ (by omega)
  · refine ⟨2, degree, fun x => ?_⟩
    change cap x + min (budget x) (cap x) ≤ 2 * cap x
    omega
  · intro x
    obtain ⟨y, k, _, hr, hk, hy⟩ := h x
    obtain ⟨st, he, hi, ho⟩ := execute_sound hr
    exact ⟨y, st, k, he, hk, hi, ho, hy⟩

/-- A frontend emitting a block with no function calls gets the layout for free. -/
theorem promote {s : Stmt} {spec : IOSpec I O} {budget : I → ℕ} {degree : ℕ}
    (h : Correct (program s) spec budget degree) (ok : plain s) :
    ∃ C : ℕ, (tdWordRAM (operations (program s))).SolvableWithin spec
      (fun x => C * budget x) := lift h (formed ok)

end Engine
