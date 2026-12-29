import Staging.Source
import Staging.Composition
import Staging.Bridge
import CompilerLab.Lower

/-!
# Closing an open program with a verified implementation

LLM-generated; not checked by a human.

The pass and source program are fixed. The relation, resource bounds and proof
may depend on the input. Only the target theorem asks for physical codecs.
-/

namespace Staging
open Formalgo Formalgo.Lib.IR
open CompilerLab.Word (operations supports)

variable {O G S Input Output : Type} [Code Input ℕ] [Code Output ℕ]

/-- A complete client proof connects the external input to a source run and
specifies the extraction of an answer from any related final state. -/
def Client (A : Model O G S) (body : Program O G) (spec : IOSpec Input Output)
    (R : Input → S → State → Nat → Prop) (k : Nat) (T : Input → Nat) : Prop :=
  ∀ x, ∃ s u n c,
    R x s ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ c ∧
    Run A body s u n ∧ k * n + c ≤ T x ∧
    (∀ v d, R x u v d → ∃ y, v.inStream = [] ∧
      v.outStream = Code.encode (Value := ℕ) y ∧ spec.valid x y)

/-- Initialization and decoding belong to the adapter. The source proof is unchanged
when a new implementation carries a different number of initial credits. -/
theorem adapt {A : Model O G S} {body : Program O G} {init : Input → S}
    {observe : S → Output → Prop} {spec : IOSpec Input Output}
    {work : Input → Nat} (source : Solves A body init observe spec.valid work)
    (R : Input → S → State → Nat → Prop) (k : Nat) (setup : Input → Nat)
    (start : ∀ x, R x (init x) ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ (setup x))
    (finish : ∀ x u y v d, observe u y → R x u v d →
      v.inStream = [] ∧ v.outStream = Code.encode (Value := ℕ) y) :
    Client A body spec R k (fun x => k * work x + setup x) := by
  intro x
  obtain ⟨u, n, y, hr, hn, ho, hv⟩ := source x
  refine ⟨_, u, n, _, start x, hr, Nat.add_le_add_right (Nat.mul_le_mul_left k hn) _, ?_⟩
  intro v d hd
  have h := finish x u y v d ho hd
  exact ⟨y, h.1, h.2, hv⟩

theorem realizes {A : Model O G S} {body : Program O G}
    {spec : IOSpec Input Output} {R : Input → S → State → Nat → Prop}
    {k : Nat} {W T : Input → Nat} {ps : List Proc} {p : Pass O G Stmt Expr}
    (client : Client A body spec R k T)
    (provider : ∀ x, Valid A (ir ps (W x)) p (R x) k) :
    AlgoIR.Realizes (assemble ps (p.lower body)) spec W T := by
  intro x
  obtain ⟨_, _, _, _, hs, hr, hc, finish⟩ := client x
  obtain ⟨v, d, m, hv, ht, hcost⟩ := (provider x).run hr hs
  obtain ⟨y, hi, ho, hy⟩ := finish v d ht
  exact ⟨y, v, m, exec_emit hv, by omega, hi, ho, hy⟩

def requiredOps (a : Prog) := operations (compileNat (compileBlock a))

/-- The local contracts imply a single word RAM implementation on all inputs. -/
theorem compile [∀ w, Code Input (BitVec w)] [∀ w, Code Output (BitVec w)]
    [WordCodeCompat Input] [WordCodeCompat Output]
    {A : Model O G S} {body : Program O G}
    {spec : IOSpec Input Output} {R : Input → S → State → Nat → Prop}
    {k : Nat} {W T : Input → Nat} {ps : List Proc} {p : Pass O G Stmt Expr}
    (client : Client A body spec R k T)
    (provider : ∀ x, Valid A (ir ps (W x)) p (R x) k)
    (hwf : (assemble ps (p.lower body)).wf)
    (hW : ∀ x, 1 ≤ W x)
    (hp : ∃ C d : ℕ, ∀ x, W x + T x ≤ C * (inputMetric x + 2) ^ d) :
    ∃ C : ℕ, (tdWordRAM (requiredOps (assemble ps (p.lower body)))).SolvableWithin
      spec (fun x => C * T x) :=
  AlgoIR.solvableWithin_of_supported _ _ (supports _) hwf spec W T hW hp
    (realizes client provider) T (fun _ => le_rfl)

end Staging
