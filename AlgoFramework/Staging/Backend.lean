import Staging.Compile

/-!
# Packaging reusable backend obligations

LLM-generated; not checked by a human.

An implementation supplies local simulations and the external representation.
A particular algorithm supplies source correctness, work and linking checks.
-/

namespace Staging

open Formalgo Formalgo.Lib.IR

variable {O G S I Y : Type} [Code I ℕ] [Code Y ℕ]

/-- The provider never assumes that the whole algorithm is correct. -/
structure Backend (A : Model O G S) (init : I → S) (observe : S → Y → Prop) where
  pass : Pass O G Stmt Expr
  ps : List Proc
  relation : I → S → State → Nat → Prop
  scale : Nat
  setup : I → Nat
  cap : I → Nat
  positive : ∀ x, 1 ≤ cap x
  valid : ∀ x, Valid A (ir ps (cap x)) pass (relation x) scale
  start : ∀ x, relation x (init x) ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ (setup x)
  finish : ∀ x u y v d, observe u y → relation x u v d →
    v.inStream = [] ∧ v.outStream = Code.encode (Value := ℕ) y

variable {A : Model O G S} {init : I → S} {observe : S → Y → Prop}
  (b : Backend A init observe)

def Backend.program (a : Program O G) := assemble b.ps (b.pass.lower a)

def Backend.budget (work : I → Nat) (x : I) := b.scale * work x + b.setup x

/-- All algorithm-independent simulation obligations reside in the backend. -/
theorem Backend.link [∀ w, Code I (BitVec w)] [∀ w, Code Y (BitVec w)]
    [WordCodeCompat I] [WordCodeCompat Y]
    {a : Program O G} {spec : IOSpec I Y} {work : I → Nat}
    (source : Solves A a init observe spec.valid work)
    (wf : (b.program a).wf)
    (poly : ∃ C d : ℕ, ∀ x, b.cap x + b.budget work x ≤ C * (inputMetric x + 2) ^ d) :
    ∃ C : ℕ, (tdWordRAM (requiredOps (b.program a))).SolvableWithin spec
      (fun x => C * b.budget work x) :=
  compile (adapt source b.relation b.scale b.setup b.start b.finish) b.valid wf b.positive poly

end Staging
