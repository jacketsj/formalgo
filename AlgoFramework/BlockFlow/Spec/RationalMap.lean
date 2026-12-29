import BlockFlow.Spec.RationalLink

/-!
# Deterministic images of rational methods

A functional specialization of the rational simulation relation.
The continuation sees a single finite value and its image, so nested
binds need no chains of auxiliary equality hypotheses.
-/

namespace BlockFlow.Spec

open Engine

variable {A B C D : Type}

def Mapped (φ : A → B) (p : Method (OpRet ℚ) A) (q : Method (OpRet ℝ) B) : Prop :=
  RatLink (fun a b => φ a = b) p q

namespace Mapped

variable {φ : A → B} {ψ : C → D}

theorem pure (a : A) : Mapped φ (Pure.pure a) (Pure.pure (φ a)) :=
  RatLink.pure rfl

theorem bind {p : Method (OpRet ℚ) A} {q : Method (OpRet ℝ) B}
    (h : Mapped φ p q) {f : A → Method (OpRet ℚ) C} {g : B → Method (OpRet ℝ) D}
    (k : ∀ a, Mapped ψ (f a) (g (φ a))) : Mapped ψ (p >>= f) (q >>= g) :=
  RatLink.bind h (by intro a b e; subst b; exact k a)

theorem changeMap {p : Method (OpRet ℚ) A} {q : Method (OpRet ℝ) B}
    (h : Mapped φ p q) {φ' : A → B} (e : ∀ a, φ a = φ' a) : Mapped φ' p q := by
  rwa [← funext e]

end Mapped

/-- Postcompose every table cell without changing any keys. -/
def tableMap {ι : Type} (φ : A → B) (x : ι → A) : ι → B := fun i => φ (x i)

theorem tableMap_update {ι : Type} [DecidableEq ι] (φ : A → B)
    (x : ι → A) (i : ι) (a : A) :
    tableMap φ (Function.update x i a) = Function.update (tableMap φ x) i (φ a) := by
  funext j
  by_cases h : j = i <;> simp [tableMap, h]

end BlockFlow.Spec
