import Engine.Method

/-! Two common mathematical interfaces. The caller chooses the promise,
including the acceptable error, without fixing an ordered scalar type. -/
namespace Engine

/-- Both conclusions may be true inside an approximation gap. -/
inductive Verdict (yes no : Prop) where
  | accept (proof : yes)
  | reject (proof : no)

/-- Return a feasible candidate dominating every competitor, or exclude
feasibility. The comparison can include query-dependent additive or relative
error. No transitivity or uniqueness is necessary. -/
inductive Candidate {V : Type} (feasible : V → Prop) (dominates : V → V → Prop) where
  | found (v : V) (valid : feasible v) (best : ∀ w, feasible w → dominates v w)
  | absent (empty : ¬ ∃ v, feasible v)

variable {Q V : Type}
abbrev Search (F : Q → V → Prop) (D : Q → V → V → Prop) :=
  fun q => Candidate (F q) (D q)

abbrev Gap (F accept require : Q → V → Prop) :=
  fun q => Verdict (∃ v, F q v ∧ accept q v) (¬ ∃ v, F q v ∧ require q v)

namespace Candidate
variable {F : Q → V → Prop} {D : Q → V → V → Prop}

/-- Strengthening a guarantee is a local obligation for the replacement. -/
def weaken {D' : Q → V → V → Prop}
    (imp : ∀ q v w, F q v → F q w → D q v w → D' q v w) :
    Method.Reduction (Search F D') (Search F D) := fun q => do
  match ← Method.ask q with
  | .absent h => return .absent h
  | .found v hv best => return .found v hv fun w hw => imp q v w hv hw (best w hw)

/-- Only the provider decides acceptance. Rejecting rules out a possibly
stricter criterion, so an approximate optimizer can implement a gap test. -/
def classify (accept require : Q → V → Prop) [∀ q v, Decidable (accept q v)]
    (transfer : ∀ q v w, F q v → F q w → D q v w → require q w → accept q v) :
    ∀ q, Search F D q → Gap F accept require q := fun q reply =>
  match reply with
  | .absent h => .reject fun ⟨v,hv,_⟩ => h ⟨v,hv⟩
  | .found v hv best =>
    if yes : accept q v then .accept ⟨v,hv,yes⟩
    else .reject fun ⟨w,hw,ok⟩ => yes (transfer q v w hv hw (best w hw) ok)

def decideGap (accept require : Q → V → Prop) [∀ q v, Decidable (accept q v)]
    (transfer : ∀ q v w, F q v → F q w → D q v w → require q w → accept q v) :
    Method.Reduction (Gap F accept require) (Search F D) :=
  fun q => classify accept require transfer q <$> Method.ask q

end Candidate
end Engine
