import Engine.Provider
import Engine.Replies
import Engine.Service

/-! Adapters use the mathematical contracts of the services. No particular
optimizer, representation of a table, or choice of witness is required. -/
namespace Engine
variable {K V A B : Type} {F : K → V → Prop} {score : V → Nat}

private def Candidate.ofOption {P : V → Prop} {D : V → V → Prop} (x : Option V)
    (h : match x with
      | none => ¬ ∃ v, P v
      | some v => P v ∧ ∀ w, P w → D v w) : Candidate P D :=
  match x with
  | none => .absent h
  | some v => .found v h.1 h.2

def Answer.reply (a : Answer F score) (k : K) :
    Candidate (F k) (fun v w => score v ≤ score w) :=
  Candidate.ofOption (a.get k) (a.correct k)

/-- Mapping the reply changes no query charge and preserves sharing. -/
def Prepared.index (d : Prepared F score) :
    Plan (∀ k, Plan (Candidate (F k) (fun v w => score v ≤ score w))) :=
  let t := d.build
  let read (k : K) : Plan (Candidate (F k) (fun v w => score v ≤ score w)) :=
    let lookup := t.value k
    ⟨Candidate.ofOption lookup.value (d.correct k), lookup.spent, lookup.budget, lookup.bound⟩
  ⟨read,t.spent,t.budget,t.bound⟩

def Prepared.provider (d : Prepared F score) := Provider.shared d.index
def Prepared.pricing (d : Prepared F score) : d.provider.Pricing := Provider.sharedPricing d.index

@[simp] theorem Prepared.fee (d : Prepared F score) (k : K) :
    d.pricing.fee k = (d.build.value k).budget := rfl

@[simp] theorem Prepared.setup (d : Prepared F score) :
    d.provider.setup.budget = d.build.budget := rfl

def Tests.reply {P : A → B → Prop} (t : Tests P) (k : A × B) :
    Verdict (P k.1 k.2) (¬ P k.1 k.2) :=
  if h : t.check k.1 k.2 then .accept ((t.correct _ _).mp h)
  else .reject fun proof => h ((t.correct _ _).mpr proof)

def Plan.decisions {P : A → B → Prop} (t : Plan (Tests P)) (read : Nat := 2) :
    Plan (∀ k : A × B, Plan (Verdict (P k.1 k.2) (¬ P k.1 k.2))) :=
  t.map fun table k => Plan.event read (table.reply k)

namespace Candidate
variable {D : K → V → V → Prop}

theorem gap_cost (accept require : K → V → Prop) [∀ q v, Decidable (accept q v)]
    (transfer : ∀ q v w, F q v → F q w → D q v w → require q w → accept q v)
    (fee : K → Nat) (k : K) :
    (decideGap accept require transfer k).Within fee (fee k) :=
  (Method.within_ask k fee).map _

end Candidate
end Engine
