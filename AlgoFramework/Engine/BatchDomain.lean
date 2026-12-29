import Engine.PartialBatch
import Engine.Domain

/-! State the public result of a component on exactly the admitted inputs.
The type of a request stream can express its mathematical validity
conditions independently of how the service stores its data. -/
namespace Engine
variable {P I O M X : Type}

/-- Each request satisfies an input-dependent promise. Dependencies
between requests can instead be expressed through an arbitrary domain. -/
abbrev Requests (valid : P → I → Prop) :=
  { x : List I × P // ∀ i ∈ x.1, valid x.2 i }

/-- The empty stream witnesses that the public input type is inhabited.
The witness is never used by a run on a valid input. -/
noncomputable def Requests.domain (valid : P → I → Prop) (seed : P) :
    Domain (Requests valid) (List I × P) :=
  Domain.subtype _ ⟨([], seed), by simp⟩

namespace Component.ProvidesOn
variable {d : Component P I O} {spec : P → Protocol I O M}
    {legal : P → M → I → Prop} {build : P → Nat} {fee : P → M → I → Nat}

/-- Put the validity proof at the input boundary. The caller's original
mathematical type X and the observable protocol are the public theorem. -/
theorem batchOn (h : d.ProvidesOn spec legal build fee)
    (inputs : Domain X (List I × P)) (cost : List I × P → Nat)
    (admitted : ∀ a, let x := inputs.encode a
      (spec x.2).Allowed (legal x.2) (fee x.2) (spec x.2).initial x.1 (cost x)) :
    d.batch.SolvesOn inputs (fun a => (spec (inputs.encode a).2).accepts (inputs.encode a).1)
      (fun x => build x.2 + cost x + x.1.length + 2) :=
  fun a => h.batch (admitted a)

/-- A local promise on each request suffices when the operation has a
uniform charge. For example, request indices may range over a domain
whose size comes from the construction input. -/
theorem requests (h : d.ProvidesOn spec legal build fee)
    (valid : P → I → Prop) (seed : P) (charge : P → Nat)
    (admit : ∀ x m i, valid x i → legal x m i ∧ fee x m i ≤ charge x) :
    d.batch.SolvesOn (Requests.domain valid seed)
      (fun x => (spec x.val.2).accepts x.val.1)
      (fun x => build x.2 + charge x.2 * x.1.length + x.1.length + 2) := by
  refine h.batchOn (Requests.domain valid seed) (fun x => charge x.2 * x.1.length) ?_
  intro x
  exact Protocol.Allowed.uniform (fun _ => True) (charge x.val.2) trivial
    (fun m i _ hi => admit x.val.2 m i (x.property i hi))
    (fun _ _ _ _ _ _ _ => trivial)

end Component.ProvidesOn
end Engine
