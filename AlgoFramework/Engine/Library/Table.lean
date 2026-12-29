import Engine.KeyedService
import Engine.BatchDomain
import Engine.Operation

/-! One independently updated copy of a protocol per key. The proof for
a single copy supplies all legal streams and the aggregate work bound. -/
namespace Engine.Protocol
variable {I O V M : Type} [Inhabited V] {f : V × I → V × O} {spec : Protocol I O M}

/-- A stream addresses slots from zero to the input capacity, exclusive. -/
def inRange (n : Nat) (req : Nat × I) := req.1 < n

/-- Each key starts with the same logical state. Legality of a key
depends only on the construction input. -/
theorem Refines.copies (h : (action default f).Refines spec) :
    (Component.keyed id id default f).ProvidesOn
      (fun _ => each (fun _ => spec)) (fun n _ => inRange n)
      (fun n => n + 2) (fun _ _ _ => 1) := by
  obtain ⟨rel, init, call⟩ := h.operation
  have localLaw := Component.keyedWithin (capacity := id) (fallback := default)
    (spec := fun _ (_ : Nat) => spec) (index := id)
    (legal := fun _ _ _ _ => True) (rel := fun _ => rel)
    Function.injective_id (fun _ _ _ => init) (fun _ _ _ => call.on _)
  intro n
  obtain ⟨rep, credit, s, k, one, rest⟩ := localLaw n
  exact ⟨rep, credit, s, k, fun i a m ha hi => one i a m ha ⟨hi, trivial⟩, rest⟩

/-- Process all in-range requests in linear total work, including
initialization. The visible answers describe each key independently. -/
theorem Refines.table (h : (action default f).Refines spec) :
    (Component.keyed id id default f).batch.SolvesOn (Requests.domain inRange 0)
      (fun x => (each (fun _ => spec)).accepts x.val.1)
      (fun x => (x.2 + 2) + 1 * x.1.length + x.1.length + 2) :=
  h.copies.requests inRange 0 (fun _ => 1) (fun _ _ _ hi => ⟨hi, le_rfl⟩)

end Engine.Protocol
