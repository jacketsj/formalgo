import Engine.Histories
import Engine.Constrained

/-! Enumerate the moves of a mathematical transition relation. One proof
identifies all the resulting traces, independently of how they are scored,
pruned, constrained, or scheduled. -/
namespace Engine.Transitions
variable {K E V : Type}

/-- A finite list at each state suffices. Repetitions are permitted. A label
may include its target when one action has several possible outcomes. -/
structure Listing (p : Transitions K E) where
  starts : List K
  moves : K → List E
  dest : E → K
  initial : ∀ k, k ∈ starts ↔ p.initial k
  allows : ∀ k e j, e ∈ moves k ∧ dest e = j ↔ p.allows k e j

/-- When the problem already gives lists, no representation lemma is needed. -/
def fromLists (root : K) (moves : K → List E) (dest : E → K) : Transitions K E :=
  ⟨(· = root), fun i e j => e ∈ moves i ∧ dest e = j⟩

def single (root : K) (moves : K → List E) (dest : E → K) :
    Listing (fromLists root moves dest) :=
  ⟨[root], moves, dest, fun _ => List.mem_singleton, fun _ _ _ => Iff.rfl⟩

namespace Listing
variable {p : Transitions K E} {f : List E → V} (l : p.Listing) (a : Accumulator f)

def routing : Routing K V E where
  seeds := l.starts.map (fun k => (k, f []))
  rules := l.moves
  fire v e := (l.dest e, a.update v e)

/-- This identity needs no order, finiteness of the state space or scheduler. -/
theorem trace {k v xs} :
    (l.routing a).Trace k v xs ↔ p.Trace k xs ∧ f xs = v := by
  constructor
  · intro h
    induction h with
    | seed hs =>
      obtain ⟨i,hi,e⟩ := List.mem_map.mp hs
      cases e
      exact ⟨.start ((l.initial _).mp hi),rfl⟩
    | @step k v xs e _ he ih =>
      obtain ⟨hx,rfl⟩ := ih
      exact ⟨hx.step ((l.allows _ _ _).mp ⟨he,rfl⟩), (a.append xs e).symm⟩
  · rintro ⟨h,rfl⟩
    induction h with
    | start hi =>
      exact .seed (List.mem_map.mpr ⟨_,(l.initial _).mpr hi,rfl⟩)
    | @step k j xs e _ he ih =>
      obtain ⟨hm,rfl⟩ := (l.allows _ _ _).mpr he
      rw [← a.append]
      exact .step ih hm

theorem matching (P : List E → Prop) (k : K) (v : V) :
    (l.routing a).Matching P k v ↔ p.SubjectTo f P k v := by
  simp only [Routing.Matching, SubjectTo, l.trace a, and_assoc]

/-- The only extra assumption needed by the existing ordered worklist layer. -/
theorem realizes {score : V → Nat} (h : a.Ordered score) :
    (l.routing a).Realizes score (p.Attains f) where
  monotone := fun x y e hxy => ⟨rfl, h.mono x y e hxy⟩
  inflationary := h.grows
  model k v := by
    rw [Routing.generated_iff_trace]
    exact exists_congr fun _ => l.trace a

end Listing
end Engine.Transitions
