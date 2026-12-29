import Engine.Listing
import Engine.Deploy
import Engine.ReleaseOrder

/-! Scheduling a history optimization. Keep the mathematical predicates in
the result, including when a finite monitor filters the histories. -/
namespace Engine

namespace Routing
variable {K E V : Type} [Fintype K] [DecidableEq K] {r : Routing K V E}
    {score : V → Nat} {R : K → V → Prop}

/-- A FIFO suffices if the score of a successor does not depend on which
rule was chosen. The payload and the destination may both depend on it. -/
theorem Realizes.fifo_of_uniform (h : r.Realizes score R) (store : Store K V)
    (same : ∀ x ∈ r.seeds, ∀ y ∈ r.seeds, score x.2 = score y.2)
    (uniform : ∀ v e d, score (r.fire v e).2 = score (r.fire v d).2) :
    Optimum R (fun x y => score x ≤ score y) (r.fifoOutput store) := by
  have released {s x z} (hz : z ∈ (r.events.handle store s x).2) :
      ∃ e, r.fire x.2 e = z := by
    unfold Events.handle at hz
    split at hz
    · contradiction
    · obtain ⟨e,_,eq⟩ := List.mem_map.mp hz
      exact ⟨e,eq⟩
  let before (x y : K × V) :=
    score x.2 ≤ score y.2 ∧ ∀ e, score y.2 ≤ score (r.fire x.2 e).2
  have tie {x y : K × V} (eq : score x.2 = score y.2) : before x y :=
    ⟨eq.le, fun e => eq.ge.trans (h.inflationary x.2 e)⟩
  apply h.optimal
  refine r.events.closedWith _ store (.fifo _) ?_ r.fanout (r.ordered score h.inflationary)
  apply Scheduler.fifo_selects _ _ _ before
  · exact List.pairwise_of_forall_mem_list fun x hx y hy =>
      tie (same x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy))
  · intro s x
    apply List.pairwise_of_forall_mem_list
    intro y hy z hz
    obtain ⟨e,rfl⟩ := released (List.mem_reverse.mp hy)
    obtain ⟨d,rfl⟩ := released (List.mem_reverse.mp hz)
    exact tie (uniform x.2 e d)
  · intro s x y hxy z hz
    obtain ⟨e,rfl⟩ := released hz
    exact ⟨hxy.2 e, fun d => (uniform _ e d).le.trans (h.monotone _ _ d hxy.1).2⟩
  · exact fun _ _ _ sorted y hy => (sorted y hy).1

end Routing

namespace Transitions.Listing
variable {K E V Q : Type} [Fintype K] [DecidableEq K]
    {p : Transitions K E} {f : List E → V} {score : V → Nat}
    (l : p.Listing) {a : Accumulator f}

/-- Correctness and queue work refer to the very same run. -/
theorem fifo (h : a.Ordered score) (uniform : ∀ v e d, score (a.update v e) = score (a.update v d))
    (store : Routing.Store K V) :
    Optimum (p.Attains f) (fun x y => score x ≤ score y) ((l.routing a).fifoOutput store) ∧
    let r := l.routing a
    let run := r.fifoRun store
    run.pushes ≤ r.volume ∧ run.pops ≤ r.volume ∧ run.charge ≤ run.pushes := by
  refine ⟨(l.realizes a h).fifo_of_uniform store ?_ uniform, (l.routing a).fifo_work store⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  rfl

/-- Use an existing monitor and an arbitrary store and priority policy.
Grouping and observation laws now apply directly to the original histories. -/
def filterWith [Fintype Q] [DecidableEq Q] {P : List E → Prop}
    (h : a.Ordered score) (c : Constraint E Q P)
    (store : Routing.Store (K × Q) V) (policy : Routing.Policy (K × Q) score) :
    Answer (p.SubjectTo f P) score :=
  ((l.realizes a h).filterWith c store policy).congr (l.matching a P)

end Transitions.Listing
end Engine
