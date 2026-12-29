import Engine.Fifo
import Engine.Materialize

/-! A scheduler may be justified by the producer's local release order.
The ordering proof uses only the batches it can issue. The accounting
argument needs no ordering assumption. -/
namespace Engine
namespace Scheduler
variable {A S : Type}

def fifo (A : Type) : Scheduler A (fun _ => 0) := ⟨Fifo.queue A,Fifo.meter A⟩

/-- For any pair pending in this order, the latter must precede all new
children of the former. Siblings are inserted from right to left. -/
theorem fifo_selects (expand : S → A → S × List A) (init : S) (seed : List A)
    (before : A → A → Prop) (start : seed.reverse.Pairwise before)
    (batch : ∀ s x, (expand s x).2.reverse.Pairwise before)
    (later : ∀ s x y, before x y → ∀ z ∈ (expand s x).2, before y z)
    {safe : S → A → List A → Prop}
    (eligible : ∀ s x rest, (∀ y ∈ rest, before x y) → safe s x rest) :
    (fifo A).Selects expand init seed safe := by
  refine ⟨fun _ q => ((Fifo.queue A).contents q).Pairwise before,?_,?_⟩
  · simpa only [fifo,Fifo.pushAll,(Fifo.queue A).empty_contents,List.nil_append] using start
  · intro s q x rest _ ordered pop
    rw [Fifo.pop pop,List.pairwise_cons] at ordered
    refine ⟨eligible _ _ _ ordered.1,?_⟩
    simp only [fifo,Fifo.pushAll,List.pairwise_append]
    exact ⟨ordered.2,batch _ _,fun y hy z hz =>
      later s x y (ordered.1 _ hy) z (List.mem_reverse.mp hz)⟩

/-- A common monotone release function suffices for best-first processing.
The values being propagated may carry arbitrary additional data. -/
theorem fifo_least {V : Type} [Preorder V] (expand : S → A → S × List A)
    (init : S) (seed : List A) (rank : A → V) (advance : V → V)
    (mono : _root_.Monotone advance) (inc : ∀ v, v ≤ advance v)
    (same : ∀ x ∈ seed, ∀ y ∈ seed, rank x = rank y)
    (release : ∀ s x, ∀ y ∈ (expand s x).2, rank y = advance (rank x)) :
    (fifo A).Selects expand init seed (fun _ x rest => ∀ y ∈ rest, rank x ≤ rank y) := by
  apply fifo_selects expand init seed (fun x y => rank x ≤ rank y ∧ rank y ≤ advance (rank x))
  · apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    rw [same x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)]
    exact ⟨le_rfl,inc _⟩
  · intro s x
    apply List.pairwise_of_forall_mem_list
    intro y hy z hz
    rw [release s x y (List.mem_reverse.mp hy),release s x z (List.mem_reverse.mp hz)]
    exact ⟨le_rfl,inc _⟩
  · intro s x y h z hz
    rw [release s x z hz]
    exact ⟨h.2,mono h.1⟩
  · exact fun _ _ _ h y hy => (h y hy).1

end Scheduler

namespace Routing
variable {K V E : Type} [Fintype K] [DecidableEq K] {r : Routing K V E}
    {score : V → Nat} {R : K → V → Prop}

abbrev fifoRun (r : Routing K V E) (store : Store K V) :=
  r.run (fun _ => 0) store (.fifo _)

abbrev fifoOutput (r : Routing K V E) (store : Store K V) :=
  r.output (fun _ => 0) store (.fifo _)

/-- A resource bound for any finite routing, even without a semantic model. -/
theorem fifo_work (r : Routing K V E) (store : Store K V) :
    let run := r.fifoRun store
    run.pushes ≤ r.volume ∧ run.pops ≤ r.volume ∧ run.charge ≤ run.pushes := by
  let cap := fun k => (r.rules k).length
  have counts := (Scheduler.fifo _).counts (r.events.handle store)
    (Events.potential cap store) (r.events.pays cap store r.fanout)
    r.volume store.empty r.seeds
  change _ ≤ r.events.budget cap ∧ _ ≤ r.events.budget cap ∧ _
  rw [r.events.budget_eq cap store]
  exact ⟨counts.1,counts.2,Fifo.charge _ _ _ _⟩

theorem Realizes.fifo (h : r.Realizes score R) (store : Store K V)
    (advance : Nat → Nat) (mono : _root_.Monotone advance) (inc : ∀ v, v ≤ advance v)
    (same : ∀ x ∈ r.seeds, ∀ y ∈ r.seeds, score x.2 = score y.2)
    (release : ∀ v e, score (r.fire v e).2 = advance (score v)) :
    Optimum R (fun x y => score x ≤ score y) (r.fifoOutput store) := by
  apply h.optimal
  refine r.events.closedWith _ store (.fifo _) ?_ r.fanout (r.ordered score h.inflationary)
  refine Scheduler.fifo_least _ _ _ _ advance mono inc same ?_
  intro s x y hy
  unfold Events.handle at hy
  split at hy
  · contradiction
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
    exact release _ _

end Routing
end Engine
