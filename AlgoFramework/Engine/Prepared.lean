import Engine.Service
import Engine.Volume

/-! One provider of the abstract prepared-query interface. -/
namespace Engine
namespace Routing
open Dictionary
variable {K V E Q : Type} [Fintype K] [DecidableEq K]
    {r : Routing K V E} {R : K → V → Prop} {score : V → Nat}

/-- Prices for the observables exposed by the optimizer and its readers. -/
structure Rates where
  queue : Prices := ⟨1,1,1⟩
  probe : Nat := 1
  compare : Nat := 1

namespace Realizes
def prepareWith (h : r.Realizes score R) (store : Store K V) (p : Rates := {}) :
    Prepared R score :=
  let run := r.run score store (.heap _)
  ⟨⟨fun k => Plan.event p.probe ((store.lookup run.state k).map Prod.snd),
    p.queue.work run, p.queue.budget r.volume, (h.heap store).2.work_le _⟩,
    (h.heap store).1⟩

def prepare [Storage K] (h : r.Realizes score R) (p : Rates := {}) : Prepared R score :=
  h.prepareWith indexed p

variable [Fintype Q] [DecidableEq Q] {P : List E → Prop}

def prepareFilter [Storage K] [Storage Q] (h : r.Realizes score R)
    (c : Constraint E Q P) (p : Rates := {}) : Prepared (r.Matching P) score :=
  (((h.track c.start c.update).prepare p).group (accepted c) p.compare).congr
    (r.matching_iff c)

@[simp] theorem filter_setup [Storage K] [Storage Q] (h : r.Realizes score R)
    (c : Constraint E Q P) (p : Rates) :
    (h.prepareFilter c p).build.budget =
      p.queue.budget (r.seeds.length + Fintype.card Q * ∑ k, (r.rules k).length) := by
  rw [← track_volume r c.start c.update]
  rfl

@[simp] theorem filter_read [Storage K] [Storage Q] (h : r.Realizes score R)
    (c : Constraint E Q P) (p : Rates) (k : K) :
    ((h.prepareFilter c p).build.value k).budget =
      c.accept.length * p.probe + (c.accept.length - 1) * p.compare := by
  unfold prepareFilter Prepared.congr
  simp only [Prepared.group_read, accepted, List.length_map, List.map_map]
  change (c.accept.map (fun _ => p.probe)).sum + _ = _
  simp

theorem prepareFilter_eq [Storage K] [Storage Q] (h : r.Realizes score R)
    (c : Constraint E Q P) (p : Rates) :
    (h.prepareFilter c p).answer.get = (h.filter c).get :=
  Prepared.group_answer _ (accepted c) p.compare
end Realizes
end Routing
end Engine
