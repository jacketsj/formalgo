import Mathlib.Data.Fintype.Prod
import Engine.Materialize
import Engine.Constrained

namespace Engine.Routing
variable {K V E Q : Type} [Fintype K] [DecidableEq K] [Fintype Q] [DecidableEq Q]
  {P : List E → Prop} (r : Routing K V E) (score : V → Nat)
  (c : Constraint E Q P) (store : Store (K × Q) V) (policy : Policy (K × Q) score)

/-- The stored dictionary and the work measurements come from the same pass.
Use a let-binding for this result when issuing many queries. -/
structure Index (K V S : Type) where
  measured : Priority.Worklist.Run S
  read : S → K → Option V

def Index.get {S : Type} (t : Index K V S) : K → Option V := t.read t.measured.state

def query : Index K V store.State :=
  ⟨(r.track c.start c.update).run score store policy, fun s =>
    Optimum.group score (accepted c) (fun j => (store.lookup s j).map Prod.snd)⟩

variable {r score} {R : K → V → Prop}

theorem Realizes.query (h : r.Realizes score R) :
    Optimum (r.Matching P) (fun x y => score x ≤ score y)
      (r.query score c store policy).get :=
  (((h.track c.start c.update).correct store policy).grouped (accepted c)).congr
    (r.matching_iff c)

theorem Realizes.queryHeap (h : r.Realizes score R) :
    let table := r.query score c store (.heap _)
    Optimum (r.Matching P) (fun x y => score x ≤ score y) table.get ∧
      (r.track c.start c.update).Measured store table.measured :=
  ⟨h.query c store _,((h.track c.start c.update).heap store).2⟩

end Engine.Routing
