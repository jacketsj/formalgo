import Engine.Query
import Engine.Storage
import Engine.Summary
import Engine.Answer

/-! Default backend for finite routing. Other backends can expose the
same Answer interface by constructing it from their own correctness result. -/
namespace Engine.Routing
open Dictionary
variable {K V E Q : Type} [Fintype K] [DecidableEq K]
    {r : Routing K V E} {R : K → V → Prop} {score : V → Nat}

namespace Realizes
def usingComponents (h : r.Realizes score R) (store : Store K V)
    (policy : Policy K score) : Answer R score :=
  let result := r.run score store policy
  ⟨fun k => (store.lookup result.state k).map Prod.snd, h.correct store policy⟩

def solve [Storage K] (h : r.Realizes score R) : Answer R score :=
  h.usingComponents indexed (.heap _)

theorem solve_spec [Storage K] (h : r.Realizes score R) :
    Optimum R (fun x y => score x ≤ score y) h.solve.get ∧
      r.Measured indexed (r.run score indexed (.heap _)) :=
  h.heap indexed

variable [Fintype Q] [DecidableEq Q] {P : List E → Prop}

def filterWith (h : r.Realizes score R) (c : Constraint E Q P)
    (store : Store (K × Q) V) (policy : Policy (K × Q) score) :
    Answer (r.Matching P) score :=
  let result := r.query score c store policy
  ⟨result.get,h.query c store policy⟩

def filter [Storage K] [Storage Q] (h : r.Realizes score R) (c : Constraint E Q P) :
    Answer (r.Matching P) score :=
  h.filterWith c indexed (.heap _)

theorem filter_spec [Storage K] [Storage Q] (h : r.Realizes score R) (c : Constraint E Q P) :
    Optimum (r.Matching P) (fun x y => score x ≤ score y) (h.filter c).get ∧
      (r.track c.start c.update).Measured indexed (r.query score c indexed (.heap _)).measured :=
  h.queryHeap c indexed

end Realizes
end Engine.Routing
