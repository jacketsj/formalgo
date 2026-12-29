import MachineKit.PrependBatch
import Engine.ObserveRange

/-! Plans for reductions whose caller retains the input collection. -/

namespace MachineKit.Control.Quote.Observation
open Engine Engine.Algorithm
variable {X A S : Type} [Inhabited A]

/-- Retain a list as a read-only argument of a reduction. The index
calculation works in either direction without copying or reversing the list. -/
private def observed (view : IndexView (List A) A) (values : X → List A)
    (step : X → S → A → S) (seed : X → S) :
    Algorithm (fun x => (x, (view.items (values x)).foldl (step x) (seed x))) :=
  (observeRangeAction (fun x => view.length (values x))
    (fun x s i => step x s (view.get (values x) i)) seed).congr (fun _ => by
      simp only [IndexView.items, List.foldl_map])

def observeList (values : X → List A) (step : X → S → A → S) (seed : X → S) :
    Algorithm (fun x => (x, (values x).foldl (step x) (seed x))) :=
  (observed .ofList values step seed).congr (fun _ => by rw [IndexView.items_ofList])

def observeReverse (values : X → List A) (step : X → S → A → S) (seed : X → S) :
    Algorithm (fun x => (x, (values x).reverse.foldl (step x) (seed x))) :=
  (observed (.reverse .ofList) values step seed).congr
    (fun _ => by rw [IndexView.reverse_items, IndexView.items_ofList])

end MachineKit.Control.Quote.Observation
