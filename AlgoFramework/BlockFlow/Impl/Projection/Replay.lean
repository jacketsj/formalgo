import BlockFlow.Spec.EvalGather

/-!
# Opaque scalar implementation of sparse projection replay

LRW Appendix A, D12. The history contains only endpoints and opaque
weights. Each matching is processed in one left fold. A separate
accumulator receives both updates for each record, while quotients
read the old vector throughout the matching.
-/

namespace BlockFlow.Impl.Projection

open Engine BlockFlow.Spec

variable {V : Type} {n : ℕ}

/-- An oriented presentation of one undirected matching record. -/
structure Edge (V : Type) (n : ℕ) where
  tail : Fin n
  head : Fin n
  amount : V

/-- Evaluate the two endpoint contributions. The current head entry
is read after writing the tail, including when both endpoints coincide. -/
def step (d z : Fin n → V) (acc : Vector V n) (e : Edge V n) :
    Method (OpRet V) (Vector V n) := do
  let two ← Method.ask (R := OpRet V) (.const 2)
  let w ← Method.ask (R := OpRet V) (.div e.amount two)
  let b ← Method.ask (R := OpRet V) (.div (z e.head) (d e.head))
  let a ← Method.ask (R := OpRet V) (.div (z e.tail) (d e.tail))
  let g ← Method.ask (R := OpRet V) (.sub b a)
  let δ ← Method.ask (R := OpRet V) (.mul w g)
  let y ← Method.ask (R := OpRet V) (.add acc[e.tail.val] δ)
  let next := acc.set e.tail.val y
  let x ← Method.ask (R := OpRet V) (.sub next[e.head.val] δ)
  pure (next.set e.head.val x)

/-- Copy the old vector once, then process a single matching. -/
def update (d z : Fin n → V) (es : List (Edge V n)) :
    Method (OpRet V) (Fin n → V) := do
  let v ← es.foldlM (step d z) (Vector.ofFn z)
  pure (Method.readVector v)

/-- Start from the signed diagonal of the flow matrix. -/
def start (d : Fin n → V) (σ : Fin n → Bool) (i : Fin n) : Method (OpRet V) V := do
  let s ← Method.ask (R := OpRet V) (.const (if σ i then 1 else -1))
  Method.ask (R := OpRet V) (.mul (d i) s)

/-- Replay in chronological order, followed by vertex normalization. -/
def replay [Inhabited V] (d : Fin n → V) (history : List (List (Edge V n)))
    (σ : Fin n → Bool) : Method (OpRet V) (Fin n → V) := do
  let init ← Method.gather (start d σ)
  let z ← history.foldlM (update d) init
  Method.gather (fun i => Method.ask (R := OpRet V) (.div (z i) (d i)))

end BlockFlow.Impl.Projection
