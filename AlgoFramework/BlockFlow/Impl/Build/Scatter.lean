import BlockFlow.Impl.Build.Cross
import BlockFlow.Impl.Build.Width

/-!
# Second cut pass on a marked row

Inserting both halves into the open tables preserves their order.
The midpoint test and original endpoint tests read the same bits as
the width pass. They need no per-incidence search through the cut.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

def scatterInc (k : Fin L) (mark : Fin (n + m) → Bool) (negW : V) (v : Fin n)
    (s : Entries V m J L K) (es : List (Fin m)) : Method (OpRet V) (Entries V m J L K) :=
  match es with
  | [] => pure s
  | e :: rest => do
    let outside := !(mark (l3a_midIdx e))
    let a ← l3a_cond (decide (x.tail e = v) && outside) (crossFlow x k negW s e) s
    let b ← l3a_cond (decide (x.head e = v) && outside) (crossSlack x k negW a e) a
    scatterInc k mark negW v b rest

-- Sketch: The same two tests select the same ordered insertions.
-- Keep only the physical pair of open tables across the recursion.
theorem scatterInc_eq (k : Fin L) (W negW : V) (v : Fin n)
    (s : Entries V m J L K) (es : List (Fin m)) :
    Method.Exposes Tables.view (scatterInc x k (member x k) negW v s es)
      (l3a_cutIncPass2 x k W negW v s.view.1 s.view.2 es) := by
  induction es generalizing s with
  | nil => exact Method.Exposes.ret rfl
  | cons e es ih =>
    rw [scatterInc, l3a_cutIncPass2]
    refine Method.Exposes.bind (conditional _ s (crossFlow_eq x k negW s e)) ?_
    intro a
    exact Method.Exposes.bind (conditional _ a (crossSlack_eq x k negW a e)) ih

def scatter (k : Fin L) (mark : Fin (n + m) → Bool) (W negW : V)
    (s : Entries V m J L K) (us : List (Fin (n + m))) :
    Method (OpRet V) (Entries V m J L K) :=
  match us with
  | [] => pure s
  | u :: rest =>
    match finSumFinEquiv.symm u with
    | .inl v => do
      let a ← scatterInc x k mark negW v s (x.inc v)
      scatter k mark W negW a rest
    | .inr e => do
      let a ← l3a_cond (!(mark (l3a_origIdx (x.tail e)))) (crossFlow x k W s e) s
      let b ← l3a_cond (!(mark (l3a_origIdx (x.head e)))) (crossSlack x k W a e) a
      scatter k mark W negW b rest

-- Sketch: Original vertices defer to the incidence pass. A midpoint
-- may activate both updates, preserving the flow-before-slack order.
theorem scatter_eq (k : Fin L) (W negW : V)
    (s : Entries V m J L K) (us : List (Fin (n + m))) :
    Method.Exposes Tables.view (scatter x k (member x k) W negW s us)
      (l3a_cutScan2 x k W negW s.view.1 s.view.2 us) := by
  induction us generalizing s with
  | nil => exact Method.Exposes.ret rfl
  | cons u us ih =>
    rw [scatter, l3a_cutScan2]
    cases finSumFinEquiv.symm u with
    | inl v => exact (scatterInc_eq x k W negW v s (x.inc v)).bind ih
    | inr e =>
      refine Method.Exposes.bind (conditional _ s (crossFlow_eq x k W s e)) ?_
      intro a
      exact Method.Exposes.bind (conditional _ a (crossSlack_eq x k W a e)) ih

end BlockFlow.Impl.Build
