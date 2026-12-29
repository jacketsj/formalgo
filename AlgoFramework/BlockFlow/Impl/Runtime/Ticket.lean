import BlockFlow.Impl.Runtime.Refine
import BlockFlow.Impl.Stage.Change

/-!
# Prepared data passed to one numerical solve

The payload carries cut positions, numerical parameters, operation
counts and trial draws. Arrays and the current point come from the
caller. The vertex dimension check makes dispatch total.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {N p q : ℕ}

variable {n m J K : ℕ}

/-- Common layout and scalar data. -/
structure Context (V : Type) (n m J K : ℕ) where
  base : Layout.Base V n m J K
  index : Layout.Index n m J K

/-- A per-call payload with dynamic dimensions. -/
structure Ticket (V : Type) where
  vertices : ℕ
  count : ℕ
  rows : Vector (List (Fin vertices)) count
  alpha : V
  h : V
  mu : V
  eta : V
  rate : V
  cutoff : V
  D : ℕ
  up : ℕ
  down : ℕ
  bis : ℕ
  it : ℕ
  draws : List (Fin it → Fin D × Fin D)

/-- Build a frame using the supplied cut records and execute the
numerical retry loop. Reject incompatible input dimensions. -/
def dispatch (b : Context V n m J K) (f : Stage.Frame V n m J) (a : Ticket V) :
    Method (OpRet V) (Option (IpmPoint V n m J)) :=
  if hv : a.vertices = n + m then
    let rows : Vector (List (Fin (n + m))) a.count := hv ▸ a.rows
    let x := Layout.fill b.base b.index f.params f.point rows a.alpha a.h a.mu
    refineM x a.eta a.rate a.cutoff a.D a.up a.down a.bis a.it a.draws
  else pure none

end BlockFlow.Impl.Runtime
