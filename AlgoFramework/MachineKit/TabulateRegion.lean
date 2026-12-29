import Engine.KernelDeterminacy
import Engine.Tabulate
import MachineKit.QuoteInvariantProgram
import MachineKit.RowChanges
import MachineKit.MobileOutput

/-! A reusable explicit live invariant for independently
computed indexed rows. The immutable caller array keeps
its original cap; each row is replaced by one bounded local
computation. The live envelope is therefore polynomial in
input size and completed iterations. -/
namespace MachineKit.Control.IndexedTabulation
open Engine Engine.Kernel Layout

variable {X R : Type} [Inhabited R]
variable (entry : X → ℕ → R) (inner : Algorithm (fun z : X × ℕ => entry z.1 z.2))

abbrev State (X R : Type) := (X × List R) × ℕ

def localStep : Algorithm (fun z : X × List R × ℕ => z.2.1.set z.2.2 (entry z.1 z.2.2)) :=
  ((inner.first (List R × ℕ)).prepare (fun z : X × List R × ℕ =>
    ((z.1,z.2.2),z.2.1,z.2.2))).map (fun z => z.2.1.set z.2.2 z.1)
def body : Algorithm (fun z : State X R => ((z.1.1,z.1.2.set z.2 (entry z.1.1 z.2)),z.2+1)) :=
  (((localStep entry inner).first (X × ℕ)).prepare (fun z : State X R =>
    ((z.1.1,z.1.2,z.2),z.1.1,z.2))).map (fun z => ((z.2.1,z.1),z.2.2+1))

-- Sketch: The local callback, two projections and row update
-- are deterministic components, hence every observed body run
-- has the asserted single-index update.
theorem body_det (h : Determinate inner.kernel) : Determinate (body entry inner).kernel := by
  exact Determinate.thenDo (Determinate.thenDo (Determinate.act _)
    (Determinate.first (Determinate.thenDo (Determinate.thenDo (Determinate.act _)
      (Determinate.first h _)) (Determinate.act _)) _)) (Determinate.act _)

variable [Layout X] [Layout R] [Layout (List R)] [RowForm R]

/-- Explicit bound for the live tabulation, using the
independently certified cap of a local entry computation. -/
def bound (h : Determinate inner.kernel) (hb : OutputBound (fun z : X × ℕ => entry z.1 z.2)) :
    IterationBound (body entry inner).kernel where
  cap := (Envelope.linear 1).thenDo hb.cap
  inv m k z := SizeOK m z.1.1 ∧ SizeOK (m+k) z.2 ∧ SizeOK (hb.cap.eval (m+k) k) z.1.2
  start := by
    intro m z hz
    obtain ⟨h₁,h₂⟩ := SizeOK.pair_iff.mp hz
    obtain ⟨hx,hr⟩ := SizeOK.pair_iff.mp h₁
    exact ⟨hx,by simpa using h₂,hr.widen (by simpa using hb.cap.covers m 0)⟩
  step := by
    intro m k z y j hstate hrun
    have he := Determinate.value _ (body_det entry inner h) hrun
    rw [he]
    obtain ⟨hx,hi,hr⟩ := hstate
    have hinput : SizeOK (m+k) (z.1.1,z.2) := SizeOK.pair_iff.mpr
      ⟨hx.widen (by omega),hi⟩
    have hentry := (hb.size hinput).widen (hb.cap.mono (by omega : m+k≤m+(k+1)) (Nat.zero_le (k+1)))
    have hrows := hr.widen (hb.cap.mono (by omega : m+k≤m+(k+1)) (by omega : k≤k+1))
    refine ⟨hx,SizeOK.nat_iff.mpr ?_,SizeOK.rowSet hrows hentry⟩
    have hi' := SizeOK.nat_iff.mp hi
    omega
  fits := by
    intro m k z _ hz
    obtain ⟨hx,hi,hr⟩ := hz
    change SizeOK (hb.cap.eval (m+1*k) k) z
    rw [Nat.one_mul]
    have hC := hb.cap.covers (m+k) k
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
      ⟨hx.widen (Nat.le_trans (by omega) hC),hr⟩,hi.widen hC⟩

/-- The original actual appendEntries traversal receives the
explicit bound without a new arithmetic or allocation operation. -/
def tree (len : X → ℕ) (h : Determinate inner.kernel)
    (hb : OutputBound (fun z : X × ℕ => entry z.1 z.2))
    (localTree : InvariantProgram inner.kernel) :
    InvariantProgram (Algorithm.appendEntries len entry inner).kernel :=
  let stepTree : InvariantProgram (localStep entry inner).kernel :=
    .thenDo (.thenDo (.infer _) (localTree.first (List R × ℕ))) (.infer _)
  let bodyTree : InvariantProgram (body entry inner).kernel :=
    .thenDo (.thenDo (.infer _) (stepTree.first (X × ℕ))) (.infer _)
  .thenDo (.infer _) (.thenDo (.infer _) (.thenDo (.loop _ (bound entry inner h hb) bodyTree) (.infer _)))

end MachineKit.Control.IndexedTabulation
