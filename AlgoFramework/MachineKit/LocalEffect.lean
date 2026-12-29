import MachineKit.SliceIncrement
import Engine.Allocate

/-! A local array may be projected away at the end of a run without
increasing its charged work or the cap on its retained values. -/

namespace MachineKit.Control

open Engine

variable {A B : Type} [Layout A] [Layout B] {keep live : A → A}
  {len init : A → Nat} {body : Kernel (A × List Nat) (B × List Nat)}

omit [Layout A] [Layout B] in
private theorem localRun {x : A} {y : B} {k : Nat}
    (h : (Kernel.localArray len init body).run x y k) :
    ∃ extra, ((Kernel.allocate len init).thenDo body).run x (y, extra) k := by
  obtain ⟨extra, j, hr, rfl⟩ := h
  exact ⟨extra, (x, List.replicate (len x) (init x)), len x + 1, j,
    Kernel.allocate_correct len init x, hr, rfl⟩

/-- Forgetting private array storage preserves the protected public bound. -/
theorem Preserves.localArray (out : B → B) (drop : List Nat → List Nat)
    (h : Preserves keep (fun y => (out y.1, drop y.2))
      ((Kernel.allocate len init).thenDo body)) :
    Preserves keep out (Kernel.localArray len init body) := by
  intro m x y k hm hs hr
  obtain ⟨extra, hq⟩ := localRun hr
  exact (SizeOK.pair_iff.mp (h hm hs hq)).1

/-- The full state and selected output retain their bounds after a private
array is released, at the same work index. -/
def Flow.localArray (out : B → B) (drop : List Nat → List Nat)
    (h : Flow keep (fun y => (out y.1, drop y.2))
      ((Kernel.allocate len init).thenDo body)) :
    Flow keep out (Kernel.localArray len init body) where
  cap := h.cap
  sound := by
    intro m n x y k hm hmn hs hk hr
    obtain ⟨extra, hq⟩ := localRun hr
    obtain ⟨hsize, hout⟩ := h.sound hm hmn hs hk hq
    exact ⟨(SizeOK.pair_iff.mp hsize).1, (SizeOK.pair_iff.mp hout).1⟩

/-- A selected live slice retains its additive allowance when the private
array is released. -/
def SliceIncrement.localArray (out : B → B) (drop : List Nat → List Nat)
    (h : SliceIncrement keep live (fun y => (out y.1, drop y.2))
      ((Kernel.allocate len init).thenDo body)) :
    SliceIncrement keep live out (Kernel.localArray len init body) where
  delta := h.delta
  sound := by
    intro m n x y k hm hmn hs hk hr
    obtain ⟨extra, hq⟩ := localRun hr
    exact (SizeOK.pair_iff.mp (h.sound hm hmn hs hk hq)).1

end MachineKit.Control
