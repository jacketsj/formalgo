import Engine.DomainTraversal
import Engine.DomainControl

/-! Recode a traversal using a caller-supplied physical step on its paired
input. Agreement on canonical domain encodings is sufficient; no behavior
on the remainder of the representation is required. -/
namespace Engine.Domain

variable {A B X Y : Type}

/-- A step that agrees on encoded inputs still agrees when its mathematical
argument is reconstructed from that encoding. -/
theorem agreeDecoded (d : Domain A X) (b : Domain B Y) (f : A → B) (r : A → X → Y)
    (h : ∀ x, r x (d.encode x) = b.encode (f x)) (x : A) :
    r (d.decode (d.encode x)) (d.encode x) = b.encode (f x) := by
  rw [d.left]
  exact h x

end Engine.Domain

namespace Engine.Kernel.Recode
variable {S T A B X Y : Type}

/-- Use an arbitrary physical fold step agreeing on each encoded pair. -/
theorem foldStep (s : Domain S T) (a : Domain A X) (f : S → A → S) (g : T × X → T)
    (step : ∀ z : S × A, g ((s.prod a).encode z) = s.encode (f z.1 z.2)) :
    Recode (fun x => (a.list.encode x.1, s.encode x.2))
      (fun y => (a.list.encode y.1, s.encode y.2))
      (Kernel.fold f) (Kernel.fold (fun t x => g (t, x))) :=
  fold s.encode a.encode f _ (fun u x => step (u, x))

/-- Keep the item list literally unchanged while recoding its fold state. -/
theorem foldStateStep (s : Domain S T) (f : S → A → S) (g : T × A → T)
    (step : ∀ z : S × A, g ((s.prod (Domain.id A)).encode z) = s.encode (f z.1 z.2)) :
    Recode (fun x => (x.1, s.encode x.2)) (fun y => (y.1, s.encode y.2))
      (Kernel.fold f) (Kernel.fold (fun t x => g (t, x))) :=
  fold_state s.encode f _ (fun u x => step (u, x))

/-- Recode a scan with arbitrary canonical encodings of state and both
item types, using a physical step supplied on their product. -/
theorem scanStep (s : Domain S T) (a : Domain A X) (b : Domain B Y)
    (f : S → A → S × B) (g : T × X → T × Y)
    (step : ∀ z : S × A, g ((s.prod a).encode z) = (s.prod b).encode (f z.1 z.2)) :
    Recode (fun x => (a.list.encode x.1, s.encode x.2))
      (fun y => (b.list.encode y.1, s.encode y.2))
      (Kernel.scan f) (Kernel.scan (fun t x => g (t, x))) :=
  scan s.encode a.encode b.encode f _ (fun u x => step (u, x))

/-- Retain both input and output lists when just the scan state is recoded. -/
theorem scanStateStep (s : Domain S T) (f : S → A → S × B) (g : T × A → T × B)
    (step : ∀ z : S × A, g ((s.prod (Domain.id A)).encode z) =
      (s.prod (Domain.id B)).encode (f z.1 z.2)) :
    Recode (fun x => (x.1, s.encode x.2)) (fun y => (y.1, s.encode y.2))
      (Kernel.scan f) (Kernel.scan (fun t x => g (t, x))) :=
  scan_state s.encode f _ (fun u x => step (u, x))

/-- A scan may change its input view while keeping its output list unchanged. -/
theorem scanInputStep (s : Domain S T) (a : Domain A X) (f : S → A → S × B)
    (g : T × X → T × B)
    (step : ∀ z : S × A, g ((s.prod a).encode z) = (s.prod (Domain.id B)).encode (f z.1 z.2)) :
    Recode (fun x => (a.list.encode x.1, s.encode x.2)) (fun y => (y.1, s.encode y.2))
      (Kernel.scan f) (Kernel.scan (fun t x => g (t, x))) := by
  simpa only [Domain.list, List.map_id] using
    scan s.encode a.encode (id : B → B) f (fun t x => g (t, x)) (fun u x => step (u, x))

/-- A scan may change its output view while keeping its input list unchanged. -/
theorem scanOutputStep (s : Domain S T) (b : Domain B Y) (f : S → A → S × B)
    (g : T × A → T × Y)
    (step : ∀ z : S × A, g ((s.prod (Domain.id A)).encode z) = (s.prod b).encode (f z.1 z.2)) :
    Recode (fun x => (x.1, s.encode x.2)) (fun y => (b.list.encode y.1, s.encode y.2))
      (Kernel.scan f) (Kernel.scan (fun t x => g (t, x))) := by
  simpa only [Domain.list, List.map_id] using
    scan s.encode (id : A → A) b.encode f (fun t x => g (t, x)) (fun u x => step (u, x))

/-- Allocating default-valued rows commutes with their encoding when the
physical default encodes the mathematical default. The exact price is unchanged. -/
theorem viaAllocatePacked (a : Domain A X) (b : Domain B Y) [Inhabited B] [Inhabited Y]
    (len : A → Nat) (default_eq : b.encode (default : B) = (default : Y)) :
    Recode a.encode (fun y => (a.encode y.1, b.list.encode y.2)) (Kernel.allocateRows B len)
      (Kernel.allocateRows Y (fun x => len (a.decode x))) where
  run := by
    intro x y k h
    obtain ⟨rfl, rfl⟩ := h
    simp [Kernel.allocateRows, Domain.list, a.left, default_eq]

end Engine.Kernel.Recode
