import Engine.Into
import Engine.IntervalReserve

/-! A sequence can be reset without disturbing its backing storage. -/
namespace Engine.IntervalBuffer
variable {A S T : Type}

def clear (s : Store A) : Store A := (s.1, s.1, s.2.2)

theorem Fits.clear {n : Nat} {xs : List A} {s : Store A} (h : Fits n xs s) :
    Fits n [] (IntervalBuffer.clear s) :=
  ⟨h.1, le_rfl, Nat.le_trans (Nat.add_le_add_right h.2.1 n) h.2.2.1,
    by simp [IntervalBuffer.clear]⟩

theorem clearMap {u : Reserve S T} {f : S → List A} {g : T → Store A} {r : Nat}
    (h : Reserve.Maps u (view A) f g r) :
    Reserve.Maps u (view A) (fun x => Focus.clear (f x)) (fun y => clear (g y)) r :=
  ⟨fun n x y hx => Fits.clear (h.run n x y hx)⟩

end Engine.IntervalBuffer
