import Engine.Collect
import Engine.ReserveTrial

/-! A terminal observer can release the private state of a computation
even when the output occupies a new region. This permits arbitrary
request and reply types. -/

namespace Engine
open Kernel

/-- The last computation in a private scope may itself have hidden
outputs. Project it first, then forget the private state. -/
theorem Kernel.Projection.releaseScope {A B C Y : Type} {p : Kernel A (B × C)}
    {q : Kernel A Y} {out : Y → B × C} {factor : Nat} (h : Projection id out p q factor) :
    Projection id (fun z => (out z).1) p.scope q factor where
  run := by
    rintro x y _ ⟨extra,k,hp,rfl⟩
    obtain ⟨v,j,hr,eq,le⟩ := h.run (x := x) hp
    exact ⟨v,j,hr,congrArg Prod.fst eq,
      Nat.le_trans le (Nat.mul_le_mul_left _ (Nat.le_succ k))⟩

/-- Retain the input and state in their original order. The observable
result is a separate list of the replies. -/
theorem Scratch.collect {I O T : Type} [Inhabited I] [Inhabited O]
    (init : Kernel (List I × Nat) (List I × T))
    (p : Kernel (T × I) (T × O)) (rate : Nat) :
    Projection id Prod.snd (Scratch.finish init p.batch rate)
      ((init.prepare (fun x : List I × Nat => (x.1, rate * x.2))).thenDo (collectRows p)) 4 :=
  ((Projection.refl (init.prepare (fun x : List I × Nat => (x.1, rate * x.2)))).thenDo
    (batch_collectRows p)).releaseScope

end Engine
