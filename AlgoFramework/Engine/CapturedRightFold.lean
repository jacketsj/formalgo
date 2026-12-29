import Engine.Algorithm
import Engine.Range

/-! An indexed right fold over a collection of the input, retaining the
whole input throughout the traversal. Reading an element and applying the
update are one abstract action, whose implementation and charge must be
verified by the machine backend. -/

namespace Engine.Algorithm

variable {X A S : Type}

/-- An indexed read implementing the update at every valid index suffices.
The loop's invariant excludes all out-of-range reads. -/
def indexedCapturedRightFold (values : X → List A) (step : X → A → S → S)
    (seed : X → S) (read : X → Nat → S → S)
    (read_eq : ∀ x i (h : i < (values x).length) s,
      read x i s = step x (values x)[i] s) :
    Algorithm (fun x => (values x).foldr (step x) (seed x)) where
  kernel := ((Kernel.forRange (fun z : X × S => (values z.1).length)
    (fun z i => (z.1, read z.1 ((values z.1).length - 1 - i) z.2))).prepare
      (fun x => (x, seed x))).map Prod.snd
  cost x := 2 * (values x).length + 5
  correct := by
    intro x
    let I (i : Nat) (z : X × S) :=
      z.1 = x ∧ z.2 = ((values x).drop ((values x).length - i)).foldr (step x) (seed x)
    have init : I 0 (x, seed x) := by simp [I]
    have work := Kernel.meets_forRange (fun z : X × S => (values z.1).length)
      (fun z i => (z.1, read z.1 ((values z.1).length - 1 - i) z.2)) I init (by
          intro i z hz _ hi
          obtain ⟨hx, hs⟩ := hz
          refine ⟨congrArg (fun y => (values y).length) hx, hx, ?_⟩
          change read z.1 ((values z.1).length - 1 - i) z.2 = _
          rw [hx, hs]
          change i < (values x).length at hi
          have hidx : (values x).length - 1 - i < (values x).length := by omega
          rw [read_eq x _ hidx]
          have he : (values x).length - 1 - i = (values x).length - (i + 1) := by omega
          have hd : (values x).length - 1 - i + 1 = (values x).length - i := by omega
          rw [← he, List.drop_eq_getElem_cons hidx, hd]
          rfl)
    have result := (work.prepare (x := x) (fun y => (y, seed y))).map Prod.snd
      (goal := fun y => y = (values x).foldr (step x) (seed x)) (fun _ hz => by
        simpa using hz.2)
    exact result.weaken (fun _ h => h) (by simp; omega)

/-- The fold walks backwards through the original list and needs neither a
reversed copy nor a default element. In particular the list can have an
uninhabited element type if it is empty. -/
def capturedRightFold (values : X → List A) (step : X → A → S → S)
    (seed : X → S) : Algorithm (fun x => (values x).foldr (step x) (seed x)) :=
  indexedCapturedRightFold values step seed
    (fun x i s => match (values x)[i]? with | some a => step x a s | none => s)
    (fun x i h s => by rw [List.getElem?_eq_getElem h])

/-- Row-oriented read form for a backend which supports default-element
access. The default is never selected during a run. -/
def capturedRightFoldRows [Inhabited A] (values : X → List A) (step : X → A → S → S)
    (seed : X → S) : Algorithm (fun x => (values x).foldr (step x) (seed x)) :=
  indexedCapturedRightFold values step seed
    (fun x i s => step x ((values x)[i]?.getD default) s)
    (fun x i h s => by rw [List.getElem?_eq_getElem h, Option.getD_some])

end Engine.Algorithm
