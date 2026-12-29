import Engine.MethodCompiler
open Engine
namespace MethodStorage
abbrev R := fun n : Nat => {m : Nat // m ≤ n}
def choose (i x : Nat) : Method R Nat := do
  let a ← Method.ask i
  let b ← Method.ask (min a.val x)
  return b.val
theorem h : Method.SolvesStream choose (fun i x y => y ≤ i ∧ y ≤ x) := by
  intro i x
  simp only [choose, Method.ensures_bind,Method.ensures_ask,Method.ensures_pure]
  intro a b
  have := a.property
  have := b.property
  omega
def fallback : Provider R Unit := .stateless fun n => Plan.event 0 ⟨n,le_rfl⟩
def held : Provider R Nat where
  setup := Plan.event 0 17
  serve n s := Plan.event 1 (⟨min n s,min_le_left _ _⟩,n)
compile_method first from h using fallback
compile_rows second from h using held

abbrev Copy (n : Nat) := {m : Nat // m = n}

def update (i x : Nat) (s : Cells) : Method Copy (Nat × Cells) := do
  let a ← Method.ask (s.get i)
  return (a.val, s.set i x)

theorem stores : Method.Implements update Cells.empty
    (fun i x s => (s.get i,s.set i x)) id := by
  refine ⟨fun _ => rfl, ?_⟩
  intro i x s
  simp only [update,Method.ensures_bind,Method.ensures_ask,Method.ensures_pure]
  intro a
  rw [a.property]
  rfl

def copy : Provider Copy Unit := .stateless fun n => .event 1 ⟨n,rfl⟩
compile_method exchange from stores using copy
end MethodStorage
