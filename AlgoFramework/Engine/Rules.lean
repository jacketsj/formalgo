import Engine.AccessModel
import Engine.Image

/-! Ordinary functions on finite maps. Reads see the input snapshot.
A rule returns an answer and a new map. A loop uses the answer as its next key. -/
namespace Engine

structure Cells where
  size : ℕ
  get : ℕ → ℕ

instance : CoeFun Cells (fun _ => ℕ → ℕ) := ⟨Cells.get⟩

namespace Cells
def empty (n : ℕ) : Cells := ⟨n, fun _ => 0⟩
def set (s : Cells) (i v : ℕ) : Cells :=
  ⟨s.size, fun j => if i < s.size ∧ j = i then v else s j⟩

@[simp] theorem size_set (s : Cells) (i v : ℕ) : (s.set i v).size = s.size := rfl
@[simp] theorem get_set (s : Cells) (i v j : ℕ) :
    (s.set i v).get j = if i < s.size ∧ j = i then v else s j := rfl
@[simp] theorem size_empty (n : ℕ) : (empty n).size = n := rfl
@[simp] theorem get_empty (n i : ℕ) : (empty n).get i = 0 := rfl
def ofArray (a : Array ℕ) : Cells := ⟨a.size, Access.cell a⟩
end Cells

abbrev Rule := ℕ → ℕ → Cells → ℕ × Cells
abbrev Sweep := ℕ → Cells → ℕ × Cells

def Rule.spec (f : Rule) := Access.model Cells.empty (fun _ => f)

namespace Sweep

def run (f : Sweep) : ℕ → ℕ → Cells → ℕ × Cells
  | 0, i, s => (i,s)
  | k+1, i, s =>
    if i = 0 then (0,s) else
    let r := f i s
    run f k r.1 r.2

def result (f : Sweep) (i : ℕ) (s : Cells) := (run f s.size i s).2

open Access.Offline
def task (P : ℕ → Cells → List ℕ → List ℕ → Prop) :=
  Access.Offline.task (fun d => P d.cursor (Cells.ofArray d.initial) d.output)

def spec (f : Sweep) := task (fun i s keys ys => ys = keys.map (result f i s).get)

end Sweep
end Engine
