import Engine.Basic
import MachineKit.FunctionPlans
open Engine

/-! This compositional check exercises a named quantified condition inside
an adaptive fold, called for every output coordinate. -/
namespace ConditionalRows
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

-- Check both congruence interfaces. Changing the index bound by
-- equality still works alongside pointwise predicate rewriting.
-- Generate the congruence theorem in this module, independent of
-- whether a later compiler simplification happens to request it.
set_option Elab.async false in
theorem congruence {n m : Nat} (h : n = m) (p q : Nat → Prop) [DecidablePred p] [DecidablePred q]
    (e : p = q) : Bounded.someBelow n p = Bounded.someBelow m q :=
  Bounded.someBelow.congr_simp n m h p q e

structure Data where
  n : Nat
  data : List Nat
  other : List Nat
  values : List (Nat × Nat)

def select (a : Data) (j : Nat) :=
  FirstValue.pick 0 a.values fun p =>
    if Bounded.someBelow a.n (fun k =>
      Rectangle.read a.n a.other k j ≤ a.n ∧ p.2 < Rectangle.read a.n a.data p.1 k)
    then p.1 + 1 else 0

def output (a : Data) := (List.range a.n).map (select a)
def spec (a : Data) (ys : List Nat) :=
  ys.length = a.n ∧ ∀ i < a.n, ys[i]? = some (select a i)

theorem ok (a : Data) : spec a (output a) := by
  refine ⟨by simp [output], ?_⟩
  intro i hi
  simp [output, hi]

def work (x : Data) := x.n * (x.values.length * (x.n + 1) + 1)
build_all verified within work for output from ok
#machine_check verified.word
#machine_check verified.integer
#machine_check verified.real

end ConditionalRows
