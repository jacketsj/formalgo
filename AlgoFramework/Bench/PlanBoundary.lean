import Engine.Basic
import MachineKit.FunctionPlans

/-! Integration checks for compositional planning. The source programs
exercise nested projections, records at public boundaries, and two
independent traversals in a different order from the input fields. -/
namespace Bench.PlanBoundary

structure Summary where
  total : Nat
  peak : Nat

def step (s : Summary) (n : Nat) : Summary :=
  ⟨s.total + n, max s.peak n⟩

def report (xs : List Nat) := xs.foldl step ⟨0, 0⟩

theorem total (xs : List Nat) : (report xs).total = xs.sum := by
  suffices ∀ s, (xs.foldl step s).total = s.total + xs.sum by
    simpa [report] using this ⟨0, 0⟩
  induction xs with
  | nil => simp
  | cons a l ih => intro s; simp [ih, step, Nat.add_assoc]

build_all returned within (fun xs => xs.length) for report from total

def both (x : List Nat × List Nat) := (report x.2).total + (report x.1).total

theorem agrees (x : List Nat × List Nat) : both x = x.2.sum + x.1.sum := by
  simp [both, total]

build_all composed within (fun x => x.1.length + x.2.length) for both from agrees

def fieldTotal (xs : List Summary) := (xs.map Summary.total).foldl (· + ·) 0

theorem agreesOnRows (xs : List Summary) : fieldTotal xs = (xs.map Summary.total).sum := by
  generalize h : xs.map Summary.total = ys
  unfold fieldTotal
  rw [h]
  suffices ∀ n, ys.foldl (· + ·) n = n + ys.sum by simpa using this 0
  clear h
  induction ys with
  | nil => simp
  | cons a l ih => intro n; simp [ih, Nat.add_assoc]

build_all recoded within (fun xs => xs.length) for fieldTotal from agreesOnRows

/--
error: While checking the time estimate
cannot bound the charge input.length by 1. Give a Dominated proof with .within
-/
#guard_msgs in
build_all tooSmall within (fun _ => 1) for report from total

end Bench.PlanBoundary
