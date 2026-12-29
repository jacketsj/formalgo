import Engine.NativeRealControllerCompiler

/-! The source controller reifier also accepts a dynamic data dimension,
a scalar output, both-changing pair updates and the first projection of
the final state. -/
namespace NativeRealControllerTest
open Engine

structure Input where
  n : Nat
  values : Fin n → ℝ
  order : List (Fin n)
  threshold : ℝ
  seed : ℝ
  steps : Nat
  unused : List ℕ

noncomputable def source (x : Input) : ℝ :=
  if decide (x.order.foldr (fun i s => x.values i + s) 0 ≤ x.threshold) = true then
    x.seed
  else
    ((fun t : ℝ × ℝ =>
      if decide (x.order.foldr (fun i s => x.values i / (1 + t.1 + t.2) + s) 0 ≤
          x.threshold) = true then
        (t.1 - 1, t.2 * 2)
      else (t.2 + 1, t.1 + 2))^[x.steps] (x.seed, x.seed + 2)).1

theorem correct : Method.FunctionSolves source (fun x r => r = source x) := fun _ => rfl

build_native_controller compiled from correct
#machine_check compiled

-- Both components of the false branch must be computed from the previous
-- pair. Even with an empty selected list, two updates change (1,3) to (4,6).
noncomputable def sample : Input := ⟨0, Fin.elim0, [], -1, 1, 2, [1, 2, 3]⟩

example : source sample = 4 := by
  have ho : sample.order = [] := rfl
  have hth : sample.threshold = -1 := rfl
  have hs : sample.seed = 1 := rfl
  have hn : sample.steps = 2 := rfl
  norm_num [source, ho, hth, hs, hn, Nat.iterate]

end NativeRealControllerTest
