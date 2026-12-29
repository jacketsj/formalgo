import Engine.BitWords
import Engine.FixedGridAttempt

/-! One trial driven by a finite binary tape. The fixed-width reader
constructs exactly the flat array consumed by the loop. -/

namespace Engine.FixedGrid.Storage.BitAttempt

abbrev Input := (Begin.Input × BitWords.Input) × Residual.CheckControls

def expand (x : Input) : Attempt.Input :=
  ((x.1.1, BitWords.build x.1.2), x.2)

def result (x : Input) := Attempt.result (expand x)

def plan : Algorithm result :=
  ((BitWords.plan.second Begin.Input).first Residual.CheckControls).thenDo Attempt.plan

def work (x : Input) := BitWords.work x.1.2 + Attempt.work (expand x)

theorem solves : plan.kernel.Solves (fun x y => y = result x) work :=
  plan.correct.bound fun x =>
    Nat.add_le_add (BitWords.cost x.1.2).le (Attempt.cost_le (expand x))

end Engine.FixedGrid.Storage.BitAttempt
