import BlockFlow.Gen.BinaryReplay

/-!
# Postprocessing a deterministic replay

A final projection consumes no bits. This holds even on short
tapes where the interpreter pads the missing digits.
-/

namespace BlockFlow.Gen.BinaryReplay

open Engine

-- Sketch: Follow exactly the same digit at each call.
theorem play_map {A B : Type} (f : A → B) (m : Method Ret A) (xs : List (Fin 2)) :
    play (f <$> m) xs = f (play m xs) := by
  induction m generalizing xs with
  | done => rfl
  | call q k ih => exact ih (xs.headD 0) xs.tail

end BlockFlow.Gen.BinaryReplay
