import Engine.BitWordsWord

/-! Binary words have a fixed width, including width zero. -/

namespace BitWordsTests

open Engine.BitWords

#machine_check Engine.BitWords.compiled

example : build (4, 3, 8, [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0]) = [5, 1, 7, 0] := by rfl
example : build (2, 0, 1, []) = [0, 0] := by rfl
example : build (1, 3, 4, [1, 1]) = [4] := by rfl

end BitWordsTests
