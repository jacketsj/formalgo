import Engine.FixedGridTrimWord

/-! Exercise the rounded trim source, including an actual bounded
integer bisection and inner sum of fixed-grid fractions. -/
namespace FixedGridTrimTest
open Engine

#machine_check FixedGridTrim.compiled

-- With no rows the threshold test accepts zero.
example : FixedGridTrim.chooseIndex 16 16 5 [] = 0 := rfl
-- At the comparison tie, the represented value is accepted.
example : FixedGridTrim.accept 2 2 [(5, 2)] 0 = true := rfl
example : FixedGridTrim.chooseIndex 2 2 5 [(5, 2)] = 0 := rfl
-- A genuinely positive trim after bisection.
example : FixedGridTrim.chooseIndex 16 16 8 [(64,16)] = 3 := by decide

end FixedGridTrimTest
