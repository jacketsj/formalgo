import Engine.Wide.BankConvert

/-! The fixed-stride storage and small-address conversions use the
checked word RAM interface. These examples exercise an interior
write, bank retention, zero widths, and capped address decoding. -/
namespace WideBankTest

open Engine.Wide.Bank

#machine_check readCompiled
#machine_check writeCompiled
#machine_check zeroCompiled
#machine_check encodeCompiled
#machine_check decodeCompiled

example : read (3,1,[1,0,1,0,1,1,1,0,0])=
    ([0,1,1],[1,0,1,0,1,1,1,0,0]) := by decide

example : write (3,1,[1,1,0],[1,0,1,0,1,1,1,0,0])=
    [1,0,1,1,1,0,1,0,0] := by decide

example : Rep 3 4 (Function.update (fun _=>0) 1 7)
    (write (3,1,Engine.Wide.Bits.encode 3 7,zero (3,4))) :=
  write_rep (zero_rep 3 4) (by decide) 7

example : read (0,10,[1,0,1])=([],[1,0,1]) := by decide

example : write (2,5,[1,1],[1,0])=[1,0] := by decide

example : encodeScalar (5,13)=[1,0,1,1,0] := by decide

example : decodeCapped (5,[1,1,1,1])=(5,[1,1,1,1]) := by decide

example : decodeCapped (20,[1,0,1])=(5,[1,0,1]) := by decide

example : decodeCapped (0,[1,1])=(0,[1,1]) := by decide

end WideBankTest
