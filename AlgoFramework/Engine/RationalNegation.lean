import Engine.RationalWords

/-! Negate an already represented rational by exchanging the two
natural numerator halves. Canonical encodings remain canonical,
including zero and the total rational field's zero conventions. -/

namespace Engine.RationalWords

def negateWord (x : Words) : Words := (Engine.FixedGrid.negate x.1,x.2)

theorem negateWord_encode (q : ℚ) : negateWord (encode q) = encode (-q) := by
  simp [negateWord,encode,Engine.FixedGrid.negate,MachineKit.Signed.domain_encode,
    MachineKit.Signed.pos_neg,MachineKit.Signed.neg_neg]

end Engine.RationalWords
