import BlockFlow.Impl.BuildData

/-!
# Interpreting rational sparse records

All structural arrays and finite indices are shared. Only entries
representing numerical data are cast. In particular the two length
tables are definitionally unchanged.
-/

namespace BlockFlow.Impl

variable {n m J L K N p q : ℕ}

noncomputable def IpmIn.real (x : IpmIn ℚ n m J L K) : IpmIn ℝ n m J L K :=
  ⟨x.tail, x.head, x.group, x.groupSize, x.blockOf, x.blockInv, x.inc, x.members, x.cuts,
    fun e => x.coeff e, fun e => x.flow e, fun e => x.slack e, fun j => x.load j,
    fun i => x.yBal i, fun e => x.yCap e, fun j => x.yLoad j,
    fun e => x.cFlow e, fun e => x.cSlack e, fun j => x.cLoad j,
    x.tau, fun j => x.w j, x.alpha, x.h, x.mu, fun i => x.sDemand i, fun e => x.cap e⟩

noncomputable def SysData.real (d : SysData ℚ N p q) : SysData ℝ N p q :=
  ⟨d.coord, d.rowLen, d.rowCol, fun i j => d.rowVal i j, fun i j => d.rowAbs i j,
    d.colLen, d.colBlk, fun j l => d.colPre j l, fun j => d.g j, fun i => d.F0 i,
    fun c => d.lo c, d.mu⟩

noncomputable def realCoefs (f : FCoefs ℚ N) : FCoefs ℝ N :=
  ⟨fun i => f.1 i, fun i => f.2.1 i, fun i => f.2.2 i⟩

end BlockFlow.Impl
