import BlockFlow.Impl.Finite.ReadoutWords.Exit

/-! Exact primitive array interfaces for the directed exit quotient
vectors. The old integral capacities can be stored with one sign
part per entry, and every returned word is the same signed integer
as the source's exact floor. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid Engine.Library BlockFlow.Impl.Settings

/-- Canonical sign parts of a stored signed integer. -/
def signedParts (z : ℤ) : Parts :=
  if 0≤z then (z.toNat,0) else (0,(-z).toNat)

-- Sketch: The two sign cases of integer-to-natural conversion.
theorem integer_signedParts (z : ℤ) : integer (signedParts z)=z := by
  unfold signedParts integer
  split
  · rename_i hz
    simp [Int.toNat_of_nonneg hz]
  · rename_i hz
    have h : 0≤-z := by omega
    simp [Int.toNat_of_nonneg h]

variable {n m J : ℕ}

/-- Raw array view of the exact primal blend input. -/
def exitBlendInput (p : PointData n m J) (μ : ℕ) (U : Vector ℤ m) : ExitWords.BlendInput :=
  (μ,List.ofFn (fun e : Fin m => signedParts U[e.val]),
    List.ofFn (fun e : Fin m => p.flow[e.val]),List.ofFn (fun e : Fin m => p.slack[e.val]))

/-- Raw array view of the retained stage and price input. -/
def exitPriceInput (p : PointData n m J) (μ S : ℕ) (tau : Fraction) (root : Fin n) :
    ExitWords.PriceInput :=
  ((S,μ,tau.num,tau.den,root.val),List.ofFn (fun u : Fin n => p.yBal[u.val]))

-- Sketch: Read the actual capacity and primal words at the
-- indexed output entry and apply the directed quotient identity.
theorem exitBlend_entry (p : PointData n m J) (μ S : ℕ) (tau : Fraction) (root : Fin n)
    (U : Vector ℤ m) (e : Fin m) :
    integer (Coordinates.read (ExitWords.blendOutput (exitBlendInput p μ U)) e.val)=
      (exitWordsPlan p μ S tau root U).value.blend[e.val] := by
  have he : e.val < (exitBlendInput p μ U).2.1.length := by
    simpa [exitBlendInput] using e.isLt
  simp only [Coordinates.read,ExitWords.blendOutput,List.getElem?_map,List.getElem?_range he,
    Option.map_some,Option.getD_some]
  unfold ExitWords.blendEntry exitBlendInput Coordinates.read
  simp only [List.getElem?_ofFn,e.isLt,dif_pos,Fin.eta,Option.getD_some]
  rw [ExitWords.blendEntry_eq,integer_signedParts]
  simp [exitWordsPlan,Charged.thenDo_value,tabulatePlan_value]

-- Sketch: The actual anchor is read from the same old signed
-- price array as its observed coordinate.
theorem exitPrice_entry (p : PointData n m J) (μ S : ℕ) (tau : Fraction) (root : Fin n)
    (U : Vector ℤ m) (u : Fin n) :
    integer (Coordinates.read (ExitWords.priceOutput (exitPriceInput p μ S tau root)) u.val)=
      (exitWordsPlan p μ S tau root U).value.price[u.val] := by
  have hu : u.val < (exitPriceInput p μ S tau root).2.length := by
    simpa [exitPriceInput] using u.isLt
  simp only [Coordinates.read,ExitWords.priceOutput,List.getElem?_map,List.getElem?_range hu,
    Option.map_some,Option.getD_some]
  unfold ExitWords.priceEntry exitPriceInput Coordinates.read
  simp only [List.getElem?_ofFn,u.isLt,root.isLt,dif_pos,Fin.eta,Option.getD_some]
  rw [ExitWords.priceEntry_eq S μ tau]
  simp [exitWordsPlan,Charged.thenDo_value,tabulatePlan_value]

end BlockFlow.Impl.Finite.Outer
