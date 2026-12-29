import BlockFlow.MaxFlow.Bridge.FiniteCoefficients

/-!
# Sparse numerical preparation under the original input bound

Use the degree-weighted capacity once per sparse scan. Each
repeated scan is priced by a polynomial in the public bit scale.
-/

namespace BlockFlow.MaxFlow.Input.Resource

open Engine BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver BlockFlow.Approx.Level BlockFlow.Impl.Finite.Outer

open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Serialization

-- Sketch: Both wire dimensions and the record count are
-- incidence charges. The per-record price depends on width alone.
theorem check {p q c s : Input → ℕ}
    (hp : Linear p) (hq : Linear q) (hc : Linear c) (hs : Small s) :
    Linear (fun P => checkBill (p P) (q P) (c P) (s P)) := by
  have h := (((fixed 1).add (Linear.left (constant 2) hp)).add
    (Linear.left (constant 2) hq)).add (Linear.left (constant 2) hc)
  exact ((Linear.left (constant 20) h).add (ofSmall ((constant 2).mul hs))).add (fixed 101)

-- Sketch: Expand the three fields separately and reuse the
-- same sparse dimension bounds in each one.
theorem numerical (a g : ℕ) :
    Linear (fun P => total (P.normalized.numericalPrepBill (ell P) a g)) := by
  have hp := count.add reduced
  have hq := reduced.add (reduced.add reduced)
  have hW := serializer a g
  have hs := (constant (localCoeff a)).mul bits
  have h1 := (((fixed 1).add hp).add hq).add capacity
  have h2 := (((fixed 32).add (Linear.left (constant 4) hp)).add
    (Linear.left (constant 11) hq)).add (Linear.left (constant 7) capacity)
  have hx := ((reserve.add (Linear.left (constant 20) h1)).add (fixed 6)).add
    (Linear.left (constant 5) h2)
  have h2W := ofSmall ((constant 2).mul hW)
  have hstruct := ((hx.add h2W).add (fixed 5)).add (check hp hq capacity hs)
  have hu := (constant (106*cutDegree a+3286)).mul bits
  have hi := ((((constant 2).mul hu).add (constant 1)).add
    ((constant 2).mul (digits a))).add (constant 1)
  have hrecord := ((capacity.add hp).add hq).mul
    (((constant 64).mul (hW.add (constant 2))).add (constant 3))
  have hy := ((ofSmall (hi.add (constant 6))).add hrecord).add h2W
  have hint := (hy.add (ofSmall ((constant 512).mul (hW.add (constant 1))))).add (fixed 19)
  exact (hstruct.add reserve).add hint

theorem prep (a g : ℕ) :
    Linear (fun P => total (P.normalized.familyPrepBill (ell P) a g)) := by
  simp only [familyPrepBill, total_add, total_mk]
  refine Linear.add ?_ (numerical a g)
  have h := ((size.add (Linear.left (constant 44) reduced)).add (fixed 13)).add (fixed 0)
  exact h.add (ofSmall ((constant 1000000000000).mul
    (((constant 112).mul bits).add (constant (Nat.clog 2 (a+1))))))

end BlockFlow.MaxFlow.Input.Resource
