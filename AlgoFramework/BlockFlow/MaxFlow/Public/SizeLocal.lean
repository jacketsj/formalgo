import BlockFlow.MaxFlow.Public.SizeResource

/-! # Local numerical price with a public reserve exponent

Only the rational builder's coefficient reduction and per-cell
arithmetic allowance depend on the new reserve. All other sparse
traversals use their original normalized geometry bounds.
-/
namespace BlockFlow.MaxFlow.Public.Size

open Engine Engine.Library BlockFlow.Impl.Finite.Outer BlockFlow.Ipm.Driver
open StageWords Controller Controller.Refine

variable (a g : ℕ) {W : Input → ℕ}

-- Sketch: The frame contains the same sparse rows. Replace the
-- reduction fee by its polynomial in the explicit reserve.
theorem frame_work (h : Small W) :
    Linear (fun P => Frame.frameBill P.normalized (Input.Resource.ell P) (W P)) := by
  have r : Small (fun P => BuilderRows.reductionFee (W P + 4)) :=
    ((constant 12).mul ((h.add (constant 4)).add (constant 1))).add (constant 23)
  have s := ((liftLinear Input.Resource.frameSpanWork).scale 8).add
    (liftLinear Input.Resource.incidenceWork)
  have x := s.add ((liftLinear Input.Resource.size).mul (((constant 2).mul r).add (constant 7)))
  have y := x.add ((liftLinear Input.Resource.reduced).mul (((constant 6).mul r).add (constant 12)))
  have z := y.add ((liftLinear Input.Resource.reduced).mul (((constant 4).mul r).add (constant 11)))
  exact ((z.add ((liftLinear Input.Resource.reduced).scale 24)).add ((ofSmall r).scale 2)).add (fixed 41)

-- Sketch: The exact builder bound has one sparse source-span factor,
-- multiplied by the explicit reserve and the normalized scale.
theorem builder_work (h : Small W) :
    Linear (fun P => builderBill P.normalized a (Input.Resource.ell P) g (W P)) := by
  have he := liftSmall Input.Resource.bits
  have s := ((liftLinear Input.Resource.frameSpanWork).scale 8).add (frame_work h)
  have t := (Linear.left ((constant 6).add ((constant 672).mul he))
    (liftLinear Input.Resource.dimension)).add (fixed 1)
  have u := (t.scale 400000).mul ((h.add ((constant 12).mul he)).add (constant 1))
  exact ((s.add u).add (liftLinear (Input.Resource.headerWork a g))).add (fixed 5)

-- Sketch: The retained tape and point guards are unchanged. Apply
-- the generalized builder coefficient to the single local call.
theorem local_work (h : Small W) (aTape : ℕ) :
    Linear (fun P => localBill P.normalized a (Input.Resource.ell P) g (W P) (WordFlow.tapeLength P aTape)) := by
  have he := liftSmall Input.Resource.bits
  have x := (fixed (clogFee (a+1))).add ((ofSmall (liftSmall (Input.Resource.pointWidth a g))).scale 2)
  have y := (x.add ((liftLinear Input.Resource.pointSpan).scale 4)).add
    ((liftLinear (Input.Resource.stateSize 21)).scale 8)
  have z := (y.add ((liftLinear Input.Resource.reduced).scale 20)).add ((ofSmall he).scale 120)
  have k := ((z.add ((liftLinear (WordFlow.tape_linear aTape)).scale 7)).add (fixed countFee))
  have s := (ofSmall (((constant 112).mul he).add (constant (Nat.clog 2 (a+1))))).scale
    1000000000000
  exact ((k.add s).add (builder_work a g h)).add (fixed 80)

end BlockFlow.MaxFlow.Public.Size
