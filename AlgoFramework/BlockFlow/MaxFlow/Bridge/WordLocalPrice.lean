import BlockFlow.MaxFlow.Bridge.WordReadoutPrice

/-! # Uniform local numerical allowance on public inputs

Separate the graph charge from scalar preparation. The family
builder, header scan, serializer and actual retry each consume
one sparse traversal times a polynomial in the input width.
-/
namespace BlockFlow.MaxFlow.Input.Resource
open Engine Engine.Library BlockFlow.Impl.Finite.Outer BlockFlow.Ipm.Driver
open StageWords Controller Controller.Refine

variable (a g : ℕ)

theorem headerScanWork :
    Linear (fun P => headerScanBill P.normalized (ell P)) := by
  have h := ((fixed 32).add ((count.add reduced).scale 4)).add (reduced.scale 33)
  exact (h.add (capacity.scale 7)).scale 4

theorem serializeWork :
    Linear (fun P => serializeBill P.normalized a (ell P) g) := by
  have w := serializer a g
  have s := (capacity.add count).add (reduced.scale 4)
  have x := s.mul (((constant 64).mul (w.add (constant 3))).add (constant 3))
  have y := x.add ((ofSmall (w.add (constant 1))).scale 2)
  exact (y.add ((ofSmall (w.add (constant 2))).scale 512)).add (fixed 19)

theorem headerWork :
    Linear (fun P => headerBill P.normalized a (ell P) g) := by
  have x := (ofSmall ((constant (106*cutDegree a+3286)).mul bits)).scale 2
  have h := (x.add ((ofSmall (digits a)).scale 2)).add ((ofSmall (serializer a g)).scale 2)
  have y := ((h.add (fixed (clogFee (a+1)))).add headerScanWork).add (fixed 17)
  exact ((y.add (serializeWork a g)).add (retryWork a g)).add (fixed 3)

theorem frameSpanWork :
    Linear (fun P => Frame.spanBill P.normalized (ell P)) :=
  ((stateSize 27).add count).add volume

variable {A T : Input → ℕ}

theorem frameWork (h : Small A) :
    Linear (fun P => Frame.frameBill P.normalized (ell P) (A P)) := by
  have r : Small (fun P => BuilderRows.reductionFee (A P+4)) :=
    ((constant 12).mul ((h.add (constant 4)).add (constant 1))).add (constant 23)
  have s := (frameSpanWork.scale 8).add incidenceWork
  have x := s.add (size.mul (((constant 2).mul r).add (constant 7)))
  have y := x.add (reduced.mul (((constant 6).mul r).add (constant 12)))
  have z := y.add (reduced.mul (((constant 4).mul r).add (constant 11)))
  exact ((z.add (reduced.scale 24)).add ((ofSmall r).scale 2)).add (fixed 41)

theorem builderWork (h : Small A) :
    Linear (fun P => builderBill P.normalized a (ell P) g (A P)) := by
  have s := (frameSpanWork.scale 8).add (frameWork h)
  have t := (Linear.left ((constant 6).add ((constant 672).mul bits)) dimension).add (fixed 1)
  have u := (t.scale 400000).mul ((h.add ((constant 12).mul bits)).add (constant 1))
  exact ((s.add u).add (headerWork a g)).add (fixed 5)

-- Sketch: Both scans, point guards and retained configuration
-- are paid even when an early rejection skips the solver.
theorem localWork (ha : Small A) (ht : Linear T) :
    Linear (fun P => localBill P.normalized a (ell P) g (A P) (T P)) := by
  have x := (fixed (clogFee (a+1))).add ((ofSmall (pointWidth a g)).scale 2)
  have y := (x.add (pointSpan.scale 4)).add ((stateSize 21).scale 8)
  have z := (y.add (reduced.scale 20)).add ((ofSmall bits).scale 120)
  have k := ((z.add (ht.scale 7)).add (fixed countFee))
  have s := (ofSmall (((constant 112).mul bits).add (constant (Nat.clog 2 (a+1))))).scale
    1000000000000
  exact ((k.add s).add (builderWork a g ha)).add (fixed 80)

end BlockFlow.MaxFlow.Input.Resource
