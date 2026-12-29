import BlockFlow.MaxFlow.Bridge.WordFunding
import BlockFlow.Impl.Finite.StageWords.Controller.RefineLocalBill

/-! # Uniform word charges for sparse numerical readout

Both incidence sorts depend on the bit length of a product
of sparse sizes. Its two factors enter the logarithm separately.
Every full traversal below carries one linear size allowance.
-/
namespace BlockFlow.MaxFlow.Input.Resource

open Engine Engine.Library BlockFlow.Impl.Finite.Outer
open StageWords Controller Controller.Refine

-- Sketch: Each dimension plus one is bounded by a power of
-- two. The logarithm of the product is at most the sum.
theorem incidenceBits {f g : Input → ℕ} (hf : Linear f) (hg : Linear g) :
    Small (fun P => (f P*(g P+1)+g P).log2+1) := by
  refine (((hf.log2.add (constant 1)).add (hg.log2.add (constant 1))).add
    (constant 1)).mono fun P => ?_
  apply Nat.add_le_add_right
  have h : f P*(g P+1)+g P ≤ 2^((f P).log2+1+((g P).log2+1)) := by
    rw [pow_add]
    refine le_trans (b := (f P+1)*(g P+1)) ?_
      (Nat.mul_le_mul Nat.lt_log2_self Nat.lt_log2_self)
    rw [Nat.add_mul,one_mul]
    omega
  have hl := Nat.log_mono_right (b := 2) h
  rwa [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hl

theorem Linear.scale {f : Input → ℕ} (hf : Linear f) (k : ℕ) :
    Linear (fun P => k*f P) := Linear.left (constant k) hf

theorem endpointWork :
    Linear (fun P => NaturalIncidence.Endpoint.work
      (P.normalized.n+P.normalized.redEdges,2*P.normalized.redEdges,[])) := by
  have e := reduced.scale 2
  have t := e.scale 2
  have h := Linear.left (incidenceBits dimension t) ((t.scale 5).add (fixed 18))
  have k := (((h.add (t.scale 3)).add (fixed 11)).add (t.scale 10)).add (dimension.scale 2)
  exact ((k.add (fixed 24)).add (e.scale 10)).add (fixed 8)

theorem incidenceWork :
    Linear (fun P => Incidence.sourceFee P.normalized.n P.normalized.redEdges) := by
  have s := Linear.left (incidenceBits size reduced) ((reduced.scale 10).add (fixed 18))
  exact ((s.add (reduced.scale 70)).add (size.scale 2)).add (fixed 77)

theorem pointSpan :
    Linear (fun P => P.normalized.n+5*P.normalized.redEdges) :=
  size.add (reduced.scale 5)

theorem stateSize (k : ℕ) :
    Linear (fun P => k+4*P.normalized.n+19*P.normalized.redEdges) :=
  ((fixed k).add (size.scale 4)).add (reduced.scale 19)

variable (a g : ℕ)

-- Sketch: The endpoint sort, sparse value scan and two point
-- columns each have their own extent. The result width is small.
theorem readoutWork :
    Linear (fun P => readoutBill P.normalized a (ell P) g) := by
  have w := (constant 12).mul bits
  have x := ((fixed (clogFee (a+1))).add ((stateSize 21).scale 16)).add endpointWork
  have y := ((x.add (reduced.scale 30)).add (count.scale 3)).add (fixed 27)
  have s := Linear.left (((constant 30).mul w).add (constant 140)) volume
  have z := (((y.add s).add (count.scale 20)).add (size.scale 4)).add (reduced.scale 19)
  have t := (z.add ((ofSmall w).scale 72)).add (fixed 289)
  exact ((t.add ((ofSmall (pointWidth a g)).scale 2)).add (pointSpan.scale 4)).add (fixed 21)

theorem retryWork :
    Linear (fun P => retryBill P.normalized a (ell P) g) := by
  have x := (ofSmall ((constant (BlockFlow.Impl.Finite.localCoeff a)).mul bits)).scale 2
  have y := ((x.add (reduced.scale 12)).add (fixed 13)).add ((tape a).scale 3)
  exact ((y.add (fixed 8)).add (retries a)).add (readoutWork a g)

end BlockFlow.MaxFlow.Input.Resource
