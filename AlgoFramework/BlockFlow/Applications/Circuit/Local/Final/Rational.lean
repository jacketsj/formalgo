import BlockFlow.Applications.Circuit.Local.Final.Adaptive

/-! # Agreement with the two actual rational packet evaluations

The input leaves are the signed ratios for the current moved local
vector. The coarse packet determines the precision of the gradient
packet. The following equalities apply at an actual represented
query, with no assumption about arbitrary real inputs. -/
namespace BlockFlow.Applications.Circuit.Local.Final
open Engine BlockFlow.Spec BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Nonlinear
open Precision Precision.FloatWords Precision.FloatWords.Ratio Precision.Rational

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {J : Nat}

-- Sketch: represented positive ratios normalize to the prescribed
-- rounded words. Reuse the physical packet output theorem.
theorem packet_roundedService (b W Q : Nat) (c : Circuit J) (rs : List RatRow)
    (hrows : RowsRep W c.dag rs) (input : Fin J→SignedRatio.Ratio) (z : Fin J→ℝ)
    (hrep : ∀ j, SignedRatio.model (input j)=z j)
    (hfit : ∀ j,SignedRatio.Fits (input j) W) (hz : z∈posOrthant)
    (hs : c.SafeAtZero) (hb : 1≤b) (hQ : 1≤Q) (hn : c.size≤Q)
    (hdeg : ∀ j : Fin c.size,c.dag.degrees[j.val]≤Q) :
    answer (packet b W Q c rs input)=
      ((roundedService b c z).cost,(roundedService b c z).gradient.toList) := by
  have he : roundedInputs b input = fun j=>literalRound b (z j) := by
    funext j
    unfold roundedInputs
    rw [source_value b (input j) (by rw [hrep j]; exact (hz j).le),hrep j]
  rw [answer_exact b Q c rs hrows input z hrep hfit hz hs hb hQ hn hdeg,he]
  rfl

/-- The decoded coarse value is taken from the actual rational
packet's first output. -/
noncomputable def packetUpper (W Q : Nat) (c : Circuit J)
    (rs : List RatRow) (input : Fin J→SignedRatio.Ratio) :=
  2*real (coarseBits Q) (answer (packet (coarseBits Q) W Q c rs input)).1

-- Sketch: the coarse precision is positive and the represented value
-- agrees with the first finite-service evaluation.
theorem packetUpper_eq (W Q : Nat) (c : Circuit J) (rs : List RatRow)
    (hrows : RowsRep W c.dag rs) (input : Fin J→SignedRatio.Ratio) (z : Fin J→ℝ)
    (hrep : ∀ j,SignedRatio.model (input j)=z j)
    (hfit : ∀ j,SignedRatio.Fits (input j) W) (hz : z∈posOrthant)
    (hs : c.SafeAtZero) (hQ : 1≤Q) (hn : c.size≤Q)
    (hdeg : ∀ j : Fin c.size,c.dag.degrees[j.val]≤Q) :
    packetUpper W Q c rs input=coarseUpper Q c z := by
  have hb : 1≤coarseBits Q := (precisionBits_enough (Q:=Q) (by norm_num : 0<(1/2:ℝ))).1
  unfold packetUpper coarseUpper
  rw [packet_roundedService _ W Q c rs hrows input z hrep hfit hz hs hb hQ hn hdeg]

/-- Mathematical observation of the precision selected from the
decoded input leaves and the actual coarse packet output. -/
noncomputable def packetBits (W Q : Nat) (d : Oracle.Data ℝ J) (c : Circuit J)
    (ε : ℝ) (rs : List RatRow) (input : Fin J→SignedRatio.Ratio) :=
  precisionBits Q (relativeNeed d (packetUpper W Q c rs input) ε
    (fun j=>SignedRatio.model (input j)))

/-- The second packet emits the actual finite approximation of the
local derivatives at the selected precision. -/
noncomputable def packetGradient (W Q : Nat) (d : Oracle.Data ℝ J) (c : Circuit J)
    (ε : ℝ) (rs : List RatRow) (input : Fin J→SignedRatio.Ratio) :=
  Rational.gradient (packetBits W Q d c ε rs input) W Q c rs input

-- Sketch: the coarse packet value determines the same accuracy
-- as the mathematical completed service. This equality uses only
-- the widths and values of the present query.
theorem packetBits_eq (W Q : Nat) (d : Oracle.Data ℝ J) (c : Circuit J)
    (ε : ℝ) (rs : List RatRow) (hrows : RowsRep W c.dag rs)
    (input : Fin J→SignedRatio.Ratio) (z : Fin J→ℝ)
    (hrep : ∀ j,SignedRatio.model (input j)=z j)
    (hfit : ∀ j,SignedRatio.Fits (input j) W) (hz : z∈posOrthant)
    (hs : c.SafeAtZero) (hQ : 1≤Q) (hn : c.size≤Q)
    (hdeg : ∀ j : Fin c.size,c.dag.degrees[j.val]≤Q) :
    packetBits W Q d c ε rs input=adaptiveBits Q d c ε z := by
  unfold packetBits adaptiveBits
  rw [packetUpper_eq W Q c rs hrows input z hrep hfit hz hs hQ hn hdeg,funext hrep]

-- Sketch: insert the equal precision into the physical second
-- packet output equality and read its local derivative list.
theorem packetGradient_eq (W Q : Nat) (d : Oracle.Data ℝ J) (c : Circuit J)
    (ε : ℝ) (rs : List RatRow) (hrows : RowsRep W c.dag rs)
    (input : Fin J→SignedRatio.Ratio) (z : Fin J→ℝ)
    (hrep : ∀ j,SignedRatio.model (input j)=z j)
    (hfit : ∀ j,SignedRatio.Fits (input j) W) (hz : z∈posOrthant)
    (hs : c.SafeAtZero) (hQ : 1≤Q) (hn : c.size≤Q)
    (hdeg : ∀ j : Fin c.size,c.dag.degrees[j.val]≤Q) :
    packetGradient W Q d c ε rs input=adaptiveGradient Q d c ε z := by
  unfold packetGradient
  rw [packetBits_eq W Q d c ε rs hrows input z hrep hfit hz hs hQ hn hdeg]
  let b := adaptiveBits Q d c ε z
  have hb : 1≤b := le_max_left _ _
  funext j
  unfold Rational.gradient adaptiveGradient
  rw [packet_roundedService b W Q c rs hrows input z hrep hfit hz hs hb hQ hn hdeg]
  change signedReal b ((roundedService b c z).gradient.toList.getD j.val default)=_
  have hj : j.val<(roundedService b c z).gradient.toList.length := by simp
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,Vector.getElem_toList]

end BlockFlow.Applications.Circuit.Local.Final
