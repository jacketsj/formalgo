import BlockFlow.Applications.Circuit.Precision.FloatBackward
import BlockFlow.Applications.Circuit.Precision.Live

/-! Scalar work of the finite reverse pass. The fixed allowance
covers the local gate test, complement and two exact signed
updates. A sum additionally charges its compiled share and two
signed software-quotient transfers. The live weighted mass
invariant bounds every transfer numerator before arithmetic.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid

variable {J n : Nat}

def backGateBill (b : Nat) (g : Gate J n) (v : Vector Words n) (t : Parts) : Nat :=
  4+match g with
    | .add i j =>
      if v[i.val].2=0 ∧ v[j.val].2=0 then 0 else
        let p := shareWords (scale b,v[i.val],v[j.val])
        shareWork (scale b,v[i.val],v[j.val])+
          ofRatioWork (p,t,scale b)+ofRatioWork (scale b-p,t,scale b)
    | _ => 0

theorem gate_back_bill (b W : Nat) (g : Gate J n) (v : Vector Words n)
    (hv : ∀ i : Fin n, Valid b v[i.val]) (t : Parts) (ht : magnitude t ≤ 2^W) :
    backGateBill b g v t ≤ 22*b+8*W+51 := by
  cases g with
  | input j => simp [backGateBill]
  | constant a ha => simp [backGateBill]
  | mul i j => simp [backGateBill]
  | div i j => simp [backGateBill]
  | add i j =>
    let p := shareWords (scale b,v[i.val],v[j.val])
    have hp : p ≤ scale b := share_le b _ _ (hv i) (hv j)
    have h1 := share_work_bits b v[i.val] v[j.val] (hv i) (hv j)
    have h2 := transfer_work_bits b W t p hp ht
    have h3 := transfer_work_bits b W t (scale b-p) (Nat.sub_le _ _) ht
    simp only [backGateBill]
    split
    · omega
    · change 4+ (shareWork (scale b,v[i.val],v[j.val])+ofRatioWork (p,t,scale b)+
        ofRatioWork (scale b-p,t,scale b)) ≤ _
      omega

def backwardBill (b : Nat) :
    {n : Nat} → DAG J n → Vector Words n → Vector Parts n → Vector Parts J → Nat
  | _, .empty, _, _, _ => 0
  | _, .snoc (n := n) d g, v, a, z =>
    let r := backGate b g v.pop a.pop z a[n]
    backGateBill b g v.pop a[n]+backwardBill b d v.pop r.1 r.2

-- Sketch: The mass trace bounds the consumed adjoint, so canonical
-- signed words fit the assumed numerator width. Exact interpretation
-- of the gate and canonicality preserve all premises for the suffix.
theorem backward_bill_bound (b W : Nat) (M : ℝ) (d : DAG J n)
    (v : Vector Words n) (hv : ∀ i : Fin n, Valid b v[i.val])
    (a : Vector Parts n) (z : Vector Parts J)
    (ha : CanonicalVector a) (hz : CanonicalVector z)
    (hM : (scale b : ℝ)*M ≤ 2^W)
    (htrace : Routes.TraceMass (gridRound b) M
      (routes (gridRound b) d (v.map (real b))) d.degrees
      (a.map (Engine.FixedGrid.value (scale b))) (z.map (Engine.FixedGrid.value (scale b)))) :
    backwardBill b d v a z ≤ n*(22*b+8*W+51) := by
  induction d generalizing z with
  | empty => simp [backwardBill]
  | @snoc n d g ih =>
    let p := routes (gridRound b) (d.snoc g) (v.map (real b))
    let A := a.map (Engine.FixedGrid.value (scale b))
    let Z := z.map (Engine.FixedGrid.value (scale b))
    have hta := Routes.TraceMass.adjoint p (d.snoc g).degrees A Z (gridRound b) M htrace
      (fun i => ((d.snoc g).degree_bounds i).1) (Fin.last n)
    have hta' : |Engine.FixedGrid.value (scale b) a[n]| ≤ M := by
      simpa [A] using hta
    have hm : magnitude a[n] ≤ 2^W := by
      have h : (magnitude a[n] : ℝ) ≤ (2:ℝ)^W := by
        have hc0 : canonical a[n] := ha (Fin.last n)
        rw [grid_magnitude b a[n] hc0]
        exact (mul_le_mul_of_nonneg_left hta' (Nat.cast_nonneg _)).trans hM
      exact_mod_cast h
    have hv' : ∀ i : Fin n, Valid b v.pop[i.val] := by
      intro i
      exact (Vector.getElem_pop (xs := v) (i := i.val) (by omega)) ▸ hv i.castSucc
    have ha' : CanonicalVector a.pop := by
      intro i
      exact (Vector.getElem_pop (xs := a) (i := i.val) (by omega)) ▸ ha i.castSucc
    let r := backGate b g v.pop a.pop z a[n]
    have hc := backGate_canonical b g v.pop a.pop z a[n] ha' hz
    have hstep := backGate_exact b g v.pop hv' a.pop z a[n]
    have hpop : ((d.snoc g).degrees).pop = d.degrees := by simp [DAG.degrees]
    simp only [routes,Routes.TraceMass,← Vector.map_pop,Vector.getElem_map,hpop] at htrace
    have hp : Routes.TraceMass (gridRound b) M (routes (gridRound b) d (v.pop.map (real b)))
        d.degrees (r.1.map (Engine.FixedGrid.value (scale b))) (r.2.map (Engine.FixedGrid.value (scale b))) := by
      exact Eq.mpr (congrArg₂
        (Routes.TraceMass (gridRound b) M (routes (gridRound b) d (v.pop.map (real b))) d.degrees)
        hstep.1 hstep.2) htrace.2
    have ht := ih v.pop hv' r.1 r.2 hc.1 hc.2 hp
    have hb := gate_back_bill b W g v.pop hv' a[n] hm
    change backGateBill b g v.pop a[n]+backwardBill b d v.pop r.1 r.2 ≤ _
    nlinarith only [ht,hb]

end BlockFlow.Applications.Circuit.Precision.FloatWords
