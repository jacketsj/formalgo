import BlockFlow.Applications.Circuit.Precision.Physical.ReverseStep
import BlockFlow.Applications.Circuit.Precision.FiniteWork

/-! The physical reverse controller refines the intrinsic normalized
reverse evaluator while retaining the padded suffix of its banks.
The weighted live mass invariant supplies both the scalar quotient
budget and sufficient capacity for sequential addressed updates.
-/
namespace BlockFlow.Applications.Circuit.Precision.Physical
open Engine Engine.FixedGrid FloatWords

variable {J n : Nat}

theorem vector_last_list {A : Type} (v : Vector A (n+1)) :
    v.toList=v.pop.toList++[v[n]] := by
  rw [← Vector.toList_push]
  exact congrArg Vector.toList (Vector.push_pop_back v).symm

theorem live_word_bound (b W : Nat) (M : ℝ) (a : Parts) (hc : canonical a)
    (ha : |Engine.FixedGrid.value (scale b) a| ≤ M) (hW : (scale b : ℝ)*M ≤ 2^W) :
    magnitude a ≤ 2^W := by
  have h : (magnitude a : ℝ) ≤ (2:ℝ)^W := by
    rw [grid_magnitude b _ hc]
    exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans hW
  exact_mod_cast h

-- Sketch: The state consists of an intrinsic live prefix and
-- a retained suffix. The mass bound supplies a cap for both updates,
-- the exact local step passes the prefix invariant to the predecessor,
-- and its measured charge is added before the recursive call.
theorem reverse_prefix (p : ReverseData) (b C W : Nat) (M : ℝ) (literal : ℝ → Words)
    (d : DAG J n) (v : Vector Words n) (a : Vector Parts n) (z : Vector Parts J)
    (vt : List Words) (tailA : List Parts)
    (hS : gridScale p.1=scale b) (hC : magnitudeCap p.1=C) (hcap : 3*2^W ≤ C)
    (hr : ∀ i : Fin n, gateAt p.1 i.val=Coordinates.read (rows literal d) i.val)
    (hvs : p.2=v.toList++vt) (hv : ∀ i : Fin n, Valid b v[i.val])
    (ha : CanonicalVector a) (hz : CanonicalVector z)
    (hW : (scale b : ℝ)*M ≤ 2^W)
    (htrace : Routes.TraceMass (gridRound b) M (routes (gridRound b) d (v.map (real b)))
      d.degrees (a.map (Engine.FixedGrid.value (scale b))) (z.map (Engine.FixedGrid.value (scale b)))) :
    let s : ReverseState := (p,(a.toList++tailA,z.toList),n)
    (Countdown.run Scan.flag reverseTick n s).2.1.2=(backwardWords b d v a z).toList ∧
      Countdown.charge Scan.flag reverseTick reverseTickRegion.plan.cost n s ≤
        n*(22*b+8*W+62)+1 := by
  induction d generalizing z vt tailA with
  | empty => simp [Countdown.run,Countdown.charge,backwardWords]
  | @snoc n d g ih =>
    let rest := backGate b g v.pop a.pop z a[n]
    have hvr : ∀ i : Fin n, Valid b v.pop[i.val] := by
      intro i
      exact (Vector.getElem_pop (xs := v) (i := i.val) (by omega)) ▸ hv i.castSucc
    have har : CanonicalVector a.pop := by
      intro i
      exact (Vector.getElem_pop (xs := a) (i := i.val) (by omega)) ▸ ha i.castSucc
    have haB : ∀ i : Fin (n+1), magnitude a[i.val] ≤ 2^W := by
      intro i
      apply live_word_bound b W M _ (ha i) _ hW
      simpa only [Vector.getElem_map] using Routes.TraceMass.adjoint _ _ _ _ _ _ htrace (fun j => ((d.snoc g).degree_bounds j).1) i
    have hzB : ∀ j : Fin J, magnitude z[j.val] ≤ 2^W := by
      intro j
      apply live_word_bound b W M _ (hz j) _ hW
      simpa only [Vector.getElem_map] using Routes.TraceMass.gradient _ _ _ _ _ _ htrace j
    have harB : ∀ i : Fin n, magnitude a.pop[i.val] ≤ 2^W := by
      intro i
      exact (Vector.getElem_pop (xs := a) (i := i.val) (by omega)) ▸ haB i.castSucc
    have hrs : gateAt p.1 n=gateRow literal g := by
      have e := hr (Fin.last n)
      have he : (rows literal d).length=n := rows_length _ _
      rw [rows_snoc] at e
      simpa [← he,read_append_last] using e
    have hr' : ∀ i : Fin n, gateAt p.1 i.val=Coordinates.read (rows literal d) i.val := by
      intro i
      have e := hr i.castSucc
      rw [rows_snoc,read_append_left _ _ _ (by simpa [rows_length] using i.isLt)] at e
      exact e
    have hvs' : p.2=v.pop.toList++v[n]::vt := by
      rw [hvs,vector_last_list,List.append_assoc]
      rfl
    have ht : magnitude a[n] ≤ 2^W := haB (Fin.last n)
    have hstep := reverse_step p b C (2^W) literal g v.pop a.pop z a[n] (v[n]::vt) tailA
      hS hC hrs hvs' hvr harB hzB ht hcap
    have hprice := reverse_step_cost p b W literal g v.pop a.pop z a[n] (v[n]::vt) tailA
      hS hrs hvs' hvr ht
    have hcan := backGate_canonical b g v.pop a.pop z a[n] har hz
    have hgate := backGate_exact b g v.pop hvr a.pop z a[n]
    have hpop : ((d.snoc g).degrees).pop=d.degrees := by simp [DAG.degrees]
    simp only [routes,Routes.TraceMass,← Vector.map_pop,Vector.getElem_map,hpop] at htrace
    have htrace' : Routes.TraceMass (gridRound b) M (routes (gridRound b) d (v.pop.map (real b)))
        d.degrees (rest.1.map (Engine.FixedGrid.value (scale b)))
        (rest.2.map (Engine.FixedGrid.value (scale b))) := by
      exact Eq.mpr (congrArg₂
        (Routes.TraceMass (gridRound b) M (routes (gridRound b) d (v.pop.map (real b))) d.degrees)
        hgate.1 hgate.2) htrace.2
    have hind := ih v.pop rest.1 rest.2 (v[n]::vt) (a[n]::tailA) hr' hvs' hvr hcan.1 hcan.2 htrace'
    have hnext : reverseTick (p,(a.toList++tailA,z.toList),n+1)=
        (p,(rest.1.toList++a[n]::tailA,rest.2.toList),n) := by
      simp only [reverseTick,Scan.reverseTick,Nat.add_sub_cancel]
      rw [vector_last_list,List.append_assoc]
      exact congrArg (fun r => (p,r,n)) hstep
    constructor
    · simpa only [Countdown.run,Scan.flag,if_true,hnext,backwardWords] using hind.1
    · simp only [Countdown.charge,Scan.flag,if_true,hnext]
      have hb : reverseTickRegion.plan.cost (p,(a.toList++tailA,z.toList),n+1) ≤ 22*b+8*W+60 := by
        rw [vector_last_list,List.append_assoc]
        exact hprice
      nlinarith only [hb,hind.2]

end BlockFlow.Applications.Circuit.Precision.Physical
