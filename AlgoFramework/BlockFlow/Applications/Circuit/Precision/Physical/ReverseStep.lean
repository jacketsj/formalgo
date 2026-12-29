import BlockFlow.Applications.Circuit.Precision.Physical.ReverseBounds

/-! Local representation theorem for the linked reverse update. It
preserves the live source prefix and the unvisited stored suffix;
only the two addressed cells and a possible gradient entry change.
-/
namespace BlockFlow.Applications.Circuit.Precision.Physical
open Engine Engine.FixedGrid FloatWords

variable {J n : Nat}

theorem read_head_suffix {A : Type} [Inhabited A] (v : Vector A n) (t : A) (tail : List A) :
    Coordinates.read (v.toList++t::tail) n=t := by
  unfold Coordinates.read
  rw [List.getElem?_append_right (by simp)]
  simp

theorem reverse_step (p : ReverseData) (b C U : Nat) (literal : ℝ → Words) (g : Gate J n)
    (v : Vector Words n) (a : Vector Parts n) (z : Vector Parts J) (t : Parts)
    (vt : List Words) (tailA : List Parts)
    (hS : gridScale p.1=scale b) (hC : magnitudeCap p.1=C)
    (hr : gateAt p.1 n=gateRow literal g) (hv : p.2=v.toList++vt)
    (hvalid : ∀ i : Fin n, Valid b v[i.val])
    (ha : ∀ i : Fin n, magnitude a[i.val] ≤ U) (hz : ∀ i : Fin J, magnitude z[i.val] ≤ U)
    (ht : magnitude t ≤ U) (hcap : 3*U ≤ C) :
    let r := backGate b g v a z t
    reverseWrite p (a.toList++t::tailA,z.toList) n=(r.1.toList++t::tailA,r.2.toList) := by
  have hbump (j : Fin J) : bump C z.toList j.val t=(bumpWords z j t).toList := by
    simpa using bump_padded C U U z [] j t hz ht (by omega)
  cases g with
  | input j =>
    simp [reverseWrite,backRequest,applyContrib,hr,gateRow,backEval,backTag,inputContrib,
      adjoint,read_head_suffix,hC,hbump,backGate]
  | constant c hc =>
    simp [reverseWrite,backRequest,applyContrib,hr,gateRow,backEval,backTag,zeroContrib,backGate]
  | add i j =>
    let r := shareWords (scale b,v[i.val],v[j.val])
    have hl := (transfer_magnitude_le (scale b) r t (share_le b _ _ (hvalid i) (hvalid j))).trans ht
    have hh := (transfer_magnitude_le (scale b) (scale b-r) t (Nat.sub_le _ _)).trans ht
    have he := two_bumps C U a (t::tailA) i j _ _ ha hl hh hcap
    simp only [reverseWrite,backRequest,applyContrib,hr,gateRow,backEval,backTag,backOperands,
      zeroContrib,sumContrib,sumTransfers,adjoint,read_head_suffix,hC,hS,hv,read_padded,
      backGate,Nat.reduceEqDiff,if_false,if_true]
    by_cases h : v[i.val].2=0 ∧ v[j.val].2=0
    · simp [h]
    · simp [h]
      exact he
  | mul i j =>
    simp only [reverseWrite,backRequest,applyContrib,hr,gateRow,backEval,backTag,backOperands,
      zeroContrib,mulContrib,adjoint,read_head_suffix,hC,hS,hv,read_padded,
      backGate,Nat.reduceEqDiff,if_false,if_true]
    by_cases h : v[i.val].2=0 ∨ v[j.val].2=0
    · simp [h]
    · simp [h,two_bumps C U a (t::tailA) i j t t ha ht ht hcap]
  | div i j =>
    have hnt : magnitude (negate t) ≤ U := by simpa [magnitude,negate,Nat.add_comm] using ht
    simp only [reverseWrite,backRequest,applyContrib,hr,gateRow,backEval,backTag,backOperands,
      zeroContrib,divContrib,adjoint,read_head_suffix,hC,hS,hv,read_padded,
      backGate,Nat.reduceEqDiff,if_false,if_true]
    by_cases h : v[i.val].2=0
    · simp [h]
    · simp [h,two_bumps C U a (t::tailA) i j t (negate t) ha ht hnt hcap]

theorem reverse_step_cost (p : ReverseData) (b W : Nat) (literal : ℝ → Words) (g : Gate J n)
    (v : Vector Words n) (a : Vector Parts n) (z : Vector Parts J) (t : Parts)
    (vt : List Words) (tailA : List Parts)
    (hS : gridScale p.1=scale b) (hr : gateAt p.1 n=gateRow literal g)
    (hv : p.2=v.toList++vt) (hvalid : ∀ i : Fin n, Valid b v[i.val])
    (ht : magnitude t ≤ 2^W) :
    reverseTickRegion.plan.cost (p,(a.toList++t::tailA,z.toList),n+1) ≤ 22*b+8*W+60 := by
  let q := backRequest p (a.toList++t::tailA,z.toList) n
  have h : backRegion.plan.cost q ≤ 22*b+8*W+56 := by
    cases g with
    | input j =>
      change 1+(if backTag q=0 then 1 else _) ≤ _
      have he : backTag q=0 := by simp [q,backRequest,backTag,hr,gateRow]
      simp [he]
    | constant c hc =>
      change 1+(if backTag q=0 then 1 else 1+(if backTag q=2 then _ else
        1+(if backTag q=3 then _ else 1+(if backTag q=4 then _ else 1)))) ≤ _
      have he : backTag q=1 := by simp [q,backRequest,backTag,hr,gateRow]
      simp [he]
    | add i j | mul i j | div i j =>
      apply back_cost b W q hS
      · simpa [q,backOperands,backRequest,hr,gateRow,hv,read_padded] using hvalid i
      · simpa [q,backOperands,backRequest,hr,gateRow,hv,read_padded] using hvalid j
      · simpa [q,adjoint,backRequest,read_head_suffix] using ht
  let s : ReverseState := (p,(a.toList++t::tailA,z.toList),n+1)
  change 1+backRegion.plan.cost q+finishRegion.plan.cost (backEval q,s) ≤ _
  have hf : finishRegion.plan.cost (backEval q,s) ≤ 3 := by
    change 1+(if (backEval q).1=1 then 1 else 1+(if (backEval q).1=2 then 1 else 1)) ≤ _
    split_ifs <;> omega
  omega

end BlockFlow.Applications.Circuit.Precision.Physical
