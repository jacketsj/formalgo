import BlockFlow.Applications.Circuit.Reverse.Service

/-! # Shared-operand regressions

Both edges of a multiplication or division can refer to the
same stored vertex. These tests inspect the actual reverse
gate service after exact interpretation.
-/
namespace BlockFlow.Applications.Circuit.Reverse

open BlockFlow.Spec

-- The two product contributions must accumulate to six.
example :
    let r := evalExact (backwardGateM (Gate.mul (J := 0) (n := 1) 0 0)
      #v[(3 : ℝ)] #v[(0 : ℝ)] #v[] 1)
    r.1[0] = 6 := by
  have hp := backwardGateM_pair (Gate.mul (J := 0) (n := 1) 0 0)
    #v[3] #v[0] #v[] 1 (fun _ => 1) Fin.elim0
  norm_num [dot,tangent,Fin.sum_univ_one] at hp
  exact hp

-- The numerator and denominator contributions cancel.
example :
    let r := evalExact (backwardGateM (Gate.div (J := 0) (n := 1) 0 0)
      #v[(3 : ℝ)] #v[(0 : ℝ)] #v[] 1)
    r.1[0] = 0 := by
  have hp := backwardGateM_pair (Gate.div (J := 0) (n := 1) 0 0)
    #v[3] #v[0] #v[] 1 (fun _ => 1) Fin.elim0
  norm_num [dot,tangent,Fin.sum_univ_one] at hp
  exact hp

end BlockFlow.Applications.Circuit.Reverse
