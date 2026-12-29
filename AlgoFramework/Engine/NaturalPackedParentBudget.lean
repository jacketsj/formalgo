import Engine.NaturalPackedParentWork

/-! Linear selected-volume allowance for the complete physical
parent materializer. Both sparse ordering passes have a uniform
logarithmic key bound in the fixed graph and cut universe. -/
namespace Engine.NaturalPackedParent

open Engine Engine.Library

def keyPrice (n u : Nat) : Nat := ((u+1)*(n+3)).log2+1

def localCoefficient (n u L : Nat) : Nat := 300*(L+1)*(keyPrice n u+1)

theorem keyBound_le (x : Input) :
    NaturalParentCuts.keyBound (cutInput x) ≤ (u x+1)*(n x+3) := by
  change u x*(size x+3)+(size x+3) ≤ _
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_left ..) _)

theorem work_le_selected (x : Input) (L : Nat)
    (hcut : NaturalParentCuts.volume (cutInput x) ≤ L*active x) :
    work x ≤ localCoefficient (n x) (u x) L*
      (1+active x+NaturalParentEdges.volume (edgeInput x)) := by
  let J := keyPrice (n x) (u x)
  let a := active x
  let e := NaturalParentEdges.volume (edgeInput x)
  let v := NaturalParentCuts.volume (cutInput x)
  have hkey : (NaturalParentCuts.keyBound (cutInput x)).log2+1 ≤ J := by
    unfold J keyPrice
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.add_le_add_right (Nat.log_mono_right (keyBound_le x)) _
  have hu : u x ≤ (u x+1)*(n x+3) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hU : (u x).log2+1 ≤ J := by
    unfold J keyPrice
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.add_le_add_right (Nat.log_mono_right hu) _
  have h1 := Nat.mul_le_mul hkey (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hcut) 18)
  have h2 := Nat.mul_le_mul hU (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hcut) 18)
  have hwork : work x = 9*e+((NaturalParentCuts.keyBound (cutInput x)).log2+1)*(5*v+18)+
      ((u x).log2+1)*(5*v+18)+42*v+47*a+183 := by
    unfold work NaturalParentCuts.fullWork NaturalParentCuts.work
    change 9*e+(((NaturalParentCuts.keyBound (cutInput x)).log2+1)*(5*v+18)+
      ((u x).log2+1)*(5*v+18)+36*v+14*a+100+6*v+33)+33*a+50 = _
    ring
  change ((NaturalParentCuts.keyBound (cutInput x)).log2+1)*(5*v+18) ≤ J*(5*(L*a)+18) at h1
  change ((u x).log2+1)*(5*v+18) ≤ J*(5*(L*a)+18) at h2
  rw [hwork]
  calc
    _ ≤ 9*e+2*J*(5*(L*a)+18)+42*(L*a)+47*a+183 := by
      have hv : v ≤ L*a := hcut
      rw [show 2*J*(5*(L*a)+18)=J*(5*(L*a)+18)+J*(5*(L*a)+18) by ring]
      omega
    _ ≤ 300*(L+1)*(J+1)*(1+a+e) := by
      ring_nf
      omega
    _ = _ := rfl

end Engine.NaturalPackedParent
