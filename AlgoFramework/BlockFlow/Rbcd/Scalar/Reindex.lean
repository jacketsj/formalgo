import BlockFlow.Rbcd.Scalar.Data
import BlockFlow.Rbcd.ReindexE

/-! The scalar barrier representation and its coefficient interval are
unchanged by renumbering a saddle system. -/

namespace BlockFlow.Rbcd.ScalarData

open SaddleSystem

variable {S : SaddleSystem} (a : ScalarData S)

/-- Transport the rational scalar form to the solver's explicit indices. -/
def reindexE {N p q : ℕ} (eN : Fin S.N ≃ Fin N) (ep : Fin S.p ≃ Fin p)
    (eq : Fin S.q ≃ Fin q) : ScalarData (S.reindexE eN ep eq) where
  h := a.h
  B c := a.B (eN.symm c)
  h_pos := a.h_pos
  B_pos c := a.B_pos (eN.symm c)
  lo_eq c := a.lo_eq (eN.symm c)
  F_eq := by
    intro r hr c
    have hdom := (SaddleSystem.reindexE_dom eN ep eq r).mp hr
    change S.F (fun j => r (eN j)) (eN.symm c) =
      S.F (fun j => (0 : Fin N → ℝ) (eN j)) (eN.symm c) + a.B (eN.symm c) -
        a.B (eN.symm c) / (1 + a.h * r c)
    rw [a.F_eq _ hdom, eN.apply_symm_apply]
    rfl

theorem Bounds.reindexE {Bmin Bmax : ℝ} (hb : a.Bounds Bmin Bmax)
    {N p q : ℕ} (eN : Fin S.N ≃ Fin N) (ep : Fin S.p ≃ Fin p)
    (eq : Fin S.q ≃ Fin q) : (a.reindexE eN ep eq).Bounds Bmin Bmax :=
  ⟨hb.min_pos, hb.max_nonneg, fun c => hb.lower (eN.symm c),
    fun c => hb.upper (eN.symm c)⟩

end BlockFlow.Rbcd.ScalarData
