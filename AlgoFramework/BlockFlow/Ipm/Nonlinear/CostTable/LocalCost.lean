import BlockFlow.Ipm.Nonlinear.CostTable.Rank
import BlockFlow.Core.Problem
import BlockFlow.Gen.Curvature

/-! # Original cost in a materialized local coordinate system

A local load vector extends to the original dimension only in
the mathematical specification. The extension may preserve an
arbitrary base vector outside its own block; cost locality
ensures that the selected original cost is independent of that
choice. This permits gradient proofs at the actual positive
base point without requiring any global computation by an oracle. -/
namespace BlockFlow.Ipm.Nonlinear.CostTable
open Engine BlockFlow.Gen.BinaryRounding Gen.Curvature Finset

variable {J K : Nat} {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key)
    (ranks : Vector Nat J) (hr : RankRep L ranks)

def extract (L : Layout J K) (B : Fin K) (x : Fin J→ℝ) : Fin (width L B)→ℝ :=
  fun l=>x (slot L B l)

noncomputable def replace (B : Fin K) (base : Fin J→ℝ) (u : Fin (width L B)→ℝ) : Fin J→ℝ :=
  fun j=>if hj : key j=B then u (localIndex h ranks hr B j hj) else base j

theorem replace_at (B : Fin K) (base : Fin J→ℝ) (u : Fin (width L B)→ℝ) (l : Fin (width L B)) :
    replace h ranks hr B base u (slot L B l)=u l := by
  unfold replace
  rw [dif_pos (h.belongs B l),localIndex_slot h ranks hr]

theorem replace_extract (B : Fin K) (x : Fin J→ℝ) :
    replace h ranks hr B x (extract L B x)=x := by
  funext j
  unfold replace extract
  by_cases hj : key j=B
  · rw [dif_pos hj,slot_localIndex h ranks hr]
  · rw [dif_neg hj]

-- Sketch: The coordinate test is fixed by the layout and hence
-- each extension entry is a fixed projection or a constant.
theorem replace_differentiable (B : Fin K) (base : Fin J→ℝ) (u : Fin (width L B)→ℝ) :
    DifferentiableAt ℝ (replace h ranks hr B base) u := by
  apply differentiableAt_pi.mpr
  intro j
  unfold replace
  split
  · exact differentiableAt_apply _ _
  · exact differentiableAt_const _

-- Sketch: A local coordinate line varies precisely the single
-- corresponding original coordinate. All other entries remain
-- fixed, by injectivity of the rank lookup or by membership.
theorem replace_line (B : Fin K) (base : Fin J→ℝ) (u : Fin (width L B)→ℝ)
    (l : Fin (width L B)) (t : ℝ) :
    replace h ranks hr B base (u+t • Pi.single l (1:ℝ))=
      replace h ranks hr B base u+t • Pi.single (slot L B l) (1:ℝ) := by
  funext j
  by_cases he : j=slot L B l
  · subst j
    rw [replace_at]
    simp [replace_at h ranks hr]
  · simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne he,smul_eq_mul,mul_zero,add_zero]
    unfold replace
    split
    · rename_i hj
      have hneq : localIndex h ranks hr B j hj≠l := by
        intro hh
        exact he ((slot_localIndex h ranks hr B j hj).symm.trans (congrArg (slot L B) hh))
      simp [hneq]
    · rfl

variable (I : BlockInstance) {L₀ : Layout I.J I.K} (hl : Valid L₀ I.block)
    (rs : Vector Nat I.J) (hr₀ : RankRep L₀ rs)

/-- Original block cost on its own local coordinates. -/
noncomputable def localCost (B : Fin I.K) (u : Fin (width L₀ B)→ℝ) : ℝ :=
  I.cost B (replace hl rs hr₀ B (fun _=>1) u)

theorem localCost_extract (B : Fin I.K) (x : Fin I.J→ℝ) :
    localCost I hl rs hr₀ B (extract L₀ B x)=I.cost B x := by
  unfold localCost
  apply I.cost_local B
  intro j hj
  unfold replace extract
  rw [dif_pos hj,slot_localIndex hl rs hr₀]

-- Sketch: Each other cost block sees only the unchanged base.
-- The selected cost is therefore the extended total cost with
-- those constant terms removed.
theorem localCost_eq (B : Fin I.K) (base : Fin I.J→ℝ) (u : Fin (width L₀ B)→ℝ) :
    localCost I hl rs hr₀ B u=I.totalCost (replace hl rs hr₀ B base u)-∑ b∈univ.erase B,I.cost b base := by
  classical
  have hsel : localCost I hl rs hr₀ B u=I.cost B (replace hl rs hr₀ B base u) := by
    unfold localCost
    apply I.cost_local B
    intro j hj
    simp [replace,hj]
  unfold BlockInstance.totalCost
  rw [← sum_erase_add _ _ (mem_univ B)]
  have hsum : ∑ b∈univ.erase B,I.cost b (replace hl rs hr₀ B base u)=∑ b∈univ.erase B,I.cost b base := by
    apply sum_congr rfl
    intro b hb
    apply I.cost_local b
    intro j hj
    have hne : I.block j≠B := hj ▸ (mem_erase.mp hb).1
    simp [replace,hne]
  rw [hsum,hsel]
  ring

private theorem line_deriv {k : Nat} (C : (Fin k→ℝ)→ℝ) (z : Fin k→ℝ) (l : Fin k)
    (hd : DifferentiableAt ℝ C z) :
    HasDerivAt (fun t : ℝ=>C (z+t • Pi.single l (1:ℝ))) (costGrad C z l) 0 := by
  let e : Fin k→ℝ := Pi.single l 1
  have ha : HasDerivAt (fun t : ℝ=>z+t • e) e 0 := by
    simpa using ((hasDerivAt_id' (x:=(0:ℝ))).smul_const e).const_add z
  have hf : HasFDerivAt C (fderiv ℝ C z) (z+(0:ℝ) • e) := by simpa using hd.hasFDerivAt
  exact hf.comp_hasDerivAt 0 ha

-- Sketch: Compose differentiability of the total cost at the
-- actual base with the affine replacement map. Removing other
-- blocks' constant costs gives differentiability of the local
-- cost. The directional derivative identities then coincide on
-- each corresponding coordinate line.
theorem local_gradient (B : Fin I.K) (x : Fin I.J→ℝ) (hx : DifferentiableAt ℝ I.totalCost x)
    (l : Fin (width L₀ B)) :
    costGrad (localCost I hl rs hr₀ B) (extract L₀ B x) l=costGrad I.totalCost x (slot L₀ B l) := by
  let u := extract L₀ B x
  let C0 := ∑ b∈univ.erase B,I.cost b x
  have hd : DifferentiableAt ℝ I.totalCost (replace hl rs hr₀ B x u) := by
    dsimp only [u]
    rw [replace_extract]
    exact hx
  have hfun : localCost I hl rs hr₀ B=fun w=>I.totalCost (replace hl rs hr₀ B x w)-C0 :=
    funext (localCost_eq I hl rs hr₀ B x)
  have hdloc : DifferentiableAt ℝ (localCost I hl rs hr₀ B) u := by
    rw [hfun]
    exact (hd.comp u (replace_differentiable hl rs hr₀ B x u)).sub_const C0
  have hloc := line_deriv (localCost I hl rs hr₀ B) u l hdloc
  have htot := line_deriv I.totalCost x (slot L₀ B l) hx
  have hline : (fun t : ℝ=>localCost I hl rs hr₀ B (u+t • Pi.single l (1:ℝ)))=
      fun t : ℝ=>I.totalCost (x+t • Pi.single (slot L₀ B l) (1:ℝ))-C0 := by
    funext t
    rw [hfun]
    dsimp only
    rw [replace_line,show replace hl rs hr₀ B x u=x from replace_extract hl rs hr₀ B x]
  rw [hline] at hloc
  exact hloc.unique (htot.sub_const C0)

end BlockFlow.Ipm.Nonlinear.CostTable
