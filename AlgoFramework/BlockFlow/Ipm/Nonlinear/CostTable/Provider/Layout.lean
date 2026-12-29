import BlockFlow.Ipm.Nonlinear.CostTable.SaddleProvider
import BlockFlow.Ipm.Nonlinear.Cache.AxisLayout

/-!
# Whole saddle-block layout

Flow and slack keys have singleton fibers. A load key uses the
prepared local group order. These explicit indices are shared by
the selected F callback and the physical dense solver axes.
-/
namespace BlockFlow.Ipm.Nonlinear.CostTable.Provider
open Engine Saddle Rbcd BlockSolver Oracle

variable {I : BlockInstance} {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

abbrev Key (I : BlockInstance) := Fin I.m ⊕ Fin I.m ⊕ Fin I.K

/-- Native saddle index of an original block key. -/
noncomputable def keyIndex (key : Key I) : Fin (sys).q := eB key

-- Sketch: The block decoder is the inverse of the native encoder.
theorem blockAt_keyIndex (key : Key I) : blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ (keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ key) = key := by
  unfold blockAt keyIndex
  rw [Equiv.symm_apply_apply]

-- Sketch: Conversely encoding a decoded index returns the original index.
theorem keyIndex_blockAt (i : Fin (sys).q) : keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ (blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i) = i := by
  unfold blockAt keyIndex
  rw [Equiv.apply_symm_apply]

/-- Singleton fiber index at a key with exactly one original coordinate. -/
noncomputable def singletonIndex (u : I.Coord)
    (hu : ∀ u', blkOf I u' = blkOf I u → u'=u) :
    Fiber sys (keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ (blkOf I u)) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨eC u, by
    change eB (blkOf I ((eC).symm (eC u))) = _
    rw [Equiv.symm_apply_apply]
    rfl⟩
  left_inv c := by
    apply Subtype.ext
    have hk := fiber_key (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ _ c
    rw [blockAt_keyIndex] at hk
    have hc := hu _ hk
    change eC u = c.val
    exact (congrArg (eC) hc.symm).trans (Equiv.apply_symm_apply _ _)
  right_inv c := Subsingleton.elim _ _

/-- The singleton flow fiber. -/
noncomputable def flowIndex (e : Fin I.m) : Fiber sys (keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ (.inl e)) ≃ Fin 1 :=
  singletonIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ (.inl e) (by
    intro u hu
    rcases u with f|f|j <;> simpa [blkOf] using hu)

/-- The singleton slack fiber. -/
noncomputable def slackIndex (e : Fin I.m) : Fiber sys (keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ (.inr (.inl e))) ≃ Fin 1 :=
  singletonIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ (.inr (.inl e)) (by
    intro u hu
    rcases u with f|f|j <;> simpa [blkOf] using hu)

/-- A local fiber representation and its coordinate count. -/
structure Frame (S : SaddleSystem) (i : Fin S.q) where
  size : ℕ
  index : Fiber S i ≃ Fin size

-- Sketch: Both the explicit index and the mathematical fiber count
-- enumerate the same subtype.
theorem Frame.size_eq {S : SaddleSystem} {i : Fin S.q} (a : Frame S i) : a.size = S.blockDim i := by
  have h := Fintype.card_congr a.index
  simp only [Fintype.card_fin] at h
  rw [← h]
  simp [Fiber,SaddleSystem.blockDim,Fintype.card_subtype]

variable {L : Layout I.J I.K} (hl : Valid L I.block) (ranks : Vector Nat I.J) (hr : RankRep L ranks)

/-- Original key dispatch, with no load-coordinate scan. -/
noncomputable def frameKey : (key : Key I) → Frame sys (keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ key)
  | .inl e => ⟨1,flowIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ e⟩
  | .inr (.inl e) => ⟨1,slackIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ e⟩
  | .inr (.inr B) => ⟨width L B,loadFiberIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr B⟩

/-- A frame for every native saddle block. -/
noncomputable def frame (i : Fin (sys).q) : Frame sys i :=
  keyIndex_blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i ▸ frameKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr (blockAt (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ i)

-- Sketch: Transporting a dependent result along the translated
-- key equality agrees with applying it at the new key.
theorem transport_key {A B : Type} (e : A → B) {P : B → Type}
    (f : ∀ a, P (e a)) {a b : A} (h : a=b) :
    (congrArg e h ▸ f a) = f b := by cases h; rfl

-- Sketch: At an encoded key the round-trip transport is the identity.
theorem frame_key (key : Key I) :
    frame (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr (keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ key) =
      frameKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr key := by
  unfold frame
  exact transport_key (keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ) (frameKey (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr)
    (blockAt_keyIndex (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ key)

/-- The physical dense axis layout uses the same member order. -/
noncomputable def axis (i : Fin (sys).q) : Arithmetic.Layout sys i :=
  Cache.layoutFromIndex (frame (eC := eC) (eP := eP) (eB := eB) (y:=y) hyp hτ hl ranks hr i).index

end BlockFlow.Ipm.Nonlinear.CostTable.Provider
