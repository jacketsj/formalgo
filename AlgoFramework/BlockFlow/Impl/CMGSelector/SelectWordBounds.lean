import BlockFlow.Impl.CMGSelector.SelectWordExact
import BlockFlow.Impl.CMGSelector.RationalSelectorWidth

/-! # Public guarded width of the physical RST selector

The physical contributions and prefix sums lie on the same
common grids as the represented arithmetic scans. The
constant-depth parameter tape uses the existing public
selector bit envelope, including the far threshold even when
the other branch is eventually selected.
-/

namespace BlockFlow.Impl.CMGSelector.SelectWords

open Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open PrefixWords (mass moment center energySum negativeSum)
open ThresholdAssemble (nearMass massTerm)

variable {n D F M N R k : Nat}

-- Sketch: Add one term at a time on the shared grid, so
-- the denominator is fixed and the magnitude grows only
-- linearly with the number of represented terms.
theorem grid_sum {A : Type} (f : A → ℚ) (xs : List A) {D M : Nat}
    (h : ∀ v ∈ xs, GridBound D M (f v)) : GridBound D (xs.length*M) ((xs.map f).sum) := by
  induction xs with
  | nil => simp only [List.length_nil,zero_mul,List.map_nil,List.sum_nil]; exact GridBound.zero _ _
  | cons v xs ih =>
    have hs := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simpa [Nat.succ_mul,Nat.add_comm] using (h v (by simp)).add hs

-- Sketch: The canonical signed parts and denominator inherit
-- the rational field-width certificate.
theorem guard_width {a : ℚ} {w W : Nat} (h : RatWidth w a) (hw : w ≤ W) :
    Guard.within (2^W) (encode a) := by
  have h' := h.mono hw
  refine ⟨?_,?_⟩
  · rw [encode_magnitude]
    exact h'.1.le.trans (le_max_right _ _)
  · exact h'.2.le.trans (le_max_right _ _)

-- Sketch: The first moment uses grid D*F. Both summed
-- columns have the established public moment magnitude
-- allowance, so the one quotient has width 4b+1.
theorem moment_bounds (d p : Fin n → ℚ) (active : List (Fin n))
    (hd : ∀ v, GridBound D M (d v)) (hp : ∀ v, GridBound F N (p v)) (hlen : active.length ≤ R) :
    ∀ i ≤ active.length,
      GridBound (D*F) (momentMass M N R) (mass d (active.take i)) ∧
      GridBound (D*F) (momentMass M N R) (moment d p (active.take i)) := by
  intro i hi
  let I := momentIncrement M N
  have hg : (active.take i).length*I ≤ momentMass M N R := by
    have hlen' : (active.take i).length ≤ R+1 := (List.length_take_le _ _).trans (hi.trans (hlen.trans (by omega)))
    unfold momentMass
    exact (Nat.mul_le_mul_right _ hlen').trans (Nat.le_add_right _ _)
  exact ⟨(grid_sum d (active.take i) (fun v _ => (hd v).mono (dvd_mul_right _ _) (le_max_left _ _))).mono dvd_rfl hg,
    (grid_sum (fun v => d v*p v) (active.take i) (fun v _ => ((hd v).mul (hp v)).mono dvd_rfl (le_max_right _ _))).mono dvd_rfl hg⟩

-- Sketch: The common centered grid combines the projection
-- and mean grids; both weighted-square sums use its square
-- times the weight grid. Each prefix pays at most one term
-- per active vertex.
theorem energy_bounds (d p : Fin n → ℚ) (μ : ℚ) (active : List (Fin n)) {U H : Nat}
    (hd : ∀ v, GridBound D M (d v)) (hp : ∀ v, GridBound F N (p v)) (hμ : GridBound U H μ)
    (hlen : active.length ≤ R) :
    (∀ v, GridBound (centerGrid F U) (N+H) (p v-μ)) ∧
    (∀ v, GridBound ((centerGrid F U)^2) ((N+H)^2) ((p v-μ)^2)) ∧
    (∀ v, GridBound (energyGrid D F U) (energyTerm M N H) (d v*(p v-μ)^2)) ∧
    (∀ i ≤ active.length, GridBound (energyGrid D F U) (energyMass M N H R) (energySum d p μ (active.take i)) ∧
      GridBound (energyGrid D F U) (energyMass M N H R) (negativeSum d p μ (active.take i))) := by
  have hq (v : Fin n) : GridBound (centerGrid F U) (N+H) (p v-μ) :=
    ((hp v).mono (dvd_mul_right _ _) le_rfl).sub (hμ.mono (dvd_mul_left _ _) le_rfl)
  have hs (v : Fin n) : GridBound ((centerGrid F U)^2) ((N+H)^2) ((p v-μ)^2) := by
    simpa [pow_two] using (hq v).mul (hq v)
  have hw (v : Fin n) : GridBound (energyGrid D F U) (energyTerm M N H) (d v*(p v-μ)^2) := by
    simpa [energyGrid,energyTerm,Nat.mul_comm] using (hd v).mul (hs v)
  refine ⟨hq,hs,hw,?_⟩
  intro i hi
  have hl : (active.take i).length ≤ R+1 := (List.length_take_le _ _).trans (hi.trans (hlen.trans (by omega)))
  have hm : (active.take i).length*energyTerm M N H ≤ energyMass M N H R := by
    unfold energyMass
    have h := Nat.mul_le_mul_right (energyTerm M N H) hl
    omega
  exact ⟨(grid_sum _ _ (fun v _ => hw v)).mono dvd_rfl hm,
    (grid_sum _ _ (fun v _ => by split; exact hw v; exact GridBound.zero _ _)).mono dvd_rfl hm⟩

-- Sketch: The public selector envelope bounds every input,
-- moment, centered square, and energy prefix. Its spare
-- constant factor covers the fixed threshold tape and the
-- independently bounded near-mass prefixes.
set_option maxHeartbeats 2000000 in
theorem fits_grid (d p : Fin n → ℚ) (active : List (Fin n))
    (hd : ∀ v, GridBound D M (d v)) (hp : ∀ v, GridBound F N (p v))
    (hD : 0 < D) (hF : 0 < F) (hDb : D ≤ 2^k) (hFb : F ≤ 2^k)
    (hMb : M ≤ 2^k) (hNb : N ≤ 2^k) (hlen : active.length ≤ R) (hRb : R ≤ 2^k) :
    Fits (2^(selectorBits k)) d p active := by
  let W := selectorBits k
  let b := 5*k+3
  let u := 4*b+1
  let e := 5*k+4*u+8
  let μ := center d p active
  have hmw : gridWidth (D*F) (momentMass M N R) ≤ b := momentWidth_le hDb hFb hMb hNb hRb
  have hm := moment_bounds d p active hd hp hlen
  have hmom : RatWidth b (moment d p active) := by
    simpa only [List.take_length] using (gridWidth_of (hm active.length le_rfl).2 (Nat.mul_pos hD hF)).mono hmw
  have hmass : RatWidth b (mass d active) := by
    simpa only [List.take_length] using (gridWidth_of (hm active.length le_rfl).1 (Nat.mul_pos hD hF)).mono hmw
  have hμ : RatWidth u μ := (hmom.div hmass).mono (by unfold u; omega)
  have hμden : μ.den ≤ 2^u := hμ.2.le
  have hμg := width_grid hμ
  have hew : gridWidth (energyGrid D F μ.den) (energyMass M N (2^u) R) ≤ e :=
    energyWidth_le hDb hFb hμden hMb hNb le_rfl hRb (by omega)
  obtain ⟨hc,hs,hw,he⟩ := energy_bounds d p μ active hd hp hμg hlen
  have hC : 0 < centerGrid F μ.den := Nat.mul_pos hF μ.den_pos
  have hE : 0 < energyGrid D F μ.den := by unfold energyGrid; positivity
  have hce : centerGrid F μ.den ∣ energyGrid D F μ.den := by
    unfold energyGrid; rw [pow_two]; exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hse : (centerGrid F μ.den)^2 ∣ energyGrid D F μ.den := dvd_mul_right _ _
  have hQ : RatWidth e (total d p active) := by simpa only [total,μ,List.take_length] using
    (gridWidth_of (he active.length le_rfl).1 hE).mono hew
  have hdw (v : Fin n) : RatWidth (2*k+1) (d v) := ((hd v).width hD hDb hMb).mono (by omega)
  have hpw (v : Fin n) : RatWidth (2*k+1) (p v) := ((hp v).width hF hFb hNb).mono (by omega)
  have h2 : RatWidth 4 (2:ℚ) := by unfold RatWidth; decide
  have h9 : RatWidth 4 (9:ℚ) := by unfold RatWidth; decide
  have h94 : RatWidth 4 ((9:ℚ)/4) := by norm_num [RatWidth,Rat.div_def,Rat.num_intCast,Rat.den_intCast]
  have hhalfQ := hQ.div h2
  have hhalfS := hmass.div h2
  have hden := h9.mul hmass
  have hrad := hQ.div hden
  have ht := h94.mul hrad
  have hMass := gridWidth_le_bits hDb (bits_mul_le hRb hMb)
  have hnear (i : Nat) (hi : i ≤ active.length) : GridBound D (R*M)
      (nearMass d p μ (radius d p active) (reflect d p active) (active.take i)) := by
    apply (grid_sum _ _ (fun v _ => by unfold massTerm; split; exact hd v; exact GridBound.zero _ _)).mono dvd_rfl
    exact Nat.mul_le_mul_right M ((List.length_take_le _ _).trans (hi.trans hlen))
  have hpfx : PrefixWords.Fits (2^W) d p active := by
    refine ⟨fun v _ => guard_width (hdw v) (by simp only [W,selectorBits]; omega),
      fun v _ => guard_width (hpw v) (by simp only [W,selectorBits]; omega),
      fun v _ => guard_width ((hdw v).mul (hpw v)) (by simp only [W,selectorBits]; omega),?_,
      guard_width hμ (by simp only [W,selectorBits,u,b]; omega),?_,?_,?_,?_⟩
    · intro i hi
      exact ⟨guard_width (gridWidth_of (hm i hi).1 (Nat.mul_pos hD hF)) (hmw.trans (by simp only [W,selectorBits,b]; omega)),
        guard_width (gridWidth_of (hm i hi).2 (Nat.mul_pos hD hF)) (hmw.trans (by simp only [W,selectorBits,b]; omega))⟩
    · intro v hv
      have hM : N+2^u ≤ energyMass M N (2^u) R := by unfold energyMass; omega
      exact guard_width (gridWidth_of ((hc v).mono hce hM) hE) (hew.trans (by simp only [W,selectorBits,e,u,b]; omega))
    · intro v hv
      have hM : (N+2^u)^2 ≤ energyMass M N (2^u) R := by unfold energyMass; omega
      exact guard_width (gridWidth_of ((hs v).mono hse hM) hE) (hew.trans (by simp only [W,selectorBits,e,u,b]; omega))
    · intro v hv
      have hM : energyTerm M N (2^u) ≤ energyMass M N (2^u) R := by
        unfold energyMass
        have := Nat.mul_le_mul_right (energyTerm M N (2^u)) (show 1 ≤ R+1 by omega)
        omega
      exact guard_width (gridWidth_of ((hw v).mono dvd_rfl hM) hE) (hew.trans (by simp only [W,selectorBits,e,u,b]; omega))
    · intro i hi
      exact ⟨guard_width (gridWidth_of (he i hi).1 hE) (hew.trans (by simp only [W,selectorBits,e,u,b]; omega)),
        guard_width (gridWidth_of (he i hi).2 hE) (hew.trans (by simp only [W,selectorBits,e,u,b]; omega))⟩
  refine ⟨hpfx,guard_width h2 (by simp only [W,selectorBits]; omega),guard_width h9 (by simp only [W,selectorBits]; omega),
    guard_width h94 (by simp only [W,selectorBits]; omega),guard_width hhalfQ (by simp only [W,selectorBits,e,u,b]; omega),
    guard_width hhalfS (by simp only [W,selectorBits,b]; omega),guard_width hden (by simp only [W,selectorBits,b]; omega),
    guard_width hrad (by simp only [W,selectorBits,e,u,b]; omega),guard_width ht (by simp only [W,selectorBits,e,u,b]; omega),?_⟩
  intro i hi
  exact guard_width (gridWidth_of (hnear i hi) hD) (hMass.trans (by simp only [W,selectorBits]; omega))

end BlockFlow.Impl.CMGSelector.SelectWords
