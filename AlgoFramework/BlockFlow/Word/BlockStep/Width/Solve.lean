import BlockFlow.Word.BlockStep.Width.Probe

/-! The search loop and the final width budget. -/

namespace BlockFlow.Word.BlockStep.Width

open Engine Engine.FixedGrid Engine.SignedRatio
open Engine.RationalWords (encode decode)
open BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Rbcd.Ellipsoid.Solver
open BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Word.Eval
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision

variable {W : ℕ}

/-- Every center and shape entry has width `F`, and all of them share one
denominator of at most `F` bits. -/
def FrameW {n : ℕ} (F : ℕ) (s : Dense.Frame ℚ n) : Prop :=
  (∀ i, RatWidth F (s.1 i)) ∧ (∀ i j, RatWidth F (s.2 i j)) ∧
    ∃ D, 0 < D ∧ D ≤ 2 ^ F ∧ (∀ i, Denom D (s.1 i)) ∧ ∀ i j, Denom D (s.2 i j)

/-- The clamp and regrid bound every entry, whatever the cut returned. -/
theorem project_frame {n G K w : ℕ} (s : Dense.Frame ℚ n) (hG : G ≤ 2 ^ w) (hK : K ≤ 2 ^ w)
    (hn : n ≤ 2 ^ w + 2) : FrameW (frameW w) (projectRat G (clampFrame K s)) := by
  have hclamp : ∀ a : ℚ, |((clampQ K a : ℚ) : ℝ)| ≤ (K : ℝ) := by
    intro a
    have h : |clampQ K a| ≤ (K : ℚ) := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by have : (0:ℚ) ≤ K := Nat.cast_nonneg _; linarith)
        (min_le_left _ _)⟩
    exact_mod_cast h
  have htr : ∀ (y : ℝ) (c : ℕ), |y| ≤ c * (K : ℝ) →
      magnitude (truncateReal G y) ≤ c * (G * K) := by
    intro y c hy
    rw [truncateReal_magnitude]
    refine Nat.floor_le_of_le ?_
    have := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) G)
    push_cast
    linarith
  have hGK : G * K ≤ 2 ^ (2 * w) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul hG hK
  have hbig : 4 * (G * K) + n ≤ 2 ^ (2 * w + 4) := by
    rw [pow_add]
    have h1 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right two_pos (by omega)
    have h2 : 0 < 2 ^ (2 * w) := pow_pos two_pos _
    omega
  have hGb : G ≤ 2 ^ (2 * w + 4) := hG.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hdec : ∀ p : Parts, magnitude p ≤ 2 ^ (2 * w + 4) → RatWidth (frameW w) (decode (p, G)) :=
    fun p hp => w_decode (a := (p, G)) ⟨hp, hGb⟩
  have he : projectRat G (clampFrame K s) = decodeRat G
      (frameWords G (gamma n) (realFrame (clampFrame K s))) := by
    rw [projectRat, projectWords_eq, ratioFrame_packRat]
  rw [he]
  have hden : ∀ p : Parts, Denom (max G 1) (decode (p, G)) := by
    intro p
    rw [RationalWords.decode_eq]
    exact denom_int_div _ _
  refine ⟨fun i => hdec _ ?_, fun i j => hdec _ ?_, max G 1, by omega,
    max_le (hG.trans (Nat.pow_le_pow_right two_pos (by unfold frameW; omega)))
      Nat.one_le_two_pow, fun _ => hden _, fun _ _ => hden _⟩
  · have h := htr ((clampFrame K s).1 i : ℝ) 1 (by simpa [clampFrame] using hclamp (s.1 i))
    exact h.trans (by omega)
  · have hγ : (1 + gamma n) ^ 2 ≤ 4 := by
      have h0 : 0 ≤ gamma n := by unfold gamma; positivity
      have h1 : gamma n ≤ 1 := by
        unfold gamma
        rw [div_le_one (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have h := htr ((1 + gamma n) ^ 2 * ((clampFrame K s).2 i j : ℝ)) 4 (by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      push_cast
      exact mul_le_mul hγ (by simpa [clampFrame] using hclamp (s.2 i j)) (abs_nonneg _)
        (by norm_num))
    have hdiag : magnitude (diagonalWord i j) ≤ n := by
      unfold diagonalWord magnitude
      split <;> simp
    have hadd : ∀ p q : Parts, magnitude (add p q) ≤ magnitude p + magnitude q := by
      intro p q
      simp only [add, magnitude, FixedGrid.normalize]
      omega
    exact (hadd _ _).trans ((Nat.add_le_add h hdiag).trans hbig)

theorem run_tr {n ℓ F E M : ℕ} (hn : 2 ≤ n) (hℓ : n ≤ 2 ^ ℓ) (hE : 1 ≤ E)
    (hW : cutW n ℓ F E M ≤ W)
    (probe : Dense.DomainCall ℚ n) (project : Dense.Frame ℚ n → Method (OpRet ℚ) (Dense.Frame ℚ n))
    (hp : ∀ y : Fin n → ℚ, (∀ a, RatWidth F (y a)) → Common F y →
      Tr W (fun o => ∀ g, o = some g → Common F g ∧ ∀ a, RatWidth E (g a)) (probe y))
    (hj : ∀ s, Tr W (FrameW F) (project s)) (k : ℕ) (s : Dense.Frame ℚ n) (hs : FrameW F s) :
    Tr W (fun _ => True) (tightRunM probe project M k s) := by
  induction k generalizing s with
  | zero => exact Tr.pure trivial
  | succ k ih =>
    rw [tightRunM]
    obtain ⟨h1, h2, D, hD0, hDb, hD1, hD2⟩ := hs
    refine (hp _ h1 ⟨D, hD0, hDb, hD1⟩).bind fun o ho => ?_
    cases o with
    | none => exact Tr.pure trivial
    | some a =>
      refine (cut_tr hn hℓ s a h1 h2 ⟨D, hD0, hDb, hD1, hD2⟩ (ho a rfl).1 (ho a rfl).2 hE
        hW).bind fun t _ => ?_
      exact (hj t).bind fun u hu => ih u hu

/-- The sum of the widths used by the search. -/
def totalW (x : Packet) (w : ℕ) : ℕ :=
  cutW (x.size + 2) (w + 2) (frameW w) (normalW w x.fuelH) x.rootExp +
    (2 * normalW w x.fuelH + 6 * frameW w + 40)

theorem solve_tr {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    {x : Packet} {w : ℕ} (hx : x.Bounded w) (hW : totalW x w ≤ W) :
    Tr W (fun _ => True) (solveQ E s x) := by
  unfold totalW at hW
  have hcut : cutW (x.size + 2) (w + 2) (frameW w) (normalW w x.fuelH) x.rootExp ≤ W := by
    omega
  have hc : 4 * frameW w + 4 * normalW w x.fuelH + 40 ≤ W :=
    le_trans (by unfold cutW; omega) hcut
  unfold frameW at hc
  have hRw : RatWidth (w + 1) x.R := w_decode (hx.scalar _ (by simp))
  have hom : RatWidth (w + 1) x.omega := w_decode (hx.scalar _ (by simp))
  have htol : RatWidth (w + 1 + 2) (x.omega / 2) := w_div hom w_two
  have hR2 := RatWidth.mul_tight hRw hRw
  have hsize : x.size + 2 ≤ 2 ^ w + 2 := by have := hx.size; omega
  have hsize' : x.size + 2 ≤ 2 ^ (w + 2) := by
    have : 0 < 2 ^ w := pow_pos two_pos _
    rw [pow_add]
    omega
  have hG : x.G ≤ 2 ^ w := hx.nat _ (by simp)
  have hK : x.K ≤ 2 ^ w := hx.nat _ (by simp)
  unfold solveQ searchM Dense.initialM
  simp only [bind_assoc]
  refine Tr.ask (mw w_zero (by omega)) rfl ?_
  refine Tr.ask ⟨mw hRw (by omega), mw hRw (by omega)⟩ rfl ?_
  refine Tr.ask ⟨mw htol (by omega), mw htol (by omega)⟩ rfl ?_
  have hP : Tr W (fun P : Dense.Mat ℚ (x.size + 2) =>
        ∀ i j, RatWidth (frameW w) (P i j) ∧ Denom (x.R * x.R).den (P i j))
      (Method.gather fun i : Fin (x.size + 2) => Method.gather fun j : Fin (x.size + 2) =>
        (pure (if i = j then x.R * x.R else 0) : Method (OpRet ℚ) ℚ)) := by
    refine Tr.gather (A := Fin (x.size + 2) → ℚ)
      (Q := fun _ out => ∀ j, RatWidth (frameW w) (out j) ∧ Denom (x.R * x.R).den (out j))
      fun i => Tr.gather (A := ℚ)
        (Q := fun _ a => RatWidth (frameW w) a ∧ Denom (x.R * x.R).den a)
        fun j => Tr.pure ?_
    split
    · exact ⟨hR2.mono (by unfold frameW; omega), dvd_rfl⟩
    · exact ⟨mw w_zero (by unfold frameW; omega), by simp [Denom]⟩
  refine hP.bind fun P hP => ?_
  simp only [pure_bind]
  refine run_tr (ℓ := w + 2) (F := frameW w) (E := normalW w x.fuelH) (M := x.rootExp) (by omega)
    hsize' (by unfold normalW; omega) hcut _ _
    (fun y hy hyd => probe_tr E s hx y hy hyd (by omega))
    (fun t => Tr.pure (project_frame t hG hK hsize)) _ _
    ⟨fun _ => mw w_zero (by unfold frameW; omega), fun i j => (hP i j).1, (x.R * x.R).den,
      Rat.den_pos _, ?_, fun _ => by simp [Denom], fun i j => (hP i j).2⟩
  exact hR2.2.le.trans (Nat.pow_le_pow_right two_pos (by unfold frameW; omega))

/-- The budget is linear in the word length and the scales. The dimension enters
only through `x.size ≤ 2 ^ w`. -/
theorem solve_budget {x : Packet} {w : ℕ} (hx : x.Bounded w) :
    totalW x w ≤ 10000 * (w + x.B + 2 ^ x.fuelH + 1) := by
  have hsize : x.size + 2 + 1 ≤ 2 ^ (w + 3) := by
    have := hx.size
    have : 0 < 2 ^ w := pow_pos two_pos _
    rw [pow_add]
    omega
  have hr : rootBits (x.size + 2) ≤ w + 3 := Nat.clog_le_of_le_pow hsize
  have hK : Nat.log2 x.K ≤ w := by
    have hKw : x.K ≤ 2 ^ w := hx.nat _ (by simp)
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right hKw).trans (Nat.log_pow one_lt_two w).le
  have hM : x.rootExp ≤ 2 * w + 3 := by
    unfold Packet.rootExp
    exact le_trans (min_le_right _ _) (by omega)
  unfold totalW cutW Root.rounds frameW normalW
  omega

end BlockFlow.Word.BlockStep.Width
