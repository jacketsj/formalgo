import Engine.Contraction

/-! Variable work can be charged to a nonincreasing natural account
independently of the measure that bounds the number of iterations. -/

namespace Engine.Kernel

variable {A S B : Type}

/-- The body preserves a specified relation and spends at most a fixed
fee plus a multiple of a certified account decrease. The certificate is
chosen before the run, and every admitted result must cover it. -/
def ChargedStep (body : Kernel S S) (account : S → Nat) (fee rate : Nat)
    (s : S) (post : S → Prop) : Prop :=
  ∃ spend, body.Meets s (fun t => post t ∧ account t ≤ account s ∧
    spend ≤ account s - account t) (fee + rate * spend)

namespace ChargedStep

theorem run_bound {body : Kernel S S} {account : S → Nat} {fee rate : Nat}
    {s : S} {post : S → Prop} (h : ChargedStep body account fee rate s post) :
    ∃ t k, body.run s t k ∧ post t ∧ account t ≤ account s ∧
      k + rate * account t ≤ fee + rate * account s := by
  obtain ⟨spend, t, k, hr, ⟨ht, ha, hspend⟩, hk⟩ := h
  have hp := Nat.mul_le_mul_left rate hspend
  rw [Nat.mul_sub_left_distrib] at hp
  have hm := Nat.mul_le_mul_left rate ha
  exact ⟨t, k, hr, ht, ha, by omega⟩

/-- A specified next state makes the exact account difference available
for the local work bound. -/
theorem of_meets_next {body : Kernel S S} {account : S → Nat} {fee rate : Nat}
    {s t : S} {post : S → Prop}
    (h : body.Meets s (fun y => y = t) (fee + rate * (account s - account t)))
    (hp : post t) (ha : account t ≤ account s) :
    ChargedStep body account fee rate s post := by
  exact ⟨account s - account t, h.weaken (by rintro _ rfl; exact ⟨hp, ha, le_rfl⟩) le_rfl⟩

/-- A local run with an output-dependent work bound supplies a certificate
of charged work as well. -/
theorem of_run {body : Kernel S S} {account : S → Nat} {fee rate : Nat}
    {s t : S} {post : S → Prop} {k : Nat}
    (hr : body.run s t k) (hp : post t) (ha : account t ≤ account s)
    (hk : k ≤ fee + rate * (account s - account t)) :
    ChargedStep body account fee rate s post :=
  ⟨account s - account t, t, k, hr, ⟨hp, ha, le_rfl⟩, hk⟩

end ChargedStep

private theorem chargedLog_drop {m n : Nat} (hm : 0 < m) (h : 2 * m ≤ n) :
    m.log2 + 1 ≤ n.log2 := by
  apply (Nat.le_log2 (show n ≠ 0 by omega)).2
  rw [Nat.pow_succ]
  have hm' := Nat.log2_self_le (show m ≠ 0 by omega)
  omega

/-- Each continuing step halves the independent positive measure. The
fixed fee and guard tests are paid per iteration, while arbitrary extra
body work is charged against the diminishing account. -/
theorem meets_charged_halving {g : S → Prop} {body : Kernel S S}
    (I : S → Prop) (R : S → S → Prop) (measure account : S → Nat) (fee rate : Nat)
    (step : ∀ s, I s → g s → ChargedStep body account fee rate s (fun t => I t ∧ R s t))
    (positive : ∀ s, I s → g s → 0 < measure s)
    (half : ∀ s t, I s → g s → I t → R s t → g t → 2 * measure t ≤ measure s)
    {s : S} (hs : I s) :
    (loop g body).Meets s (fun t => I t ∧ ¬ g t)
      ((fee + 1) * ((measure s).log2 + 1) + rate * account s + 1) := by
  classical
  let credit := fun s => (if g s then (fee + 1) * ((measure s).log2 + 1) else 0) + rate * account s
  have advance : ∀ s, I s → g s → ∃ t k,
      body.run s t k ∧ I t ∧ 1 + k + credit t ≤ credit s := by
    intro s hs hg
    obtain ⟨t, k, hr, ⟨ht, hrel⟩, _, hpay⟩ := (step s hs hg).run_bound
    refine ⟨t, k, hr, ht, ?_⟩
    by_cases hgt : g t
    · have hd := chargedLog_drop (positive t ht hgt) (half s t hs hg ht hrel hgt)
      have hfee := Nat.mul_le_mul_left (fee + 1)
        (show (measure t).log2 + 2 ≤ (measure s).log2 + 1 by omega)
      simp only [credit, if_pos hg, if_pos hgt]
      rw [show (measure t).log2 + 2 = (measure t).log2 + 1 + 1 by omega,
        Nat.mul_add, Nat.mul_one] at hfee
      omega
    · have hfee := Nat.mul_le_mul_left (fee + 1) (show 1 ≤ (measure s).log2 + 1 by omega)
      rw [Nat.mul_one] at hfee
      simp only [credit, if_pos hg, if_neg hgt, Nat.zero_add]
      omega
  exact (meets_loop I credit advance hs).weaken (fun _ ht => ht) (by
    by_cases hg : g s <;> simp [credit, hg])

/-- Halving after any two admitted continuing steps suffices. Either step
may stop instead, including at measure zero. No monotonicity of the
measure at the intermediate state is required. -/
theorem meets_charged_halving₂ {g : S → Prop} {body : Kernel S S}
    (I : S → Prop) (R : S → S → Prop) (measure account : S → Nat) (fee rate : Nat)
    (step : ∀ s, I s → g s → ChargedStep body account fee rate s (fun t => I t ∧ R s t))
    (positive : ∀ s, I s → g s → 0 < measure s)
    (half : ∀ s t u, I s → g s → I t → R s t → g t → I u → R t u → g u →
      2 * measure u ≤ measure s)
    {s : S} (hs : I s) :
    (loop g body).Meets s (fun t => I t ∧ ¬ g t)
      (2 * (fee + 1) * ((measure s).log2 + 1) + rate * account s + 1) := by
  suffices run : ∀ n s, (measure s).log2 = n → I s →
      (loop g body).Meets s (fun t => I t ∧ ¬ g t)
        (2 * (fee + 1) * (n + 1) + rate * account s + 1) from run _ s rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs
    have hfee := Nat.mul_le_mul_left (2 * (fee + 1)) (show 1 ≤ n + 1 by omega)
    rw [Nat.mul_one] at hfee
    by_cases hg : g s
    · obtain ⟨t, k, hr, ⟨ht, hst⟩, _, hpay⟩ := (step s hs hg).run_bound
      by_cases hgt : g t
      · obtain ⟨u, j, hr', ⟨hu, htu⟩, _, hpay'⟩ := (step t ht hgt).run_bound
        by_cases hgu : g u
        · have hd := chargedLog_drop (positive u hu hgu) (half s t u hs hg ht hst hgt hu htu hgu)
          obtain ⟨z, l, hz, hpost, hl⟩ := ih _ (by omega) _ rfl hu
          have hfees := Nat.mul_le_mul_left (2 * (fee + 1))
            (show (measure u).log2 + 2 ≤ n + 1 by omega)
          rw [show (measure u).log2 + 2 = (measure u).log2 + 1 + 1 by omega,
            Nat.mul_add, Nat.mul_one] at hfees
          exact ⟨z, 1 + k + (1 + j + l), Repeat.step hg hr (Repeat.step hgt hr' hz),
            hpost, by omega⟩
        · exact ⟨u, 1 + k + (1 + j + 1), Repeat.step hg hr (Repeat.step hgt hr' (Repeat.stop hgu)),
            ⟨hu, hgu⟩, by omega⟩
      · exact ⟨t, 1 + k + 1, Repeat.step hg hr (Repeat.stop hgt), ⟨ht, hgt⟩, by omega⟩
    · exact ⟨s, 1, Repeat.stop hg, ⟨hs, hg⟩, by omega⟩

/-- Deterministic updates can use the exact account difference directly
in the local body work theorem. -/
theorem meets_charged_halving_next {g : S → Prop} {body : Kernel S S}
    (next : S → S) (I : S → Prop) (measure account : S → Nat) (fee rate : Nat)
    (step : ∀ s, I s → g s → body.Meets s (fun t => t = next s)
      (fee + rate * (account s - account (next s))))
    (preserve : ∀ s, I s → g s → I (next s) ∧ account (next s) ≤ account s)
    (positive : ∀ s, I s → g s → 0 < measure s)
    (half : ∀ s, I s → g s → g (next s) → 2 * measure (next s) ≤ measure s)
    {s : S} (hs : I s) :
    (loop g body).Meets s (fun t => I t ∧ ¬ g t)
      ((fee + 1) * ((measure s).log2 + 1) + rate * account s + 1) := by
  apply meets_charged_halving I (fun s t => t = next s) measure account fee rate _ positive _ hs
  · intro s hi hg
    exact ChargedStep.of_meets_next (step s hi hg) ⟨(preserve s hi hg).1, rfl⟩ (preserve s hi hg).2
  · rintro s _ hi hg _ rfl ht
    exact half s hi hg ht

/-- Deterministic two-step contraction with variable fees. -/
theorem meets_charged_halving₂_next {g : S → Prop} {body : Kernel S S}
    (next : S → S) (I : S → Prop) (measure account : S → Nat) (fee rate : Nat)
    (step : ∀ s, I s → g s → body.Meets s (fun t => t = next s)
      (fee + rate * (account s - account (next s))))
    (preserve : ∀ s, I s → g s → I (next s) ∧ account (next s) ≤ account s)
    (positive : ∀ s, I s → g s → 0 < measure s)
    (half : ∀ s, I s → g s → g (next s) → g (next (next s)) →
      2 * measure (next (next s)) ≤ measure s)
    {s : S} (hs : I s) :
    (loop g body).Meets s (fun t => I t ∧ ¬ g t)
      (2 * (fee + 1) * ((measure s).log2 + 1) + rate * account s + 1) := by
  apply meets_charged_halving₂ I (fun s t => t = next s) measure account fee rate _ positive _ hs
  · intro s hi hg
    exact ChargedStep.of_meets_next (step s hi hg) ⟨(preserve s hi hg).1, rfl⟩ (preserve s hi hg).2
  · rintro s _ _ hi hg _ rfl ht _ rfl hu
    exact half s hi hg ht hu

/-- Lift the one-step proof to a recurrence with input-dependent invariants,
accounts and measures. Initialization and observation each cost one unit. -/
theorem solves_charged_halving (init : A → S) (g : S → Prop) (body : Kernel S S)
    (result : S → B) (I : A → S → Prop) (R : A → S → S → Prop)
    (measure account : A → S → Nat) (fee rate : Nat) {goal : A → B → Prop}
    (initial : ∀ x, I x (init x))
    (step : ∀ x s, I x s → g s →
      ChargedStep body (account x) fee rate s (fun t => I x t ∧ R x s t))
    (positive : ∀ x s, I x s → g s → 0 < measure x s)
    (half : ∀ x s t, I x s → g s → I x t → R x s t → g t →
      2 * measure x t ≤ measure x s)
    (finish : ∀ x s, I x s → ¬ g s → goal x (result s)) :
    (recurrence init g body result).Solves goal (fun x =>
      (fee + 1) * ((measure x (init x)).log2 + 1) + rate * account x (init x) + 3) := by
  intro x
  have work := meets_charged_halving (I x) (R x) (measure x) (account x) fee rate
    (step x) (positive x) (half x) (initial x)
  exact ((work.prepare init).map result (fun s hs => finish x s hs.1 hs.2)).weaken
    (fun _ h => h) (by dsimp; omega)

/-- The corresponding recurrence theorem for two consecutive continuing
steps. The account may decrease during either step. -/
theorem solves_charged_halving₂ (init : A → S) (g : S → Prop) (body : Kernel S S)
    (result : S → B) (I : A → S → Prop) (R : A → S → S → Prop)
    (measure account : A → S → Nat) (fee rate : Nat) {goal : A → B → Prop}
    (initial : ∀ x, I x (init x))
    (step : ∀ x s, I x s → g s →
      ChargedStep body (account x) fee rate s (fun t => I x t ∧ R x s t))
    (positive : ∀ x s, I x s → g s → 0 < measure x s)
    (half : ∀ x s t u, I x s → g s → I x t → R x s t → g t → I x u → R x t u → g u →
      2 * measure x u ≤ measure x s)
    (finish : ∀ x s, I x s → ¬ g s → goal x (result s)) :
    (recurrence init g body result).Solves goal (fun x =>
      2 * (fee + 1) * ((measure x (init x)).log2 + 1) + rate * account x (init x) + 3) := by
  intro x
  have work := meets_charged_halving₂ (I x) (R x) (measure x) (account x) fee rate
    (step x) (positive x) (half x) (initial x)
  exact ((work.prepare init).map result (fun s hs => finish x s hs.1 hs.2)).weaken
    (fun _ h => h) (by dsimp; omega)

end Engine.Kernel
