import BlockFlow.Ipm.Nonlinear.Native.StartupRun
import BlockFlow.Ipm.Nonlinear.Parameters.Schedule

/-! # Fixed-power and linear schedule controls in native registers

From the computed dyadic power and exponent, form the four scalar
fields of the startup schedule, the four linear iteration counts,
the retry count and the dyadic cut size. Powers have fixed exponents;
this implementation uses a constant, fully charged multiplication
sequence and does not convert a computed real to an integer.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup.Derived

open Engine NativeReal IndexedExpr BlockFlow.Gen BlockFlow.Ipm.Nonlinear.Parameters

def region (r j : ℕ) : Prop := r ≤ j ∧ j < r+15

def power (b : ℕ) : ℕ → IndexedExpr
  | 0 => .lit 1
  | n+1 => .app .mul (power b n) (.reg b)

theorem power_work (b n : ℕ) : (power b n).work = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,work,ih]; simp [work]; omega

theorem power_space (b n : ℕ) : (power b n).space ≤ 2 := by
  induction n with
  | zero => change 1 ≤ 2; decide
  | succ n ih => simp only [power,space]; exact max_le ih le_rfl

theorem power_computes {t : Memory} {R : ℕ → Prop} {b : ℕ} {B : ℝ}
    (h : Computes t R (.reg b) B) (n : ℕ) : Computes t R (power b n) (B^n) := by
  induction n with
  | zero => change Computes t R (.lit 1) 1; exact .lit 1
  | succ n ih => rw [pow_succ]; exact ih.mul h

/-- Register order: lo, hi, precision, exit margin, halvings,
doublings, refinements, trim depth, retries, cut size. -/
def expr (b ell a : ℕ) : Fin 10 → IndexedExpr :=
  ![Scale.reciprocal (power b 25),power b 10,Scale.reciprocal (power b 82),
    Scale.reciprocal (.app .mul (.lit 2) (power b 18)),
    .app .mul (.lit 8) (.reg ell),.app .mul (.lit 12) (.reg ell),
    .app .mul (.lit 169) (.reg ell),.app .mul (.lit 75) (.reg ell),
    .app .mul (.lit (↑(a+15:ℕ))) (.reg ell),power b 35]

noncomputable def values (B : ℝ) (ell a : ℕ) : Fin 10 → ℝ :=
  ![1/B^25,B^10,1/B^82,1/(2*B^18),8*(ell:ℝ),12*(ell:ℝ),169*(ell:ℝ),75*(ell:ℝ),
    ((a+15:ℕ):ℝ)*ell,B^35]

theorem expr_computes {t : Memory} {R : ℕ → Prop} {b ell a d : ℕ} {B : ℝ}
    (hb : Computes t R (.reg b) B) (he : Computes t R (.reg ell) (d : ℝ)) (i : Fin 10) :
    Computes t R (expr b ell a i) (values B d a i) := by
  fin_cases i
  · change Computes t R (Scale.reciprocal (power b 25)) (1/B^25)
    rw [one_div]; exact Scale.computes_reciprocal (power_computes hb 25)
  · exact power_computes hb 10
  · change Computes t R (Scale.reciprocal (power b 82)) (1/B^82)
    rw [one_div]; exact Scale.computes_reciprocal (power_computes hb 82)
  · change Computes t R (Scale.reciprocal (.app .mul (.lit 2) (power b 18))) (1/(2*B^18))
    rw [one_div]; exact Scale.computes_reciprocal ((Computes.lit 2).mul (power_computes hb 18))
  · exact (Computes.lit 8).mul he
  · exact (Computes.lit 12).mul he
  · exact (Computes.lit 169).mul he
  · exact (Computes.lit 75).mul he
  · exact (Computes.lit _).mul he
  · exact power_computes hb 35

theorem expr_fits (b ell a : ℕ) (i : Fin 10) : 1+(expr b ell a i).space ≤ 5 := by
  have hrec (n : ℕ) : (Scale.reciprocal (power b n)).space ≤ 3 := by
    simp only [Scale.reciprocal,space]
    have h := power_space b n
    omega
  fin_cases i
  · change 1+(Scale.reciprocal (power b 25)).space ≤ 5; have h := hrec 25; omega
  · change 1+(power b 10).space ≤ 5; have h := power_space b 10; omega
  · change 1+(Scale.reciprocal (power b 82)).space ≤ 5; have h := hrec 82; omega
  · change 1+(Scale.reciprocal (.app .mul (.lit 2) (power b 18))).space ≤ 5
    simp only [Scale.reciprocal,space]
    have h := power_space b 18
    omega
  · change 3 ≤ 5; decide
  · change 3 ≤ 5; decide
  · change 3 ≤ 5; decide
  · change 3 ≤ 5; decide
  · change 3 ≤ 5; decide
  · change 1+(power b 35).space ≤ 5; have h := power_space b 35; omega

def step (r b ell a : ℕ) (i : Fin 10) : Code :=
  IndexedExpr.assign (r+10) (.lit (↑(r+i.val:ℕ))) (expr b ell a i)

def stepFee (b ell a : ℕ) (i : Fin 10) := (expr b ell a i).work+2

private theorem stepFee_values (b ell a : ℕ) (i : Fin 10) :
    stepFee b ell a i = (![55,23,169,43,5,5,5,5,5,73] : Fin 10 → ℕ) i := by
  fin_cases i
  · change 1+((power b 25).work+1)+2 = 55
    rw [power_work]
  · change (power b 10).work+2 = 23; rw [power_work]
  · change 1+((power b 82).work+1)+2 = 169; rw [power_work]
  · change 1+(1+(power b 18).work+1)+1+2 = 43; rw [power_work]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change (power b 35).work+2 = 73; rw [power_work]

theorem fee_eq (b ell a : ℕ) : ((List.finRange 10).map (stepFee b ell a)).sum = 388 := by
  rw [← List.ofFn_eq_map,List.sum_ofFn]
  simp only [stepFee_values]
  norm_num [Fin.sum_univ_succ]

def sequence (r b ell a : ℕ) : List (Fin 10) → Code
  | [] => CodeFragment.skip _
  | i::is => (step r b ell a i).thenDo (sequence r b ell a is)

def code (r b ell a : ℕ) : Code := sequence r b ell a (List.finRange 10)

private def used (r : ℕ) (is : List (Fin 10)) (j : ℕ) : Prop :=
  scratch (r+10) 5 j ∨ ∃ i ∈ is, j=r+i.val

private theorem used_region {r j : ℕ} {is : List (Fin 10)} (h : used r is j) : region r j := by
  rcases h with h|⟨i,_,rfl⟩
  · unfold region scratch at *; omega
  · have := i.isLt; unfold region; omega

private theorem step_runs {r b ell a d : ℕ} {B : ℝ} {t : Memory}
    (hb : t.read b = B) (he : t.read ell = (d : ℝ))
    (hb' : ¬region r b) (he' : ¬region r ell) (i : Fin 10) :
    ∃ u, (step r b ell a i).Runs sem t u (stepFee b ell a i) ∧
      u.read (r+i.val) = values B d a i ∧
      PreservesOutside t u (fun j => scratch (r+10) 5 j ∨ j=r+i.val) := by
  have hfree : Free (fun j => ¬region r j) (r+10) 5 := by
    intro j hj hs
    exact hj (used_region (is := []) (.inl hs))
  obtain ⟨u,hu,hv,hf⟩ := IndexedExpr.assign_runs
    (Computes.lit (t := t) (R := fun j => ¬region r j) (↑(r+i.val:ℕ)))
    (expr_computes (Computes.reg hb' hb) (Computes.reg he' he) (a := a) i)
    (r+10) 5 hfree (by change 1 ≤ 5; decide) (expr_fits b ell a i)
  refine ⟨u,?_,hv,hf⟩
  rw [show stepFee b ell a i = (IndexedExpr.lit (↑(r+i.val:ℕ))).work + (expr b ell a i).work+1 by
    simp only [stepFee,work]; omega]
  exact hu

-- Sketch: Each output is independent of the other outputs. The
-- selected expression preserves the read-only source and all former
-- outputs, and the remaining distinct output indices never overwrite
-- the current result.
private theorem sequence_runs (r b ell a d : ℕ) (B : ℝ) (is : List (Fin 10)) (t : Memory)
    (hb : t.read b = B) (he : t.read ell = (d : ℝ))
    (hb' : ¬region r b) (he' : ¬region r ell) (hn : is.Nodup) :
    ∃ u, (sequence r b ell a is).Runs sem t u ((is.map (stepFee b ell a)).sum) ∧
      (∀ i ∈ is, u.read (r+i.val) = values B d a i) ∧ PreservesOutside t u (used r is) := by
  induction is generalizing t with
  | nil => exact ⟨t,CodeFragment.runs_skip _ _,by simp,fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨v,hv,hval,hf⟩ := step_runs (a := a) hb he hb' he' i
    have hkeep : PreservesOutside t v (used r (i::is)) := hf.mono (fun j hj => by
      rcases hj with hj|rfl
      · exact Or.inl hj
      · exact Or.inr ⟨i,List.mem_cons_self,rfl⟩)
    have hkeep' := hkeep.mono (fun _ hj => used_region hj)
    obtain ⟨u,hu,hs,hkeepTail⟩ := ih v ((hkeep' _ hb').trans hb) ((hkeep' _ he').trans he)
      (List.nodup_cons.mp hn).2
    refine ⟨u,hv.thenDo hu,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · refine (hkeepTail _ ?_).trans hval
        intro h
        rcases h with h|⟨k,hk,heq⟩
        · have := j.isLt; unfold scratch at h; omega
        · have hki : k=j := Fin.ext (by omega)
          exact (List.nodup_cons.mp hn).1 (hki ▸ hk)
      · exact hs j hj
    · exact (hkeep.trans hkeepTail).mono (fun j hj => by
        rcases hj with hj|hj
        · exact hj
        · rcases hj with hj|⟨k,hk,heq⟩
          · exact Or.inl hj
          · exact Or.inr ⟨k,List.mem_cons_of_mem _ hk,heq⟩)

/-- All ten derived controller fields, in fixed native output cells. -/
theorem runs {r b ell a d : ℕ} {B : ℝ} {t : Memory}
    (hb : t.read b = B) (he : t.read ell = (d : ℝ))
    (hb' : ¬region r b) (he' : ¬region r ell) :
    ∃ u, (code r b ell a).Runs sem t u ((List.finRange 10).map (stepFee b ell a)).sum ∧
      (∀ i : Fin 10, u.read (r+i.val) = values B d a i) ∧ PreservesOutside t u (region r) := by
  obtain ⟨u,hu,hs,hf⟩ := sequence_runs r b ell a d B (List.finRange 10) t hb he hb' he'
    (List.nodup_finRange 10)
  exact ⟨u,hu,fun i => hs i (List.mem_finRange i),hf.mono (fun _ hj => used_region hj)⟩

end BlockFlow.Ipm.Nonlinear.Native.Startup.Derived
