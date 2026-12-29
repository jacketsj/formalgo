import BlockFlow.Gen.Weights.Update
import Engine.Recursive

/-!
# L1: a multiplicative-weights procedure with early certificates

The response oracle can stop immediately with a certificate.
Otherwise it supplies a bounded response of nonpositive weighted
payoff. Every successful recursive return prepends one response.
The return theorem controls the cumulative payoff of each index.
-/

namespace BlockFlow.Gen.Weights

open Engine

variable {I A B : Type}

/-- Each action a specifies its signed payoff on each row. -/
structure Game (I A B : Type) where
  gain : A → I → ℝ
  respond : (I → ℝ) → B ⊕ A

namespace Game

variable (d : Game I A B) (ρ : ℝ)

/-- Stop at the first certificate. Otherwise accumulate the actions
in chronological order until all k iterations have been consumed. -/
noncomputable def procedure : Recursive (ℕ × (I → ℝ)) (B ⊕ List A) where
  step
    | (0, _) => .done (.inr [])
    | (k + 1, w) =>
      match d.respond w with
      | .inl b => .done (.inl b)
      | .inr a => .recur (k, update ρ w (d.gain a)) (Sum.map id (List.cons a))
  rank x := x.1
  decrease := by
    rintro ⟨_|k, w⟩
    · exact True.intro
    · dsimp
      split
      · exact True.intro
      · exact Nat.lt_succ_self _

/-- Mathematical output on arbitrary starting weights. -/
noncomputable def run (k : ℕ) (w : I → ℝ) : B ⊕ List A := (d.procedure ρ).eval (k, w)

-- Sketch: Unfold one step at the terminal count.
theorem run_zero (w : I → ℝ) : d.run ρ 0 w = .inr [] :=
  (d.procedure ρ).eval_done rfl

-- Sketch: Split on the oracle result before the recursive call.
theorem run_succ (k : ℕ) (w : I → ℝ) :
    d.run ρ (k + 1) w =
      match d.respond w with
      | .inl b => .inl b
      | .inr a => Sum.map id (List.cons a) (d.run ρ k (update ρ w (d.gain a))) := by
  unfold run
  rw [Recursive.unfold_eval]
  cases h : d.respond w <;> simp only [procedure, h]

/-- Cumulative payoff over the returned actions at one row. -/
noncomputable def total (xs : List A) (i : I) : ℝ := (xs.map (fun a => d.gain a i)).sum

variable [Fintype I]

/-- Pointwise contract, required only at positive weights. -/
structure Contract (good : A → Prop) (cert : B → Prop) : Prop where
  bounded : ∀ a, good a → ∀ i, |d.gain a i| ≤ 1
  stop : ∀ w, (∀ i, 0 < w i) → ∀ b, d.respond w = .inl b → cert b
  play : ∀ w, (∀ i, 0 < w i) → ∀ a, d.respond w = .inr a →
    good a ∧ ∑ i, w i * d.gain a i ≤ 0

/-- Relate the initial weights and number of actions to an upper
bound M on every subsequent total mass. -/
def Result (good : A → Prop) (cert : B → Prop) (M : ℝ) (k : ℕ) (w : I → ℝ) :
    B ⊕ List A → Prop
  | .inl b => cert b
  | .inr xs => xs.length = k ∧ (∀ a ∈ xs, good a) ∧ ∀ i,
      Real.log (w i) + ρ * d.total xs i ≤ Real.log M + k * (2 * ρ ^ 2)

variable {d ρ} {good : A → Prop} {cert : B → Prop} {M : ℝ}

-- Sketch: Prepend the first response. The logarithmic inequality
-- for the updated weights pays for its payoff and one quadratic loss.
omit [Fintype I] in
theorem result_cons {w : I → ℝ} {k : ℕ} {a : A} {out : B ⊕ List A}
    (hρ : 0 < ρ) (hr : ρ ≤ 1 / 2) (hw : ∀ i, 0 < w i)
    (ha : good a) (hg : ∀ i, |d.gain a i| ≤ 1)
    (h : d.Result ρ good cert M k (update ρ w (d.gain a)) out) :
    d.Result ρ good cert M (k + 1) w (out.map id (List.cons a)) := by
  cases out with
  | inl b => exact h
  | inr xs =>
    obtain ⟨hl, hx, hi⟩ := h
    refine ⟨by simp [hl], List.forall_mem_cons.mpr ⟨ha, hx⟩, ?_⟩
    intro i
    have ht : d.total (a :: xs) i = d.gain a i + d.total xs i := by simp [total]
    rw [ht, Nat.cast_succ]
    linarith [hi i, log_update hρ hr hw hg i]

-- Sketch: Positive weights and bounded mass are preserved by
-- every nonterminal response. A certificate short-circuits the run.
theorem Contract.run_result (h : d.Contract good cert) (hρ : 0 < ρ) (hr : ρ ≤ 1 / 2)
    (k : ℕ) (w : I → ℝ) (hw : ∀ i, 0 < w i) (hm : ∑ i, w i ≤ M) :
    d.Result ρ good cert M k w (d.run ρ k w) := by
  induction k generalizing w with
  | zero =>
    rw [run_zero]
    refine ⟨rfl, by simp, ?_⟩
    intro i
    have hle : w i ≤ M := (Finset.single_le_sum
      (f := w) (fun j _ => (hw j).le) (Finset.mem_univ i)).trans hm
    simpa [total] using Real.log_le_log (hw i) hle
  | succ k ih =>
    rw [run_succ]
    cases he : d.respond w with
    | inl b => exact h.stop w hw b he
    | inr a =>
      obtain ⟨ha, hm'⟩ := h.play w hw a he
      have hg := h.bounded a ha
      exact result_cons hρ hr hw ha hg
        (ih _ (update_pos hρ hr hw hg) ((mass_le hρ hm').trans hm))

end Game
end BlockFlow.Gen.Weights
