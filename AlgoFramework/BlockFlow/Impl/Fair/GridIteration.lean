import BlockFlow.Impl.Fair.GridBox
import BlockFlow.Impl.Fair.GridRouting
import BlockFlow.Impl.Fair.Iteration

/-!
# Common denominators through the outer fair loop

One iteration introduces at most the half-demand factor two and
the directed action count. An early stop embeds into the common
terminal grid by divisibility.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

def IterOn (D : ℕ) (a : IterationData ℚ n m) := On D a.flow ∧ Denom D a.value

theorem IterOn.mono {a : IterationData ℚ n m} (h : IterOn D a) (he : D ∣ E) :
    IterOn E a := ⟨h.1.mono he, h.2.mono he⟩

variable (G : Digraph n m)

theorem advance {a : IterationData ℚ n m} (ha : IterOn D a) (u : BoxData ℚ m)
    {τ : ℚ} (ht : Denom D τ) (y : Sum (Vector Bool n) (Fin m → ℚ))
    (hy : ∀ f, y = .inr f → On D f) : RatPost (advanceM G a u τ y) (IterOn D) := by
  cases y with
  | inl X =>
    rw [advanceM]
    exact RatPost.next fun _ => RatPost.pure ha
  | inr f =>
    rw [advanceM]
    refine (gather fun e => add (ha.1 e) (hy f rfl e)).bind fun _ hf => ?_
    exact (add ha.2 ht).bind fun _ hv => RatPost.pure ⟨hf, hv⟩

def factor (k : ℕ) := 2 * rounds k

variable {p : RouteCall ℚ n m} {k : ℕ} (hp : Routes p k) {c : Fin m → ℚ}
variable (s t : Fin n) (θ η : ℚ)
include hp

theorem step (hc : On D c) {a : IterationData ℚ n m} (ha : IterOn D a) :
    RatPost (stepM G c s t θ η p a)
      (fun y => ∀ z, y = some z → IterOn (D * factor k) (Sum.elim id id z)) := by
  unfold stepM
  have h1 : D ∣ D * factor k := dvd_mul_right _ _
  refine (box G hc ha.1 a.cut θ).bind fun u hu => ?_
  refine (residual G hu a.cut).bind fun v hv => ?_
  refine RatPost.next fun _ => RatPost.next fun stop => ?_
  split
  · exact RatPost.pure (by simpa using ha.mono h1)
  · refine RatPost.atValue (2 : ℚ) rfl ?_
    refine (half hv).bind fun τ hτ => ?_
    refine RatPost.next fun b => ?_
    refine (hp b c a.cut η hu).bind fun y hy => ?_
    cases y with
    | none => exact RatPost.pure (by simp)
    | some z =>
      have h2 : D * 2 ∣ D * factor k := by
        rw [factor, ← Nat.mul_assoc]
        exact dvd_mul_right _ _
      have h3 : D * rounds k ∣ D * factor k := by
        rw [factor, Nat.mul_comm 2, ← Nat.mul_assoc]
        exact dvd_mul_right _ _
      refine (advance G (ha.mono h1) u (hτ.mono h2) z
        (fun f he => (hy f (congrArg some he)).mono h3)).bind fun y hz => ?_
      exact RatPost.pure (by simpa using hz)

theorem iterate (j : ℕ) (hc : On D c) {a : IterationData ℚ n m} (ha : IterOn D a) :
    RatPost (iterateM G c s t θ η p j a)
      (fun y => ∀ b, y = some b → IterOn (D * factor k ^ j) b) := by
  induction j generalizing D a with
  | zero =>
    rw [iterateM]
    exact RatPost.pure (by simpa using ha)
  | succ j ih =>
    rw [iterateM, pow_succ', ← Nat.mul_assoc]
    refine (step G hp s t θ η hc ha).bind fun y hy => ?_
    rcases y with _ | (b | b)
    · exact RatPost.pure (by simp)
    · have hb : IterOn (D * factor k) b := hy (.inl b) rfl
      exact RatPost.pure (by simpa using hb.mono (dvd_mul_right _ (factor k ^ j)))
    · exact ih (hc.mono (dvd_mul_right _ _)) (hy (.inr b) rfl)

theorem iteration (j : ℕ) (hc : On D c) :
    RatPost (iterationM G c s t θ η p j)
      (fun y => ∀ b, y = some b → IterOn (D * factor k ^ j) b) := by
  unfold iterationM
  refine RatPost.atValue (0 : ℚ) rfl ?_
  exact iterate G hp s t θ η j hc ⟨fun _ => Denom.zero _, Denom.zero _⟩

end BlockFlow.Impl.Fair.Grid
