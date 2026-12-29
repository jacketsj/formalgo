import BlockFlow.Impl.Level.RationalSignsMeasure

/-! Exact sign-request accounting along the rational interpreter.
Unlike the returned successful-path counter, the Within theorem
also bounds requests before any unsupported scalar terminates
the interpreted method. -/

namespace BlockFlow.Impl.Level
open Engine BlockFlow.Spec

/-- Number of fair binary digits in one sign-tape request. -/
def signFee (q : SignQuery) : ℕ := q.vertices*q.rounds

private def replyDefault : (q : Query ℚ) → Ret ℚ q
  | .scalar q => match q with
    | .le _ _ => false
    | .const _ | .add _ _ | .sub _ _ | .mul _ _ | .div _ _ | .abs _ | .H _ | .Hinv _ => (0:ℚ)
  | .signs _ _ => []

-- Sketch: Follow any actual reply at each node. A completed path
-- has nonnegative work, bounding the already spent prefix.
private theorem prefix_le {A : Type} (p : Method (Ret ℚ) A) (spent b : ℕ)
    (h : p.Accounts (queryFee 1) (fun _ t => spent+t ≤ b)) : spent≤b := by
  induction p generalizing spent with
  | done => exact Nat.le_trans (Nat.le_add_right _ _) h
  | call q k ih =>
    have h' : (k (replyDefault q)).Accounts (queryFee 1) (fun _ t => (spent+queryFee 1 q)+t ≤ b) :=
      (h (replyDefault q)).weaken (fun _ t ht => by omega)
    exact (Nat.le_add_right _ _).trans (ih (replyDefault q) _ h')

-- Sketch: Rational requests only select a deterministic continuation.
-- A sign request retains its original digit fee. Unsupported scalar
-- termination incurs no additional sign request, so the prefix
-- account is sufficient even on that failed branch.
theorem rationalSignsMeasured_prefix {A : Type} (p : Method (Ret ℚ) A) (spent b : ℕ)
    (h : p.Accounts (queryFee 1) (fun _ t => spent+t≤b)) :
    (rationalSignsMeasured p).Accounts signFee (fun _ t => spent+t≤b) := by
  induction p generalizing spent with
  | done => exact h
  | call q k ih =>
    cases q with
    | scalar q =>
      simp only [rationalSignsMeasured]
      split
      · change spent+0≤b
        rw [Nat.add_zero]
        exact prefix_le (.call (.scalar q) k) spent b h
      · rename_i a ha
        rw [Method.accounts_bind]
        apply (ih a spent ((h a).weaken (fun _ t ht => by omega))).weaken
        intro out t ht
        change spent+(t+0)≤b
        omega
    | signs n T =>
      simp only [rationalSignsMeasured]
      change ∀ tape, (rationalSignsMeasured (k tape) >>= fun out =>
        pure (out.map (fun a => (a.1,n*T+a.2)))).Accounts signFee (fun _ t => spent+(n*T+t)≤b)
      intro tape
      rw [Method.accounts_bind]
      have hh : (k tape).Accounts (queryFee 1) (fun _ t => (spent+n*T)+t≤b) :=
        (h tape).weaken (fun _ t ht => by change spent+(n*T+t)≤b at ht; omega)
      apply (ih tape _ hh).weaken
      intro out t ht
      change spent+(n*T+(t+0))≤b
      omega

/-- The metered interpreter requests at most the original opaque
method's uniform scalar-plus-sign allowance, on all reply paths. -/
-- Sketch: Apply the prefix result from zero spent credit.
theorem rationalSignsMeasured_within {A : Type} (p : Method (Ret ℚ) A) (b : ℕ)
    (h : p.Within (queryFee 1) b) : (rationalSignsMeasured p).Within signFee b := by
  exact (rationalSignsMeasured_prefix p 0 b (h.weaken (fun _ t ht => by simpa using ht))).weaken
    (fun _ t ht => by simpa using ht)

end BlockFlow.Impl.Level
