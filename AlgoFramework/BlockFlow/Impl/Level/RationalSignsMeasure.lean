import BlockFlow.Impl.Level.RationalSigns

/-!
# Metered exact rational and sign evaluation

The rational interpreter counts each finite arithmetic query together
with the requested sign bits. These are arithmetic-expression and
bit counts; finite integer operations inside each rational operation
are priced with the separate multiword envelope.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec

/-- Evaluate scalar requests eagerly, retaining their query count.
An unsupported scalar request propagates failure. -/
def rationalSignsMeasured {A : Type} :
    Method (Ret ℚ) A → Method SignRet (Option (A × ℕ))
  | .done a => pure (some (a, 0))
  | .call (.scalar q) k => match replyRat q with
    | none => pure none
    | some x => do
      let out ← rationalSignsMeasured (k x)
      pure (out.map fun a => (a.1, opFee 1 q + a.2))
  | .call (.signs n T) k => do
    let tape ← Method.ask (R := SignRet) ⟨n, T⟩
    let out ← rationalSignsMeasured (k tape)
    pure (out.map fun a => (a.1, n * T + a.2))

-- Sketch: Discard the numerical charge from each successful
-- continuation. The remaining sign requests and failures are equal.
theorem rationalSignsMeasured_value {A : Type} (p : Method (Ret ℚ) A) :
    (Option.map Prod.fst) <$> rationalSignsMeasured p = rationalSigns p := by
  induction p with
  | done => rfl
  | call q k ih =>
    cases q with
    | scalar q =>
      cases hx : replyRat q with
      | none => simp [rationalSignsMeasured, rationalSigns, hx]
      | some x =>
        simp only [rationalSignsMeasured, rationalSigns, hx]
        rw [← bind_pure_comp, bind_assoc]
        conv_rhs => rw [← ih x, ← bind_pure_comp]
        congr 1
        funext a
        cases a <;> rfl
    | signs n T =>
      simp only [rationalSignsMeasured, rationalSigns, ← bind_pure_comp, bind_assoc]
      change (Method.ask (R := SignRet) ⟨n, T⟩ >>= _) = (Method.ask ⟨n, T⟩ >>= _)
      congr 1
      funext tape
      conv_rhs => rw [← ih tape, ← bind_pure_comp]
      congr 1
      funext out
      cases out <;> rfl

-- Sketch: The metered terminal count is the sum in the original
-- method's Accounts predicate. The scalar interpreter chooses one
-- admissible exact reply, while sign replies remain arbitrary.
theorem rationalSignsMeasured_accounts {A : Type} (p : Method (Ret ℚ) A)
    (P : A → ℕ → Prop) (h : p.Accounts (queryFee 1) P) :
    (rationalSignsMeasured p).Ensures (fun out => ∀ a t, out = some (a,t) → P a t) := by
  induction p generalizing P with
  | done a =>
    intro x t ht
    have he : (a,0) = (x,t) := Option.some.inj ht
    cases he
    exact h
  | call q k ih =>
    cases q with
    | scalar q =>
      simp only [rationalSignsMeasured]
      split
      · exact fun _ _ hh => by contradiction
      · rename_i x hx
        rw [Method.ensures_bind]
        refine (ih x (fun a t => P a (opFee 1 q + t)) (h x)).weaken ?_
        intro out hout
        apply (Method.ensures_pure _ _).mpr
        intro a t ht
        cases out with
        | none => contradiction
        | some y =>
          have he : (y.1, opFee 1 q + y.2) = (a,t) := Option.some.inj ht
          cases he
          exact hout _ _ rfl
    | signs n T =>
      simp only [rationalSignsMeasured, Method.ensures_bind, Method.ensures_ask]
      intro tape
      refine (ih tape (fun a t => P a (n*T + t)) (h tape)).weaken ?_
      intro out hout
      apply (Method.ensures_pure _ _).mpr
      intro a t ht
      cases out with
      | none => contradiction
      | some y =>
        have he : (y.1, n*T + y.2) = (a,t) := Option.some.inj ht
        cases he
        exact hout _ _ rfl

-- Sketch: Every successful metered output has the same original
-- terminal and the original all-reply structural property.
theorem rationalSignsMeasured_ensures {A : Type} (p : Method (Ret ℚ) A)
    (P : A → Prop) (h : p.Ensures P) :
    (rationalSignsMeasured p).Ensures (fun out => ∀ a t, out = some (a,t) → P a) := by
  apply rationalSignsMeasured_accounts
  induction p with
  | done => exact h
  | call q k ih => exact fun x => ih x (h x)

end BlockFlow.Impl.Level
