import BlockFlow.Spec.LocalStep

/-!
# Answering the `F` oracle with scalar operations (task G18)

A provider for the `F` oracle is a reduction `ρ` from the local-step interface `LRet V N` to the
scalar interface `OpRet V` that passes scalar questions through (`ρ (inl q) = ask q`) and
answers `F` questions `(c, t)` by a method over scalar operations (generic over `V`, D12).
If at `ℝ` each `F` answer is exact, every client proved against `exactL S` stays correct after
substituting `ρ` and linking with `exact`; costs transfer with `Method.Within.link`.

Frozen (manager-written, PLAN D11/D12).
-/

namespace BlockFlow.Spec

open Engine BlockFlow.Rbcd

/-- Pass scalar questions through; answer `F` questions with `fM`. -/
def withF {V : Type} {N : ℕ} (fM : Fin N → V → Method (OpRet V) V) :
    Method.Reduction (LRet V N) (OpRet V)
  | .inl q => Method.ask q
  | .inr (c, t) => fM c t

-- Sketch: induction on the client `p`. `done`: trivial. `call q k`: for `q = inl q'` both sides
-- ask the same exact scalar service (`exactL` on `inl` is `exact q'` re-asked through `LR`;
-- `withF` asks `q'` and `exact` answers it) and receive the same value; for `q = inr (c, t)` the
-- left side receives `S.F (fun _ => t) c` (from `LR`) and the right side receives the result of
-- `(fM c t).link exact`, which equals it by `hF`; continue with `k` on equal replies.
-- Unfold `Method.link`, `Method.Ensures`, `exactL`, `exact`, `withF`.
private theorem withF_ensures_aux (S : SaddleSystem)
    (fM : Fin S.N → ℝ → Method (OpRet ℝ) ℝ)
    (hF : ∀ c t, ((fM c t).link exact).Ensures (fun z => z = S.F (fun _ => t) c))
    {A : Type} (p : Method (LRet ℝ S.N) A) :
    ∀ (P : A → Prop), (p.link (exactL S)).Ensures P →
      ((p.link (withF fM)).link exact).Ensures P := by
  induction p with
  | done a =>
      intro P hp
      simpa [Method.link, Method.Ensures] using hp
  | call q k ih =>
      intro P hp
      cases q with
      | inl q0 =>
          cases q0 <;>
            (simp only [Method.link, exactL, exact, withF] at hp ⊢;
             intro z
             exact ih z.val P (hp z))
      | inr ct =>
          rcases ct with ⟨c, t⟩
          simp only [Method.link, withF]
          change ((Method.ask (R := LR S) (.inr (c, t)) >>= fun z => pure z.val) >>=
            fun x => Method.link (exactL S) (k x)).Ensures P at hp
          simp only [Method.ensures_bind, Method.ensures_pure, Method.ensures_ask] at hp
          change (((fM c t) >>= fun x => Method.link (withF fM) (k x)).link exact).Ensures P
          rw [Method.link_bind, Method.ensures_bind]
          refine Method.Ensures.weaken (hF c t) ?_
          intro z hz
          rw [hz]
          exact ih (S.F (fun _ => t) c) P (hp ⟨S.F (fun _ => t) c, rfl⟩)

/-- **Substituting an exact `F` provider preserves every guarantee.** -/
theorem withF_ensures (S : SaddleSystem) (fM : Fin S.N → ℝ → Method (OpRet ℝ) ℝ)
    (hF : ∀ c t, ((fM c t).link exact).Ensures (fun z => z = S.F (fun _ => t) c))
    {A : Type} (p : Method (LRet ℝ S.N) A) (P : A → Prop)
    (hp : (p.link (exactL S)).Ensures P) :
    ((p.link (withF fM)).link exact).Ensures P :=
  withF_ensures_aux S fM hF p P hp

-- Sketch: `Method.Within.link` (Engine/Allowance.lean) with the per-question bounds: scalar
-- questions cost `opFee hCost q = lFee hCost fCost (inl q)` (`within_ask`), `F` questions are
-- within `fCost` by `hcost`.
/-- **Cost transfer.** -/
theorem withF_within {V : Type} {N : ℕ} (fM : Fin N → V → Method (OpRet V) V) (hCost fCost : ℕ)
    (hcost : ∀ c t, (fM c t).Within (opFee hCost) fCost)
    {A : Type} (p : Method (LRet V N) A) {n : ℕ} (hp : p.Within (lFee hCost fCost) n) :
    (p.link (withF fM)).Within (opFee hCost) n := by
  refine hp.link (withF fM) ?_
  intro q
  cases q with
  | inl q => exact Method.within_ask q _
  | inr ct => exact hcost ct.1 ct.2

end BlockFlow.Spec
