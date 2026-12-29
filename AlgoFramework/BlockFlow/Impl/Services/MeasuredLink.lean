import Engine.Allowance
import Mathlib.Tactic

/-!
# Composing measured request handlers

An adaptive method can be linked to handlers that return a value and
a structural charge. The lifted method adds the charges along the
actual reply path. Erasing the charge is the ordinary request link.
A source method's pathwise fee bounds the sum of handler charges.
-/

namespace Engine.Method

variable {Q J A : Type} {R : Q → Type} {T : J → Type}

/-- Replace requests by measured handlers and sum their charges. -/
def measuredLink (impl : ∀ q, Method T (R q × ℕ)) :
    Method R A → Method T (A × ℕ)
  | .done a => pure (a, 0)
  | .call q k => do
    let x ← impl q
    let out ← measuredLink impl (k x.1)
    pure (out.1, x.2 + out.2)

-- Sketch: At a request, erasing the handler meter selects the same
-- continuation. Induct on that continuation to erase its meter.
theorem measuredLink_value (impl : ∀ q, Method T (R q × ℕ)) (p : Method R A) :
    Prod.fst <$> measuredLink impl p = p.link (fun q => Prod.fst <$> impl q) := by
  induction p with
  | done a => rfl
  | call q k ih =>
    rw [measuredLink]
    change _ = ((Prod.fst <$> impl q) >>= fun x => (k x).link _)
    rw [← bind_pure_comp, bind_assoc]
    conv_rhs => rw [← bind_pure_comp, bind_assoc]
    apply congrArg (fun f => impl q >>= f)
    funext x
    simp only [pure_bind]
    rw [bind_assoc]
    simp only [pure_bind]
    rw [bind_pure_comp, ih]

-- Sketch: Each measured handler fee is bounded by the source fee.
-- The induction retains the actual source fee as a path witness
-- and accumulates the charges along the same branch.
theorem measuredLink_accounts (impl : ∀ q, Method T (R q × ℕ)) (p : Method R A)
    (price : Q → ℕ) (P : A → ℕ → Prop) (h : p.Accounts price P)
    (hi : ∀ q, (impl q).Ensures fun x => x.2 ≤ price q) :
    (measuredLink impl p).Ensures (fun out => ∃ u, out.2 ≤ u ∧ P out.1 u) := by
  induction p generalizing P with
  | done a => exact ⟨0, le_rfl, h⟩
  | call q k ih =>
    rw [measuredLink, ensures_bind]
    refine (hi q).weaken ?_
    intro x hx
    rw [ensures_bind]
    refine (ih x.1 (fun a t => P a (price q + t)) (h x.1)).weaken ?_
    rintro out ⟨u, hu, hP⟩
    exact (ensures_pure _ _).mpr ⟨price q + u, Nat.add_le_add hx hu, hP⟩

-- Sketch: The pathwise source allowance bounds the fee witness
-- retained by the measured link.
theorem measuredLink_work (impl : ∀ q, Method T (R q × ℕ)) (p : Method R A)
    (price : Q → ℕ) (b : ℕ) (h : p.Within price b)
    (hi : ∀ q, (impl q).Ensures fun x => x.2 ≤ price q) :
    (measuredLink impl p).Ensures (fun out => out.2 ≤ b) :=
  (measuredLink_accounts impl p price _ h hi).weaken
    (fun _ ⟨_, hu, hb⟩ => Nat.le_trans hu hb)

-- Sketch: Commuting a result map with a request link is an induction
-- over the original request tree.
theorem map_link {D : Type} (impl : Reduction R T) (p : Method R A) (f : A → D) :
    f <$> p.link impl = (f <$> p).link impl := by
  rw [← bind_pure_comp, ← bind_pure_comp, Method.link_bind]
  rfl

end Engine.Method
