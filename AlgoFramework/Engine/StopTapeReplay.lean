import Engine.StopTapeOnline

/-!
# Recovering a capped deterministic replay

The online ticket process never generates more than the step
limit. Thus its output can also be described by any deterministic
evaluator that truncates the tape to that same limit.
-/

namespace Engine.StopTape

variable {Q T S A : Type} {R : Q → Type} (act : S → Method R (S ⊕ A)) (empty : A)
    (provide : ∀ q, PMF (R q)) (step : S → T → S ⊕ A) (draw : S → PMF T)

-- Sketch: Restrict the map comparison to supported lists. Each
-- such list fits the replay cap by construction.
theorem online_map
    (ha : ∀ s, (act s).interpret provide = (draw s).map (step s)) (n : ℕ) (s : S)
    (f : List T → A) (hf : ∀ ts : List T, ts.length ≤ n → f ts = replay step empty ts s) :
    (online act empty n s).interpret provide = (tickets step draw n s).map f := by
  rw [online_law act empty provide step draw ha, PMF.map, PMF.map,
    ← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
  congr 1
  funext ts ht
  exact congrArg PMF.pure (hf ts (length_le step draw n s ts ht)).symm

end Engine.StopTape
