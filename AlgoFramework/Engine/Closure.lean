import Engine.Histories
import Engine.Optimum

/-! Prove optimality by local inequalities in the original mathematical
domain. No enumeration, nonnegative increments, or scheduling assumptions. -/
namespace Engine.Transitions
variable {K E V : Type} {p : Transitions K E} {f : List E → V}
    {out : K → Option V} {prefer : V → V → Prop}

/-- A verification certificate for a proposed table. A missing entry never
covers a feasible history. The update needs to be checked only on the chosen
representatives, even when there are infinitely many histories. -/
structure Closed (p : Transitions K E) (a : Accumulator f)
    (prefer : V → V → Prop) (out : K → Option V) : Prop where
  sound : ∀ {k v}, out k = some v → p.Attains f k v
  start : ∀ {k}, p.initial k → ∃ v, out k = some v ∧ prefer v (f [])
  step : ∀ {k j v e}, out k = some v → p.allows k e j →
    ∃ w, out j = some w ∧ prefer w (a.update v e)

variable {a : Accumulator f}

/-- To discard a dominated history, it suffices that extending both
competitors by the same action preserves the comparison. -/
theorem Closed.optimum (h : p.Closed a prefer out)
    (trans : ∀ {x y z}, prefer x y → prefer y z → prefer x z)
    (mono : ∀ x y e, prefer x y → prefer (a.update x e) (a.update y e)) :
    Optimum (p.Attains f) prefer out := by
  have covers {k xs} (t : p.Trace k xs) : ∃ v, out k = some v ∧ prefer v (f xs) := by
    induction t with
    | start hi => exact h.start hi
    | @step k j xs e _ he ih =>
      obtain ⟨v,hv,le⟩ := ih
      obtain ⟨w,hw,le'⟩ := h.step hv he
      rw [← a.append]
      exact ⟨w,hw,trans le' (mono _ _ e le)⟩
  exact Optimum.of_induction h.sound (fun ⟨_, t, eq⟩ => eq ▸ covers t)

/-- Local inequalities certify minimum additive values. Right addition must
preserve order, even when increments can be negative. -/
theorem Closed.sum_optimum [AddMonoid V] [Preorder V] [AddRightMono V]
    {weight : E → V}
    (h : p.Closed (Accumulator.sum weight) (· ≤ ·) out) :
    Optimum (p.Attains (fun xs => (xs.map weight).sum)) (· ≤ ·) out :=
  h.optimum le_trans (fun _ _ e le => add_le_add_left le (weight e))

/-- A correct solver can always be substituted for a local certificate. -/
theorem closed_of_optimum (a : Accumulator f)
    (h : Optimum (p.Attains f) prefer out) : p.Closed a prefer out := by
  have covers {k v} (hv : p.Attains f k v) : ∃ w, out k = some w ∧ prefer w v := by
    cases eq : out k with
    | none => exact ((h.absent k).mp eq ⟨v,hv⟩).elim
    | some w => exact ⟨w,rfl,(h.found eq).2 v hv⟩
  refine ⟨fun e => (h.found e).1, fun hi => covers ⟨[],.start hi,rfl⟩, ?_⟩
  intro k j v e eq he
  obtain ⟨xs,t,rfl⟩ := (h.found eq).1
  exact covers ⟨xs ++ [e],t.step he,(a.append xs e).symm⟩

end Engine.Transitions
