import BlockFlow.Impl.Services.GraphMeasuredLower
import BlockFlow.Impl.Services.EagerFamilySize
import BlockFlow.Impl.Settings.MeasuredService
import BlockFlow.Impl.Sampling.GenerateMeasure

/-!
# Fully measured numerical ticket service

A fresh solver ticket uses the actual measured graph service,
the deterministic settings plan and the measured paired-draw
generator. Their order and values are the same as the original
separated sampling interface. This composition retains the charges
on every branch, including invalid shape, graph failure and a
rejected bit guard.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Impl.Runtime BlockFlow.Approx.Level
open BlockFlow.Impl.Settings BlockFlow.Impl.Hierarchy

variable {V : Type} [Inhabited V]

/-- One actual ticket request with all three service meters. -/
def ticketMeasuredM (a limit : ℕ) (t : Scope) (r : Online.Request V) :
    Method (Reply V) (Option (Ticket V) × ℕ) := do
  let g ← graphMeasuredLower a (settingsM a) t (.cuts r)
  match g.1 with
  | none => pure (none, g.2 + 4)
  | some f =>
    let s : Sampling.Shape := ⟨r.m, r.ell, r.left, f.count⟩
    let d ← (settingsMeasuredM a s).link scalar
    let out ← (Sampling.generateMeasured limit ((a + 15) * r.ell) f d.1).link
      ((withEagerHierarchy a (settingsM a)).restrict t).lower
    pure (out.1, g.2 + d.2 + out.2 + 8)

-- Sketch: Erase the graph meter and then the settings meter.
-- The actual generated table and bit guard are unchanged.
theorem ticketMeasuredM_value (a limit : ℕ) (t : Scope) (r : Online.Request V) :
    Prod.fst <$> ticketMeasuredM a limit t r =
      (Sampling.supply a limit r).link ((withEagerHierarchy a (settingsM a)).restrict t).lower := by
  unfold ticketMeasuredM Sampling.supply
  rw [Method.link_bind, Method.link_ask, ← graphMeasuredLower_value, ← bind_pure_comp, bind_assoc,
    ← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => graphMeasuredLower a (settingsM a) t (.cuts r) >>= h)
  funext g
  simp only [pure_bind]
  cases hg : g.1 with
  | none => rfl
  | some f =>
    rw [bind_assoc, Method.link_bind, Method.link_ask]
    let s : Sampling.Shape := ⟨r.m, r.ell, r.left, f.count⟩
    change _ = ((settingsM a s).link scalar >>= _)
    conv_rhs => rw [← settingsMeasuredM_value, ← Method.map_link, ← bind_pure_comp, bind_assoc]
    apply congrArg (fun h => (settingsMeasuredM a s).link scalar >>= h)
    funext d
    simp only [pure_bind]
    rw [bind_assoc]
    simp only [pure_bind]
    rw [bind_pure_comp, Method.map_link, Sampling.generateMeasured_value]

/-- Lower the original online interface directly, retaining
the complete numerical-ticket service charge. -/
def ticketMeasuredLower (a limit : ℕ) (t : Scope) :
    ∀ q : Online.Query V, Method (Reply V) (Online.Reply V q × ℕ)
  | .inl q => do
    let out ← scalar q
    pure (out, 0)
  | .inr r => ticketMeasuredM a limit t r

-- Sketch: The scalar request forwards directly. A ticket request
-- composes the graph, settings and paired-draw erasure theorem.
theorem ticketMeasuredLower_value (a limit : ℕ) (t : Scope) (q : Online.Query V) :
    Prod.fst <$> ticketMeasuredLower a limit t q =
      (Sampling.lower a limit q).link ((withEagerHierarchy a (settingsM a)).restrict t).lower := by
  cases q with
  | inl q => rfl
  | inr r => exact ticketMeasuredM_value a limit t r

end BlockFlow.Impl.Services
