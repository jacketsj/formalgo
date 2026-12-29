import BlockFlow.Impl.Services.TicketMeasure

/-!
# Represented ticket size on all reply paths

The ticket keeps the exact represented family returned by the eager
hierarchy, including row order. Its settings counts are public plan
fields and its draw list has the prescribed retry length. These
structural facts do not require hierarchy mixing or scalar correctness.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level
open BlockFlow.Impl.Runtime BlockFlow.Impl.Hierarchy BlockFlow.Impl.Settings

variable {V : Type} [Inhabited V]

-- Sketch: A universal result property can be moved inside a
-- pathwise postcondition by induction on its request tree.
theorem ensures_all {Q A X : Type} {R : Q → Type} (p : Method R A)
    (P : X → A → Prop) (h : ∀ x, p.Ensures (P x)) :
    p.Ensures (fun a => ∀ x, P x a) := by
  induction p with
  | done x => exact h
  | call q k ih => exact fun r => ih r (fun x => h x r)

/-- The original represented rows, with their exact order, have
the all-path dimensions and weighted storage bounds. -/
def GraphFamilyReady (t : Scope) (r : Online.Request V)
    (f : Sampling.Family (r.n + r.m)) : Prop :=
  t.matchesRequest r = true ∧
  r.n + r.m ≤ Online.bound r.ell ∧
  f.count ≤ levelCountBound (Online.bound r.ell) * (r.n + r.m) ∧
  Buckets.size f.rows ≤ levelCountBound (Online.bound r.ell) * (r.n + r.m) ∧
  ∀ w : Fin (r.n + r.m) → ℕ,
    familyWeight w f ≤ levelCountBound (Online.bound r.ell) * ∑ u, w u

-- Sketch: The restricted graph service returns a family only at
-- the matching scope. Its erasure preserves all original row
-- contents and their unconditional size and weighted volume.
theorem graphMeasuredLower_family (a : ℕ) (f : Controls V) (t : Scope)
    (r : Online.Request V) :
    (graphMeasuredLower a f t (.cuts r)).Ensures (fun out =>
      ∀ rows, out.1 = some rows → GraphFamilyReady t r rows) := by
  simp only [graphMeasuredLower]
  split
  · rename_i h
    rw [Method.ensures_bind]
    let p := fullMeasuredGraphM a r
    have hw : p.Ensures (fun out => ∀ (w : Fin (r.n + r.m) → ℕ) rows,
        out.1 = some rows → familyWeight w rows ≤ levelCountBound (Online.bound r.ell) * ∑ u, w u) :=
      ensures_all p _ (fullMeasuredGraphM_weight a r)
    refine ((Method.ensures_both (fullMeasuredGraphM_size a r) hw).link _).weaken ?_
    intro out hout
    apply (Method.ensures_pure _ _).mpr
    intro rows hr
    obtain ⟨hc, hs, hv⟩ := hout.1 rows hr
    exact ⟨h, hv, hc, hs, fun w => hout.2 w rows hr⟩
  · exact (Method.ensures_pure _ _).mpr (by intro _ h; cases h)

/-- A completed ticket is assembled from its actual represented
-- family, deterministic integer counts and retry list. -/
def TicketReady (a limit : ℕ) (t : Scope) (r : Online.Request V) (x : Ticket V) : Prop :=
  ∃ (f : Sampling.Family (r.n + r.m)) (d : Sampling.Settings V)
      (gs : List (Fin d.it → Fin (2 ^ d.bits) × Fin (2 ^ d.bits))),
    x = Sampling.assemble f d gs ∧ GraphFamilyReady t r f ∧
    gs.length = (a + 15) * r.ell ∧
    d.bits = (settingsPlan a ⟨r.m, r.ell, r.left, f.count⟩).value.trial.bits ∧
    d.up = (settingsPlan a ⟨r.m, r.ell, r.left, f.count⟩).value.trial.up ∧
    d.down = (settingsPlan a ⟨r.m, r.ell, r.left, f.count⟩).value.trial.down ∧
    d.bis = (settingsPlan a ⟨r.m, r.ell, r.left, f.count⟩).value.trial.bis ∧
    d.it = (settingsPlan a ⟨r.m, r.ell, r.left, f.count⟩).value.trial.K ∧
    d.cost ((a + 15) * r.ell) ≤ limit

-- Sketch: A nonrejected generator returns the actual sampled list,
-- which contains exactly the requested number of independent trials.
theorem generateMeasured_ready (limit t : ℕ) {v : ℕ}
    (f : Sampling.Family v) (d : Sampling.Settings V) :
    (Sampling.generateMeasured limit t f d).Ensures (fun out =>
      ∀ x, out.1 = some x →
      ∃ (gs : List (Fin d.it → Fin (2 ^ d.bits) × Fin (2 ^ d.bits))),
        x = Sampling.assemble f d gs ∧ gs.length = t ∧ d.cost t ≤ limit) := by
  unfold Sampling.generateMeasured
  split
  · rename_i h
    rw [Method.ensures_bind]
    refine (Sampling.repeatDraw_length
      (Coin.pairs (Method.ask (R := Sampling.Answer V) .bit) d.bits d.it) t).weaken ?_
    intro gs hgs
    apply (Method.ensures_pure _ _).mpr
    intro x hx
    exact ⟨gs, (Option.some.inj hx).symm, hgs, h⟩
  · exact (Method.ensures_pure _ _).mpr (by intro _ h; cases h)

-- Sketch: The measured settings plan retains the original integer
-- counts and the graph family is neither altered nor reordered.
theorem ticketMeasuredM_ready (a limit : ℕ) (t : Scope) (r : Online.Request V) :
    (ticketMeasuredM a limit t r).Ensures (fun out =>
      ∀ x, out.1 = some x → TicketReady a limit t r x) := by
  unfold ticketMeasuredM
  rw [Method.ensures_bind]
  refine (graphMeasuredLower_family a (settingsM a) t r).weaken ?_
  intro g hg
  cases he : g.1 with
  | none => exact (Method.ensures_pure _ _).mpr (by intro _ h; cases h)
  | some f =>
    let s : Sampling.Shape := ⟨r.m, r.ell, r.left, f.count⟩
    have hc := dataM_counts (V := V) (settingsPlan a s).value
    change ((settingsMeasuredM a s).link scalar >>= _).Ensures _
    rw [Method.ensures_bind]
    have hd : (settingsMeasuredM (V := V) a s).Ensures (fun d =>
      d.1.bits = (settingsPlan a s).value.trial.bits ∧
      d.1.up = (settingsPlan a s).value.trial.up ∧
      d.1.down = (settingsPlan a s).value.trial.down ∧
      d.1.bis = (settingsPlan a s).value.trial.bis ∧
      d.1.it = (settingsPlan a s).value.trial.K) := by
      unfold settingsMeasuredM
      rw [Method.ensures_bind]
      exact hc.weaken fun d h => (Method.ensures_pure _ _).mpr h
    refine (hd.link _).weaken ?_
    intro d hd
    rw [Method.ensures_bind]
    refine ((generateMeasured_ready limit ((a + 15) * r.ell) f d.1).link _).weaken ?_
    intro out hout
    apply (Method.ensures_pure _ _).mpr
    intro x hx
    obtain ⟨gs, rfl, hgs, hcap⟩ := hout x hx
    refine ⟨f, d.1, gs, rfl, hg f he, hgs, hd.1, hd.2.1, hd.2.2.1,
      hd.2.2.2.1, hd.2.2.2.2, hcap⟩

end BlockFlow.Impl.Services
