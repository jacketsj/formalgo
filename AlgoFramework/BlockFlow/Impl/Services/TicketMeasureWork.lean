import BlockFlow.Impl.Services.TicketReady

/-!
# Complete measured numerical ticket allowance

The graph service bounds the actual successful family size on every
path, independently of the scalars. This allows the deterministic
settings plan to use its public shape-width estimate. Positive edge
population makes the prepaid bit allowance control all pair record
writes. Empty draws and trial headers are charged separately.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Impl.Runtime BlockFlow.Impl.Settings
open BlockFlow.Impl.Hierarchy BlockFlow.Approx.Level

variable {V : Type} [Inhabited V]

/-- Structural allowance of one ticket, including its graph,
public settings and generated trial records. -/
def ticketStructuralFee (a limit : ℕ) (t : Scope) : ℕ :=
  let W := measuredSettingsWidth a t.ell
  t.graphFee (graphLowerCoefficient a) +
    (1000000000000 * W + 16) +
    (16 * limit + 8 * ((a + 15) * t.ell) + 8 * (settingsWidthCoeff * W + 1) + 32) + 8

-- Sketch: The scope and size guard bound the observed shape.
-- Compose graph cost and original family size, then the settings
-- work and positive bit length, then the actual generated tape.
theorem ticketMeasuredM_work (a limit : ℕ) (t : Scope) (r : Online.Request V)
    (he : 1 ≤ t.ell) (hm : 0 < t.m) :
    (ticketMeasuredM a limit t r).Ensures (fun out =>
      out.2 ≤ ticketStructuralFee a limit t) := by
  let F := t.graphFee (graphLowerCoefficient a)
  let W := measuredSettingsWidth a t.ell
  let b := 1000000000000 * W + 16
  let d := 16 * limit + 8 * ((a + 15) * t.ell) +
    8 * (settingsWidthCoeff * W + 1) + 32
  unfold ticketMeasuredM
  rw [Method.ensures_bind]
  refine (Method.ensures_both (graphMeasuredLower_work a (settingsM a) t 0 (.cuts r))
    (graphMeasuredLower_family a (settingsM a) t r)).weaken ?_
  intro g hg
  have hG : g.2 ≤ F := hg.1
  cases hv : g.1 with
  | none =>
    apply (Method.ensures_pure _ _).mpr
    change g.2 + 4 ≤ F + b + d + 8
    omega
  | some f =>
    obtain ⟨hmatch, hdim, hcount, hstorage, hweight⟩ := hg.2 f hv
    have hscope : r.n = t.n ∧ r.m = t.m ∧ r.ell = t.ell := by
      simpa [Scope.matchesRequest] using hmatch
    let s : Sampling.Shape := ⟨r.m, r.ell, r.left, f.count⟩
    have he' : 1 ≤ s.ell := by change 1 ≤ r.ell; rw [hscope.2.2]; exact he
    have hm' : 0 < s.m := by change 0 < r.m; rw [hscope.2.1]; exact hm
    have hmB : s.m ≤ Online.bound s.ell := (Nat.le_add_left r.m r.n).trans hdim
    have hc : s.count ≤ levelCountBound (Online.bound s.ell) * Online.bound s.ell :=
      hcount.trans (Nat.mul_le_mul_left _ hdim)
    change ((settingsMeasuredM a s).link scalar >>= _).Ensures _
    rw [Method.ensures_bind]
    refine ((settingsMeasuredM_work (V := V) a s he' hm' hmB hc).link _).weaken ?_
    intro ctrl hctrl
    have hW : measuredSettingsWidth a s.ell = W := by
      change measuredSettingsWidth a r.ell = measuredSettingsWidth a t.ell
      rw [hscope.2.2]
    rw [hW] at hctrl
    have hS : ctrl.2 ≤ b := hctrl.1
    have hbits := hctrl.2.2
    have ht : (a + 15) * r.ell = (a + 15) * t.ell := by rw [hscope.2.2]
    rw [Method.ensures_bind]
    refine ((Sampling.generateMeasured_work limit ((a + 15) * r.ell) f ctrl.1
      hctrl.2.1).link _).weaken ?_
    intro out hout
    apply (Method.ensures_pure _ _).mpr
    have hD : out.2 ≤ d := by
      change out.2 ≤ 16 * limit + 8 * ((a + 15) * r.ell) + 8 * (ctrl.1.bits + 1) + 32 at hout
      rw [ht] at hout
      refine hout.trans ?_
      unfold d
      omega
    change g.2 + ctrl.2 + out.2 + 8 ≤ F + b + d + 8
    omega

-- Sketch: A scalar handler has no ticket charge, and a ticket
-- handler fits the complete structural fee at the fixed scope.
theorem ticketMeasuredLower_work (a limit : ℕ) (t : Scope)
    (he : 1 ≤ t.ell) (hm : 0 < t.m) (hCost : ℕ) (q : Online.Query V) :
    (ticketMeasuredLower a limit t q).Ensures (fun out =>
      out.2 ≤ Online.price hCost (ticketStructuralFee a limit t) q) := by
  cases q with
  | inl q => exact fun _ => Nat.zero_le _
  | inr r => exact ticketMeasuredM_work a limit t r he hm

end BlockFlow.Impl.Services
