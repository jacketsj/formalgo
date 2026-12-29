import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.QuantizeQuality
import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.QualitySlack
import BlockFlow.Impl.Hierarchy.RationalReliable

/-! # Rounded hierarchy with one-sided approximated capacities

The final cut enumeration has a stronger quality certificate than
the public interface requires. Preserve its exact row representation
and use that spare allowance to transfer from the approximated
capacities. The original round count, hierarchy depth and risk remain
valid for the smaller capacities.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open Engine BlockFlow.Gen.CutCoords BlockFlow.Approx.Level BlockFlow.Approx
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Services BlockFlow.Impl.Sampling
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c w : Fin m → ℝ}

-- Sketch: Read the final prefix's exact mixing and routing
-- certificates, including its crossing-free top. Twice its quality
-- is bounded by the existing public coefficient. Transfer the
-- cut-feasible tests and retain the identical grouped row layout.
theorem final_approx_family (p : Params G c) (B a : ℕ) (h : Tuned p B a)
    (hle : ∀ e, c e ≤ w e) (hge : ∀ e, w e ≤ 2*c e)
    (s : PrefixData n) (hv : Prefix.Valid G c p.α p.β s.model)
    (hl : s.length = p.levels) :
    Constructed G w B a (some (refinementDataPlan s).value.family) := by
  let d := (refinementDataPlan s).value
  have hL : s.length ≤ levelCountBound B := hl ▸ p.levelBudget_le B h.vertices h.edges h.capacity
  have hv' : BlockFlow.Approx.Hyp G c s.model.labels p.levels p.α p.β := by
    rw [← hl]; exact hv
  have htop := p.no_cross hv'
  change ∀ e, ¬ BlockFlow.Approx.CrossP G (s.model.labels (p.levels-1)) e at htop
  rw [← hl] at htop
  have hs := d.cutLayers.sparseGuarantee p.pos hv htop
  have hα := p.twice_alpha_le_bound B (gameExponent a) h.vertices h.edges h.capacity h.accuracy
  have hβ := p.beta_le_bound B (gameExponent a) h.vertices h.edges h.capacity h.accuracy
  change p.β ≤ _ at hβ
  have ha0 : 0 ≤ p.α := le_trans zero_le_one (le_max_left ..)
  have hb0 : 0 ≤ p.β := le_trans zero_le_one (le_max_left ..)
  have hquality : 2 * (16 * (s.length:ℝ)^2 * p.α * p.β) ≤ (qualityBound B (gameExponent a):ℝ) := by
    calc
      _ = 16 * (s.length:ℝ)^2 * (2*p.α) * p.β := by ring
      _ ≤ _ := quality_le_bound hL (by positivity) hb0 hα hβ
  have hg := transfer G (fun e => (p.pos e).le) hle hge (by positivity) hquality hs
  exact ⟨d.cutLayers.cuts,d.family.rows.cast d.family_count,
    congrArg some (family_cast d.family d.family_count),d.family_rep,
    ⟨hg.quality,hg.cover,fun v => (hg.overlap v).trans hL,hg.nonempty⟩⟩

-- Sketch: Apply the existing rounded prefix theorem and the
-- strengthened final-family guarantee on its successful states.
-- The same risk calculation pays for all game calls.
theorem approx_builder_almost (p : Params G c) (B a : ℕ) (h : Tuned p B a)
    (hW : p.W = (B:ℝ)+1) (hle : ∀ e, c e ≤ w e) (hge : ∀ e, w e ≤ 2*c e) :
    Almost ((roundedBuilderReal G c B a).interpret BlockFlow.Impl.Level.provide)
      (Constructed G w B a) (ENNReal.ofReal (1/((B:ℝ)+1)^a)) := by
  unfold roundedBuilderReal roundedBuilderM
  rw [Method.interpret_bind]
  have hp := roundedPrefixM_almost p (fun D z => pure (gridFloorReal D z)) (fun _ _ => rfl)
    B (gameExponent a) h.vertices h.edges hW h.accuracy
  apply BlockFlow.Impl.Level.risk_mono (hp.bind (ε := 0) ?_) ?_
  · intro s _ hs
    exact Almost.pure_of (final_approx_family p B a h hle hge s hs.1 hs.2) _
  · rw [add_zero]
    apply h.risk
    have hd : ENNReal.ofReal p.δ ≤ 4 * ENNReal.ofReal p.δ := by
      simpa only [one_mul] using
        (mul_le_mul_left (show (1:ℝ≥0∞)≤4 by norm_num) (ENNReal.ofReal p.δ))
    exact hd

-- Sketch: Couple the rational builder to the exact real program
-- on the represented capacities. The stronger quality event on
-- the target weights is inherited through the identical sign law.
theorem finite_approx_almost (G : Digraph n m) (c : Fin m → ℚ) (w : Fin m → ℝ) (B a : ℕ)
    (hB : 1 ≤ B) (hn : n ≤ B) (hm : m ≤ B) (hc : ∀ e, 1 ≤ c e)
    (hu : ∀ e, c e ≤ (B:ℚ)+1) (hle : ∀ e, (c e:ℝ) ≤ w e) (hge : ∀ e, w e ≤ 2*(c e:ℝ)) :
    Almost ((finiteBuilder G c B a).interpret BlockFlow.Impl.Level.signProvide)
      (fun x => ∃ y, x=some y ∧ Constructed G w B a y)
      (ENNReal.ofReal (1/((B:ℝ)+1)^a)) := by
  rw [finiteBuilder_law G c B a (roundedBuilderRat_link_of_fair G c B a (fairLink B (gameExponent a)))]
  let p : Params G (fun e => (c e:ℝ)) :=
    ⟨Fin.val,(B:ℝ)+1,by positivity,fun e => by exact_mod_cast hc e,
      fun e => by exact_mod_cast hu e,1/((B:ℝ)+1)^gameExponent a,by positivity⟩
  have h := approx_builder_almost p B a ⟨hB,hn,hm,le_rfl,rfl⟩ rfl hle hge
  exact Almost.map _ (h.monoOn fun y _ hy => ⟨y,rfl,hy⟩)

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy
