import BlockFlow.Ipm.Nonlinear.Refine.CallPlan
import BlockFlow.Ipm.Nonlinear.Driver

/-!
# A concrete mathematical solver backend for the nonlinear driver

Paper §§5–6. Every live call uses the chosen independent retry tape.
An inexact block solver can supply responses satisfying a coordinate
residual and box certificate. Choosing the exact block equation gives
an unconditional mathematical backend.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open Engine BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver
open BlockFlow.Gen.Curvature Finset

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap)

/-- Local numerical service contract. The certificate is needed only
before the trial's stopping cutoff is reached. -/
def CallApprox (k : ℕ) (approx : Response c.saddle) : Prop :=
  ∀ r v, c.saddle.Dom r →
    (∑ i, |r i|) + ∑ j, |v j| < cutoff (initialBound c) → ∀ i,
      c.saddle.IsApproxBlockResponse r v i (rootError (initialBound c) k (callPlan c k))
        (approx r v i) ∧ ∀ j, |approx r v i j| ≤ responseBound (initialBound c)

-- Sketch: The exact response has zero residual and its coordinate
-- bound follows from the norm estimate and the initial budget.
theorem exact_callApprox (k : ℕ) : CallApprox c k (callResponse c) := by
  intro r v hr hreg i
  have hresp := callResponse_spec c
  have he := hresp r v hr i
  have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hY : 0 ≤ priceBound (initialBound c) := by unfold priceBound responseBound cutoff; positivity
  have hω := (rootError_pos (S := c.saddle) (k := k) (Lc := k * (2 * overlap + 1))
    hU hY (callRadius_pos c) c.valid.eta_pos (callLip_nonneg c)
    (show 0 ≤ (2 * overlap + 1 : ℝ) by positivity)).le
  obtain ⟨rs, vs, hsol, hu⟩ := call_initial c
  have hbound : 7 * (c.saddle.N + c.saddle.p + cutoff (initialBound c)) ≤
      responseBound (initialBound c) := by unfold responseBound; linarith [hu.dim]
  refine ⟨⟨he.1, he.2.1, ?_⟩, (exact_response_bound hresp hr hreg hbound i).1⟩
  intro j hj
  rw [he.2.2 j hj, sub_self, abs_zero]
  exact hω

-- Sketch: Combine the local regularity, initial budget and certified
-- inexact response with the sparse retry theorem.
theorem call_almost (k : ℕ) (hk : BlockWidth I k)
    (approx : Response c.saddle) (ha : CallApprox c k approx) (t : ℕ) :
    Almost (tape (callPlan c k).D (callPlan c k).K t) (fun gs =>
      ∃ z, result c.saddle approx c.params.eta
        (rate (initialBound c) ((2 * overlap + 1 : ℝ) * k)) (cutoff (initialBound c))
        (callPlan c k).D (callPlan c k).K gs = some z ∧ Algo.Passes c.saddle c.params.eta z)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  have ht := c.trimmedInv
  refine trimmed_solve_almost_with d.curvature d.connected d.edges d.eps_pos d.eps_le ht
    c.cuts c.quality c.reply.property hk c.params c.valid c.hyp approx
    (callPlan_budget c k) ?_ t
  dsimp only
  intro rs vs hsol hu
  have hdim := system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp c.active.ipm.1.tau_pos.le hk
  exact approx_region_chosen hu hdim hk.1 (callResponse_spec c) (callRadius_pos c)
    c.valid.eta_pos (callLip_nonneg c) (by positivity) ha (call_local c hsol hu)

/-- Decode the successful trial into the dependent accepted iterate. -/
noncomputable def decode (k : ℕ) (approx : Response c.saddle)
    (gs : List (Trial (callPlan c k).D (callPlan c k).K)) : Option c.Accepted :=
  match h : result c.saddle approx c.params.eta
      (rate (initialBound c) ((2 * overlap + 1 : ℝ) * k)) (cutoff (initialBound c))
      (callPlan c k).D (callPlan c k).K gs with
  | none => none
  | some z => some ⟨z, result_passes c.saddle approx _ _ _ _ _ gs z h⟩

-- Sketch: Push the passing trial event through the decoder.
theorem decode_almost (k : ℕ) (hk : BlockWidth I k)
    (approx : Response c.saddle) (ha : CallApprox c k approx) (t : ℕ) :
    Almost ((tape (callPlan c k).D (callPlan c k).K t).map (decode c k approx))
      (fun out => out ≠ none) (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  apply Almost.map
  refine (call_almost c k hk approx ha t).monoOn ?_
  intro gs _ hg
  obtain ⟨z, hz, _⟩ := hg
  unfold decode
  split
  · rename_i heq
    exact False.elim ((Option.some_ne_none z) (hz.symm.trans heq))
  · exact Option.some_ne_none _

/-- A solver built from any certified inexact response family. -/
noncomputable def approxBackend (d : Problem I) (q : ℝ) (overlap t k : ℕ)
    (hk : BlockWidth I k) (approx : ∀ c : Call d q overlap, Response c.saddle)
    (ha : ∀ c, CallApprox c k (approx c)) : Solver d q overlap t where
  draw c := (tape (callPlan c k).D (callPlan c k).K t).map (decode c k (approx c))
  almost c := decode_almost c k hk (approx c) (ha c) t

/-- The exact mathematical block backend needs no numerical service premise. -/
noncomputable def exactBackend (d : Problem I) (q : ℝ) (overlap t k : ℕ)
    (hk : BlockWidth I k) : Solver d q overlap t :=
  approxBackend d q overlap t k hk callResponse (fun c => exact_callApprox c k)

end BlockFlow.Ipm.Nonlinear.Refine
