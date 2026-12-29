import BlockFlow.Impl.CMGPrep.RationalRawBound
import BlockFlow.Impl.CMGPrep.RationalGreedyBound
import BlockFlow.Impl.CMGPrep.GreedyMatching

/-!
# Width of the actual greedy matching provider

An incoming fair vector has one common denominator. All later
operations have a deterministic grid: public scale, sparse signed
incidence, bounded record elimination and the common divisor 24.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Impl.Shortcut

variable {n m D E M N k : ℕ}

/-- Every record of the matching uses this shared denominator. -/
def matchingGrid (D E : ℕ) (φ : ℚ) : ℕ := pruneGrid E (rawGrid D φ)

/-- Uniform magnitude bound of retained matching amounts. -/
def matchingMass (m k M N : ℕ) : ℕ := max 24 (max N (rawInputMass m k M))

/-- Uniform arithmetic width of all matching phases. -/
def matchingWidth (D E m k M N : ℕ) (φ : ℚ) : ℕ :=
  max (max (rawScaleBits k) (gridWidth D M))
    (max (gridWidth (rawGrid D φ) (rawInputMass m k M))
      (gridWidth (matchingGrid D E φ) (matchingMass m k M N)))

-- Sketch: Raw preparation's common grid gives the shortcut input
-- envelope. Retain the existing sparse size limit and apply the
-- greedy prune using the checked grid for requested degrees.
theorem greedyMatchingM_bound (G : Digraph n m) (φ : ℚ) (hφ : RatWidth k φ)
    (f : Fin (m+(n+(n+n))) → ℚ) (blocked left : Fin n → Bool) (d : Fin n → ℚ)
    (hf : ∀ e, GridBound D M (f e)) (hd : ∀ v, GridBound E N (d v))
    (hD : 0 < D) (hE : 0 < E) :
    WidthBounded (matchingWidth D E m k M N φ) (greedyMatchingM G φ f blocked left d)
      (fun out => ∀ u, out = some u → ∀ a ∈ u.records,
        GridBound (matchingGrid D E φ) (matchingMass m k M N) a.amount) := by
  unfold greedyMatchingM matchingWidth
  let F := rawGrid D φ
  let S := rawInputMass m k M
  have hF : 0 < F := Nat.mul_pos (rawScale φ).den_pos hD
  refine ((rawM_bound G φ hφ f blocked hf hD).widen (by
    exact max_le_max le_rfl (le_max_left ..))).bind fun raw hr => ?_
  have ht := decompose_trace G raw.flow raw.source raw.sink hr.1 hr.2.1 hr.2.2 hF
    (Nat.le_pow_clog (by decide : 1 < 2) F)
    (Nat.le_pow_clog (by decide : 1 < 2) S)
  have hp := decompose_bounded G raw.flow raw.source raw.sink hr.1 hr.2.1 hr.2.2
  have he : RatWidthTrace (gridWidth F S) (decompose G raw.flow raw.source raw.sink) := ht
  have hB : WidthBounded (gridWidth F S) (decompose G raw.flow raw.source raw.sink)
    (fun out => ∀ u, out = some u → ∀ a ∈ u.records, a.Bounded F S) := ⟨he,hp⟩
  refine (hB.widen ((le_max_left _ _).trans (le_max_right _ _))).bind fun out ho => ?_
  cases out with
  | none => exact RatBounded.pure (by simp)
  | some u =>
    have hb : ∀ a ∈ u.records.take (m+2*n), a.Bounded F S :=
      fun a ha => ho u rfl a (List.mem_of_mem_take ha)
    refine ((greedyPrune_bound d left _ hd hb hE hF).widen
      ((le_max_right _ _).trans (le_max_right _ _))).bind fun es hes => RatBounded.pure ?_
    intro r hr
    obtain rfl := Option.some.inj hr
    exact hes

end BlockFlow.Impl.CMGPrep
