import BlockFlow.MaxFlow.Bridge.FiniteSearchBudget
import BlockFlow.Algo.FiniteTapeFlow

/-!
# Lifting provider allowances to the public bit-list program

The three work fields count the numerical search, including
hierarchy construction. The independent digit allowance covers
every path, so the tape can be fixed before replay. The public
normalization and verifier use their separate machine bounds.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Independent BlockFlow.Gen BlockFlow.Impl.Finite.Outer
open BlockFlow.Ipm.Driver Resource

variable (P : Input) (provider : ProviderFamily)

/-- Conditional provider allocations for each valid threshold.
The cursor and its reply may be arbitrary. -/
def ProviderFamily.Priced (a : ℕ) (bill : Input → FiniteWork) (digits : Input → ℕ) :=
  ∀ P : Input, (∀ e, 0 < P.cap e) →
    FiniteProvider.Bounded P 240 (provider P a) (bill P) ∧
    ∀ F, F ≤ P.capSum → ∀ b, Setup.Rep P F b → ∀ S, S ≤ 2^(240*b.ell) →
      ∀ c q, (provider P a F b S c q).Within randomPrice (digits P)

variable {bill : Input → FiniteWork} {digits : Input → ℕ} {a : ℕ}

/-- The exact unamplified request count after charging one
bit per requested sign. -/
noncomputable def digitLimit (digits : Input → ℕ) :=
  (P.searchBudget+1) * ((loopLimits (scaleBits P.decisionScale)).fuel * digits P)

-- Sketch: Pay for the link before erasing the returned proposal.
theorem finiteDigits (h : provider.Priced (a+2) bill digits) :
    (finiteFlowM provider a (Check.graph P)).Within (fun _ => 1)
      (P.normalized.digitLimit digits) := by
  rw [finiteFlowM_graph]
  apply Method.Within.map
  exact (P.normalized.finiteSearch_within _ _ P.normalized.endpoints_eq
    P.normalized.capacities_eq 240 le_rfl _ randomPrice _
    (h _ P.normalized_positive).2).link drawRandom drawRandom_within

-- Sketch: The output projection retains the three recorded counters.
-- Apply the all-path invariant through the bit link and replay.
theorem finiteMeter (h : provider.Priced (a+2) bill digits) (xs : List (Fin 2)) :
    total (finiteTape provider a (Check.graph P) xs).work ≤
      total (P.normalized.finiteSearchBill (ell P) 240 (bill P.normalized)) := by
  have hs := P.normalized.finiteSearch_work P.normalized_positive _ _
    P.normalized.endpoints_eq P.normalized.capacities_eq 240 le_rfl _ _
    (h _ P.normalized_positive).1
  unfold finiteTape
  rw [finiteFlowM_graph]
  refine BinaryReplay.sound (P := fun z : FiniteMeter Return.Output => total z.work ≤ _) ?_ _
  rw [Method.ensures_map]
  exact (hs.link drawRandom).weaken fun _ hx => total_mono hx

/-- Uniform near-linear resource and success contract of a finite
search, with the coefficient and degree fixed before the graph. -/
def ProviderFamily.Efficient (a : ℕ) :=
  ∃ C d : ℕ, ∀ P : Input,
    let n := C * (P.m + 1) * P.inputBits ^ d
    (finiteFlowM provider a (Check.graph P)).Within (fun _ => 1) n ∧
    (∀ xs, total (finiteTape provider a (Check.graph P) xs).work ≤ n) ∧
    (∀ xs o, P.finiteTapeAnswer provider a xs = some o → P.MaxFlowSolved o) ∧
    (Law.uniform (Fin 2)).probability n
      (fun xs => P.finiteTapeAnswer provider a xs = none) ≤ 1 / ((P.m : ℚ) + 1) ^ a

-- Sketch: Use one monomial for the sum of the two budgets.
-- Replay has the exact success law at that length.
theorem ProviderFamily.efficient (hp : provider.Reliable)
    (h : provider.Priced (a+2) bill digits)
    (hw : Linear (fun P => total (bill P.normalized)))
    (hb : Linear (fun P => digits P.normalized)) :
    provider.Efficient a := by
  have ht := searchWork (bill := fun P => bill P.normalized) 240 hw
  have hd := searchDigits (b := fun P => digits P.normalized) hb
  obtain ⟨C,d,hC⟩ := (hd.add ht).bound
  refine ⟨C,d,fun P => ?_⟩
  have hn := (P.finiteDigits provider h).mono ((Nat.le_add_right _ _).trans (hC P))
  exact ⟨hn,fun xs => (P.finiteMeter provider h xs).trans ((Nat.le_add_left _ _).trans (hC P)),
    fun xs _ hx => P.finiteTape_sound provider a xs hx, P.finiteTape_failure provider hp hn⟩

end BlockFlow.MaxFlow.Input
