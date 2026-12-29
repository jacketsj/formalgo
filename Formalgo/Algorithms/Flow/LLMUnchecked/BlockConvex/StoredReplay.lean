import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Tape
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Application
import BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup.ExactTape

set_option linter.all false

/-! # One Boolean tape for graph sampling and stored trials
Use the original bit budget, including its edgeless branch. The
cursor and the certificate are checked even on malformed tapes.
The risk bound uses the full fair tape of the specified length.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.StoredTape
open BlockFlow BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open Tape.Installed.Packed Words.Runtime

structure Source {I : BlockInstance} (d : Problem I) (a : ℕ) where
  family : CallSetup.Family d a (Block.width I)
  programs : Programs family

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
    (h : Valid I f₀ L ε δ) (a : ℕ)

abbrev Sources := ∀ hm, Source (h.problem hm) a

noncomputable def run (p : Sources h a) (bits : List Bool) : Option (ExitResult I) × ℕ :=
  if hm : 1 ≤ I.m then
    let out := installedTape (p hm).programs (bits.map Bool.toNat) 0
    (out.1.map (I.restore f₀),out.2)
  else (some ⟨f₀,0⟩,0)

theorem Source.bound {d : Problem I} {a : ℕ} (p : Source d a) :
    let f := fun bits : List Bool => installedTape p.programs (bits.map Bool.toNat) 0
    (fairBits (Tape.Installed.installedBudget a d)).toOuterMeasure
      {bits | (f bits).1 = none} ≤ ENNReal.ofReal (1 / d.R ^ a) ∧
    ∀ bits, (f bits).2 ≤ Tape.Installed.installedBudget a d ∧
      ∀ o, (f bits).1 = some o → I.Certified d.ε d.δ o.flow o.price :=
  by
    rw [show fairBits = Gen.tapePMF (Engine.Independent.Law.uniform Bool) from rfl]
    exact installedTransfer p.programs

theorem transfer (p : Sources h a) :
    (fairBits (bitBudget h a)).toOuterMeasure {bits | (run h a p bits).1 = none} ≤
      ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) ∧
    ∀ bits, (run h a p bits).2 ≤ bitBudget h a ∧
      ∀ o, (run h a p bits).1 = some o → I.Certified ε δ o.flow o.price := by
  by_cases hm : 1 ≤ I.m
  · have H := (p hm).bound
    simp only [bitBudget,run,dif_pos hm]
    constructor
    · simp only [Option.map_eq_none_iff]
      rw [← show (h.problem hm).R = max 2 (I.R f₀ L ε δ) from rfl]
      exact H.1
    · intro bits
      refine ⟨(H.2 bits).1,?_⟩
      intro o ho
      obtain ⟨r,hr,he⟩ := Option.map_eq_some_iff.mp ho
      subst o
      exact BlockInstance.restore_certified h.start ((H.2 bits).2 r hr)
  · simp only [bitBudget,run,dif_neg hm]
    exact ⟨by simp,fun _ => ⟨le_rfl,fun o ho => by
      cases Option.some.inj ho
      exact BlockInstance.empty_certified h.start hm h.relative.1 h.additive⟩⟩


noncomputable def flows (p : Sources h a) :=
  (fairBits (bitBudget h a)).map (fun bits =>
    (run h a p bits).1.map ExitResult.flow)

theorem law (p : Sources h a) : FlowLaw I ε δ a (flows h a p) := by
  let μ := (fairBits (bitBudget h a)).map (fun bits => (run h a p bits).1)
  have H := transfer h a p
  have hr : μ none ≤ ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) := by
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    exact H.1
  have hc : ∀ {o}, some o ∈ μ.support → I.Certified ε δ o.flow o.price := by
    intro o ho
    rw [PMF.support_map] at ho
    obtain ⟨bits,_,he⟩ := ho
    exact (H.2 bits).2 o he
  have he := projectLaw h a μ hr hc
  unfold μ at he
  rw [PMF.map_comp] at he
  exact he

noncomputable def oracle : Sources h a := fun hm =>
  ⟨Exact.family (h.problem hm) (L:=L) h.smooth a,
    RawSetup.exactPrograms (h.problem hm) a (L:=L) h.smooth⟩

end Formalgo.Algorithms.BlockConvexFlow.StoredTape
