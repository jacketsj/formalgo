import BlockFlow.Impl.CMGGame.LocalControlExact
import BlockFlow.Impl.CMGGame.LocalFlagsExact
import BlockFlow.Impl.CMGGame.NaturalRepairCapsExact
import BlockFlow.Impl.CMGGame.RationalAuxScale

/-! The common auxiliary denominator is the exact source envelope.
Round mode ignores the unneeded outer boundary table, allowing the
empty-column fast path with no additional vertex allocation. -/

namespace BlockFlow.Impl.CMGGame.NaturalCapsWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open CMGPrep.NaturalDegree LocalFlagsWords
variable {n m : Nat} (G : Digraph n m)

def roundInput (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat)
    (on a b : Fin n → Bool) (w : Fin n → Nat) (p : Params) : Input :=
  (CMGPrep.NaturalWeightsWords.source G D c P on,p,0,boolWords a,boolWords b,List.ofFn w,[])

-- Sketch: Mode zero never reads the outer column.
theorem round_outer (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat)
    (on a b : Fin n → Bool) (w o : Fin n → Nat) (p : Params) :
    output (roundInput G D c P on a b w p)=output (source G D c P on a b w o p 0) := by
  refine Prod.ext rfl ?_
  apply List.map_congr_left
  intro i hi
  change (if i < m then _ else if i < m+n then _ else if i < m+2*n then _ else _)=(if i < m then _ else if i < m+n then _ else if i < m+2*n then _ else _)
  by_cases h₁ : i < m
  · rw [if_pos h₁,if_pos h₁]; rfl
  by_cases h₂ : i < m+n
  · rw [if_neg h₁,if_neg h₁,if_pos h₂,if_pos h₂]; rfl
  by_cases h₃ : i < m+2*n
  · rw [if_neg h₁,if_neg h₁,if_neg h₂,if_neg h₂,if_pos h₃,if_pos h₃]
    simp [sourceArm,mode,roundInput,source,boolWords]; rfl
  · rw [if_neg h₁,if_neg h₁,if_neg h₂,if_neg h₂,if_neg h₃,if_neg h₃]; rfl

-- Sketch: The canonical positive ratios have exactly the source
-- denominators, with the common factor of two for the hub arm.
theorem grid_source (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat)
    (on a b : Fin n → Bool) (w o : Fin n → Nat) (ctl : LocalSetupWords.Control)
    (φ ε : ℚ) (hφ : LocalSetupWords.φ ctl=encode φ) (hε : LocalSetupWords.ε ctl=encode ε)
    (mode : Nat) :
    grid (source G D c P on a b w o (LocalSetupWords.params ctl) mode)=auxGrid D φ ε := by
  change D*(2*(LocalSetupWords.φ ctl).2*(LocalSetupWords.ε ctl).2)=_
  rw [hφ,hε]
  change D*(2*φ.den*ε.den)=D*(φ.den*ε.den*2)
  ring

-- Sketch: The exact four-block source lemma applies to the
-- empty-outer implementation, using the same public parameter values.
set_option maxHeartbeats 2000000 in
theorem round_source (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat)
    (on a b : Fin n → Bool) (w : Fin n → Nat) (ctl : LocalSetupWords.Control)
    (φ ε : ℚ) (hφ : LocalSetupWords.φ ctl=encode φ) (hε : LocalSetupWords.ε ctl=encode ε)
    (hD : 0<D) (hφ0 : 0≤φ) (hε0 : 0≤ε) :
    let x := roundInput G D c P on a b w (LocalSetupWords.params ctl)
    ∃ caps, evalRat (roundCaps G (numValue D ∘ c) on a b φ ε (numValue D ∘ w))=some caps ∧
      grid x=auxGrid D φ ε ∧ (output x).2.map (numValue (auxGrid D φ ε))=List.ofFn caps := by
  obtain ⟨hf,he,hfp,hep⟩ := LocalSetupWords.params_exact ctl φ ε hφ hε hφ0 hε0
  obtain ⟨caps,hc,hrows⟩ := round_exact G D c P on a b w (fun _ => 0) (LocalSetupWords.params ctl) hD hfp hep
  rw [hf,he] at hc
  have hg := grid_source G D c P on a b w (fun _ => 0) ctl φ ε hφ hε 0
  intro x
  refine ⟨caps,hc,hg,?_⟩
  rw [round_outer G D c P on a b w (fun _=>0),← hg]
  exact hrows

end BlockFlow.Impl.CMGGame.NaturalCapsWords
