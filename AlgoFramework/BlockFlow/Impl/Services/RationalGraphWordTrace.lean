import BlockFlow.Impl.Services.RationalGraphCertifiedWidth
import BlockFlow.Impl.Finite.RationalLevelWordTrace

/-!
# Word execution of the measured finite graph service

The exact scalar path of the concrete graph service is certified
by one common compiled rational word program. Its sign tapes remain
external random replies. The measured second count bounds total
word-machine work, with structural work still counted separately.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Sampling
open BlockFlow.Impl.Finite.RationalService
open Formalgo MachineKit.Portable

/-- The actual rounded builder executed after the graph scale. -/
def scaledMeasuredBuilder {n m : ℕ} (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    Method (Level.Ret ℚ) (Option (Family n) × ℕ) :=
  roundedFullMeasuredBuilderM (fun D z => pure (gridFloorRat D z)) G
    (Method.readVector (rationalScalePlan w ell).value) (Online.bound ell) (a+1)

-- Sketch: Choose the common word program once. Apply the concrete
-- all-path trace to the measured finite builder, then copy its
-- computed result and query count into the graph service fields.
theorem finiteGraphGrid_word_trace :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (p : BlockFlow.Impl.Finite.RationalService.Program PC),
      ∀ {n m : ℕ} (G : Digraph n m) (num : Fin m → ℕ) (S ell a : ℕ),
        n ≤ Online.bound ell → m ≤ Online.bound ell → 0 < S →
        (∀ e, |(2:ℚ)^(25*ell)*((num e:ℚ)/S)| ≤ (Online.bound ell : ℚ)+1) →
        (finiteGraphSplitMeasuredM G (fun e => (num e:ℚ)/S) ell a).Ensures (fun out =>
          ∃ value work time, out.1 = value.1 ∧ out.2.2 = work ∧
            MixedCalls p (graphOperandBits ell a (graphInputBits S ell))
              (scaledMeasuredBuilder G (fun e => (num e:ℚ)/S) ell a) value work time ∧
            time ≤ work*(C*(24*graphOperandBits ell a (graphInputBits S ell)+77))) := by
  obtain ⟨C,PC,inst,p,hword⟩ := mixed_word_trace
  refine ⟨C,PC,inst,p,?_⟩
  intro n m G num S ell a hn hm hS hc
  let w := fun e : Fin m => (num e:ℚ)/S
  have ht := finiteGraphGridBuilder_trace_complete G num S ell a hn hm hS hc
  have hw := hword (scaledMeasuredBuilder G w ell a) (graphOperandBits ell a (graphInputBits S ell)) ht
  unfold finiteGraphSplitMeasuredM
  simp only [(dyadicPlan_spec _).1]
  have h : n ≤ 2^(35*ell) ∧ m ≤ 2^(35*ell) := ⟨hn,hm⟩
  rw [if_pos h,Method.ensures_bind]
  rw [show 2^(35*ell) = Online.bound ell from rfl]
  refine hw.weaken ?_
  intro out hout
  obtain ⟨value,work,time,rfl,hcalls,htime⟩ := hout
  obtain ⟨fam,cost⟩ := value
  apply (Method.ensures_pure _ _).mpr
  exact ⟨(fam,cost),work,time,rfl,rfl,hcalls,htime⟩

end BlockFlow.Impl.Services
