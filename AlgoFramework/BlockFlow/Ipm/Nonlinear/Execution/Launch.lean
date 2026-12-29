import BlockFlow.Ipm.Nonlinear.Execution.Funded
import BlockFlow.Ipm.Nonlinear.Execution.Gate

/-! # Route validated cut rows directly into funded numerical work -/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

open Validated

variable (v : Services d a) {s : IpmState I} (h : Ready d s) (cs : Cuts I)

def Approved (a : ℕ) : Option (Parameters.Dispatch.Output ℝ) → Prop
  | none => True
  | some _ => Tape.Funded d a h cs

theorem approved (a : ℕ) (good : Bool) (hg : good = true ↔ Structural d cs) :
    Approved h cs a (observe ((gate d a h cs good).link exact)) := by
  rw [observe_link]
  cases he : evalExact (gate d a h cs good) with
  | none => trivial
  | some u => exact (gate_sound d a h cs good hg u he).1

noncomputable def launch (rows : Vector (List (Fin (I.n+I.m))) cs.length)
    (xs : List ℕ) (i : ℕ) : {z // Approved h cs a z} → Code (Reply (IpmState I))
  | ⟨none,_⟩ => pure (none,i)
  | ⟨some u,ha⟩ =>
    let hf : Tape.Funded d a h cs := ha
    funded v ⟨s,h,cs,hf.1⟩ rows u xs i

noncomputable def handle (v : Services d a) : Handler d := fun s h cs rows _ good hg xs i => do
  let z ← checked ((gate d a h cs good).link exact) _ (approved h cs a good hg)
  launch v h cs rows xs i z

-- Sketch: Project the checked reply, using exactness of the gate
-- under the scheduled budget. This also covers structural rejection.
theorem handle_correct : HandlerCorrect (handle v) a := by
  intro p r s hs h cs rows hr good hg xs i
  rw [handle, observe_bind]
  generalize hz : observe (checked _ _ _) = z
  have he := congrArg Subtype.val hz.symm
  rw [observe_checked] at he
  change z.val = observe ((gate d a h cs good).link exact) at he
  rw [observe_link, gate_eval d a h cs good hg hs] at he
  rcases z with ⟨z,hz'⟩
  dsimp only at he
  split at he
  next hf =>
    subst z
    exact funded_eval v ⟨s,h,cs,hf.1⟩ rows hr hf xs i
  next hf =>
    subst z
    rw [Tape.fundedTrialM, if_neg hf]
    rfl

noncomputable def handlerFee (d : Problem I) (a T : ℕ) :=
  gateFee I.m I.K (cutDegree a) (Tape.blockExponent I) (scaleBits d.R) + fundedFee d a T

theorem handle_bound {hCost T : ℕ} (hp : Prices v hCost T) :
    HandlerBound (handle v) hCost (handlerFee d a T) := by
  intro p r s hs h cs rows hr good hg xs i
  unfold handle handlerFee
  refine (checked_within _ _ _ (link_exact_within (gate_within d a h cs good hCost))).bind_ensures
    (determined _) ?_
  intro z hz
  have he := congrArg Subtype.val hz
  rw [observe_checked] at he
  change z.val = observe ((gate d a h cs good).link exact) at he
  rw [observe_link, gate_eval d a h cs good hg hs] at he
  rcases z with ⟨z,hz'⟩
  dsimp only at he
  split at he
  next hf =>
    subst z
    exact funded_within v ⟨s,h,cs,hf.1⟩ rows hr hp xs i
  next hf =>
    subst z
    exact Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Execution
