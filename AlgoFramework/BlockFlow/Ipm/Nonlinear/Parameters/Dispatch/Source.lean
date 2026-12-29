import BlockFlow.Ipm.Nonlinear.Parameters.Dispatch.Method
import BlockFlow.Ipm.Nonlinear.Reachable.Funding

/-! # Source observations for the raw dispatch

The public dispatch counts depend on the scheduled problem and
the length of the represented cut list. The exact axis counts of
the saddle system specify the static block data read by the guard.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Ipm.Nonlinear.Raw BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Rbcd BlockFlow.Rbcd.BlockSolver

variable {I : BlockInstance} (d : Problem I) (a : Nat)

/-- Public counts reused on every refinement at this input scale. -/
noncomputable def publicShape (count : Nat) : Shape :=
  ⟨I.m,I.J,I.K,count,cutOverlap d.R,width I,
    refineFuel (cutDegree a) (scaleBits d.R),Tape.samplingWidth d a,
    Work.bitBudget d a,chosenRetries d.R a,Tape.numericalBudget d a⟩

theorem publicShape_blocks {s : IpmState I} (h : Ready d s) (cs : Cuts I) :
    (publicShape d a cs.length).blocks=(saddle d a h cs).q :=
  blockCount_eq d h (qualityCert d a) cs

/-- The exact observation of the represented inputs. The actual
caller supplies the axis array and scalar fields, with these
observations identifying their intended mathematical values. -/
noncomputable def sourceInput {s : IpmState I} (h : Ready d s) (cs : Cuts I)
    (sparse live : Bool) : Input ℝ :=
  ⟨publicShape d a cs.length,
    fun i=>Fintype.card (Axis (saddle d a h cs) (Fin.cast (publicShape_blocks d a h cs) i)),
    (point d s).Γ,d.L,d.ε,cutQuality d.R a,stepScale d a,sparse,live⟩

noncomputable def sourceOutput (s : IpmState I) (cs : Cuts I) : Output ℝ :=
  let x := rawInput d s (cutQuality d.R a) cs
  let p := sourceRefine x
  (p,settingsSource x p (priceCount I cs.length) (blockCount I) (cutOverlap d.R) (width I))

theorem sourceOutput_params (s : IpmState I) (cs : Cuts I) :
    (sourceOutput d a s cs).1.parameters=Raw.params d s (cutQuality d.R a) cs :=
  sourceRefine_params d s _ cs

theorem sourceOutput_mu {s : IpmState I} (h : Ready d s) (cs : Cuts I) :
    (sourceOutput d a s cs).1.mu=(saddle d a h cs).mu :=
  sourceRefine_mu d s _ cs

theorem sourceOutput_settings {s : IpmState I} (h : Ready d s) (cs : Cuts I) :
    (sourceOutput d a s cs).2.raw=config d a h cs :=
  settingsSource_raw d h (qualityCert d a) cs _ _

-- Sketch: Both searches fit on every scheduled job with the two
-- structural cut predicates. The premises do not require the
-- numerical guards whose values are still being computed.
theorem source_parameters_eval {s : IpmState I} (h : Ready d s) (cs : Cuts I)
    {p : Phase} {r : Nat} (hs : Reachable.GammaInv d.schedule (.active p r s))
    (ho : CutCoords.Overlap cs (cutOverlap d.R)) (hl : ∀ C∈cs,C.Nonempty) :
    evalExact (parametersM (rawInput d s (cutQuality d.R a) cs)
      (publicShape d a cs.length).prices (publicShape d a cs.length).blocks
      (publicShape d a cs.length).overlap (publicShape d a cs.length).width
      (publicShape d a cs.length).rootFuel (publicShape d a cs.length).countFuel)=
        some (sourceOutput d a s cs) := by
  let c : Reachable.NumericJob d a := ⟨s,h,cs,ho,hl⟩
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  exact parametersM_eval _ _ _ _ _ _ _
    (Reachable.NumericJob.rawRefineFunded c hs)
    (Reachable.NumericJob.rawSettingsFunded_public c hs (Work.width_le hm))

-- Sketch: Cast from the stored axis-array length to the actual
-- block count, then apply the numerical guard's exact raw law.
theorem source_fundedGuard_eval {s : IpmState I} (h : Ready d s) (cs : Cuts I)
    (sparse live : Bool)
    (ho : sparse=true ↔ CutCoords.Overlap cs (cutOverlap d.R))
    (hl : live=true ↔ ∀ C∈cs,C.Nonempty) :
    evalExact (fundedGuardM (sourceOutput d a s cs).2 (width I)
      (sourceInput d a h cs sparse live).axis d.ε (stepScale d a)
      (Work.bitBudget d a) (chosenRetries d.R a) (Tape.numericalBudget d a) sparse live)=true ↔
      Tape.Funded d a h cs := by
  have he {q : Nat} (hq : q=(saddle d a h cs).q) :
      evalExact (fundedGuardM (sourceOutput d a s cs).2 (width I)
        (fun i : Fin q=>Fintype.card (Axis (saddle d a h cs) (Fin.cast hq i)))
        d.ε (stepScale d a) (Work.bitBudget d a) (chosenRetries d.R a)
        (Tape.numericalBudget d a) sparse live)=true ↔ Tape.Funded d a h cs := by
    subst q
    exact fundedGuardM_raw d a h cs _ (sourceOutput_settings d a h cs) sparse live ho hl
  exact he (publicShape_blocks d a h cs)

end BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
