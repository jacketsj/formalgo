import BlockFlow.Impl.Finite.OuterGuardedBill
import BlockFlow.Impl.Finite.OuterGuardedFamilyPresent

/-! All-path numerical callback work. Public guards run before
settings-dependent tape allocation and before integer numerical
serialization and retry. Actual hierarchy list volumes enter the
preparation and readout bounds on both accepted and rejected paths. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library Engine.FixedGrid.Storage
open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Impl.Sampling BlockFlow.Impl.Hierarchy BlockFlow.Approx.Level
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization

variable (P : Input)

/-- Count-guarded settings preparation preserves the sum of its
prior work and the conditional numerical preparation bill. -/
-- Sketch: The expensive numerical continuation runs only if both
-- requested counts have passed their public checks.
theorem checkedSettingsPrepare_work {L : ℕ} (b : P.Setup) (a g : ℕ)
    (x : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges) (u : SettingsData) (fee F B : FiniteWork)
    (hfee : fee ≤ F)
    (hnum : u.trial.K ≤ iterationCap a b.ell (P.n+P.redEdges) →
      u.trial.bits ≤ digitCap a b.ell → (P.checkedNumericalPrepare b a g x u).work ≤ B) :
    (P.checkedSettingsPrepare b a g x u fee).work ≤ F+B := by
  unfold checkedSettingsPrepare
  dsimp only
  split
  · rename_i hc
    exact FiniteWork.add_le_add hfee (hnum hc.1 hc.2)
  · have hh := FiniteWork.add_le_add (FiniteWork.le_refl F) (FiniteWork.zero_le B)
    rw [FiniteWork.add_zero] at hh
    exact FiniteWork.le_trans hfee hh

/-- Every possible cut-family reply within the public degree
envelope gives the bounded shared preparation work. -/
-- Sketch: The countdown test supplies the logarithmic settings
-- bound; the actual family count and volume suffice for all
-- numerical construction and guard charges.
theorem familyPrepBill_valid (b : P.Setup) (hbits : b.ell=scaleBits P.decisionScale)
    (hsize : P.n+P.redEdges ≤ Online.bound b.ell) (S a g : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (f : Family (P.n+P.redEdges))
    (hf : P.FamilyWithin b f) :
    (P.checkedFamilyPrepare b S a g c q f.rows).work ≤ P.familyPrepBill b.ell a g := by
  let t := P.rationalIndexPlan b
  let z := settingsPlan a (P.familyShape b c f.count)
  let x := P.familyInput b S a c q f.rows
  let fee : FiniteWork := ⟨t.cost+8,0,z.cost⟩
  let F : FiniteWork := ⟨P.n+44*P.redEdges+13,0,1000000000000*(112*b.ell+Nat.clog 2 (a+1))⟩
  let B := P.numericalPrepBill b.ell a g
  have ⟨hcount,hvol⟩ := P.familyWithin_caps b hbits f hf
  unfold familyPrepBill
  by_cases hl : c.left ≤ 169*b.ell
  · rw [P.checkedFamilyPrepare_positive b S a g c q f.rows hl]
    change (P.checkedSettingsPrepare b a g x z.value fee).work ≤ F+B
    have hi := Layout.indexPlan_cost (P.rationalBase b).tail (P.rationalBase b).head
      id id Function.surjective_id
    have hi' : t.cost ≤ P.n+44*P.redEdges+5 := by
      change (P.rationalIndexPlan b).cost ≤ _
      change (Layout.indexPlan (P.rationalBase b).tail (P.rationalBase b).head id id Function.surjective_id).cost ≤ _
      omega
    have he : 1 ≤ b.ell := by rw [hbits]; exact scaleBits_pos P.decisionScale_two_le
    have hm : P.redEdges ≤ Online.bound b.ell := (Nat.le_add_left _ _).trans hsize
    have hfc := hf.1.trans (Nat.mul_le_mul_left _ hsize)
    have hs := hierarchy_settings_cost a (P.familyShape b c f.count) he hm hl hfc
    have hf' : fee ≤ F := ⟨by change t.cost+8≤P.n+44*P.redEdges+13; omega,le_rfl,hs⟩
    exact P.checkedSettingsPrepare_work b a g x z.value fee F B hf'
      (fun _ hB => P.numericalPrepBill_valid b S a g c q f hcount hvol hB)
  · rw [P.checkedFamilyPrepare_negative b S a g c q f.rows hl]
    apply FiniteWork.le_trans (y:=F)
    · exact ⟨by change 1≤P.n+44*P.redEdges+13; omega,le_rfl,Nat.zero_le _⟩
    · have h := FiniteWork.add_le_add (FiniteWork.le_refl F) (FiniteWork.zero_le B)
      rw [FiniteWork.add_zero] at h
      exact h

/-- Full callback work includes actual tape cells, the capped
retry program and the sparse integer point readout. -/
def familyCheckedBill (ell a g : ℕ) : FiniteWork :=
  P.familyPrepBill ell a g+
    ⟨4*tapeCap a ell (P.n+P.redEdges)+4,0,
      retryCap a ell (P.n+P.redEdges)+1+
      150*(P.n+2*P.redEdges+P.familyCountCap ell+(112*ell)*(2*P.n+5*P.redEdges)+1)⟩

variable {Q : Type} {R : Q → Type}

/-- Generic metered execution of a prepared checked call. -/
def runPreparedFamily {L : ℕ} (pre : FiniteMeter (Option (P.CheckedCall L)))
    (S ell a : ℕ) (q : PointData P.n P.redEdges P.redEdges) (bit : Method R (Fin 2)) :
    Method R (FiniteMeter (Option (PointData P.n P.redEdges P.redEdges))) := do
  match pre.value with
  | none => pure ⟨none,pre.work⟩
  | some v =>
    let xs ← repeatDraw bit (tapeSize ell a v.settings)
    let out := preparedRun q v.input S ell a v.settings v.header xs
    pure ⟨out.value,pre.work+⟨4*xs.length+4,0,out.cost⟩⟩

/-- All replies of the actual prepared numerical execution satisfy
its explicit pre-execution and readout bills. -/
-- Sketch: A present preparation exposes the tape bound, complete
-- retry work, and sparse volume. Stop directly on a failed setup.
theorem runPreparedFamily_work {L : ℕ} (pre : FiniteMeter (Option (P.CheckedCall L)))
    (S ell a : ℕ) (q : PointData P.n P.redEdges P.redEdges) (bit : Method R (Fin 2))
    (B : FiniteWork) (hB : pre.work ≤ B) (hL : L ≤ P.familyCountCap ell)
    (h : ∀ v, pre.value=some v →
      tapeSize ell a v.settings ≤ tapeCap a ell (P.n+P.redEdges) ∧
      (∀ xs : List (Fin 2), Retry.controllerWork
        (v.header,(a+15)*ell,v.settings.trial.K*2*v.settings.trial.bits,xs.map Fin.val) ≤ retryCap a ell (P.n+P.redEdges)) ∧
      Point.volume v.input ≤ (112*ell)*(2*P.n+5*P.redEdges)) :
    (P.runPreparedFamily pre S ell a q bit).Ensures (fun z => z.work ≤ B+
      ⟨4*tapeCap a ell (P.n+P.redEdges)+4,0,retryCap a ell (P.n+P.redEdges)+1+
        150*(P.n+2*P.redEdges+P.familyCountCap ell+(112*ell)*(2*P.n+5*P.redEdges)+1)⟩) := by
  unfold runPreparedFamily
  cases he : pre.value with
  | none =>
    apply (Method.ensures_pure _ _).mpr
    apply FiniteWork.le_trans hB
    let E : FiniteWork := ⟨4*tapeCap a ell (P.n+P.redEdges)+4,0,retryCap a ell (P.n+P.redEdges)+1+
      150*(P.n+2*P.redEdges+P.familyCountCap ell+(112*ell)*(2*P.n+5*P.redEdges)+1)⟩
    have hh := FiniteWork.add_le_add (FiniteWork.le_refl B) (FiniteWork.zero_le E)
    rw [FiniteWork.add_zero] at hh
    exact hh
  | some v =>
    have hl := h v he
    rw [Method.ensures_bind]
    apply (repeatDraw_length bit _).weaken
    intro xs hlen
    apply (Method.ensures_pure _ _).mpr
    apply FiniteWork.add_le_add hB
    refine ⟨?_,le_rfl,?_⟩
    · change 4*xs.length+4 ≤ 4*tapeCap a ell (P.n+P.redEdges)+4
      rw [hlen]
      omega
    · have hc := hl.2.1 xs
      have hupdate := readout_cost q v.input S v.header.1.2.1.1 v.settings.param
        (Retry.flagResult (v.header,(a+15)*ell,v.settings.trial.K*2*v.settings.trial.bits,xs.map Fin.val))
      change Retry.controllerWork
        (v.header,(a+15)*ell,v.settings.trial.K*2*v.settings.trial.bits,xs.map Fin.val)+
        (readout q v.input S v.header.1.2.1.1 v.settings.param
          (Retry.flagResult (v.header,(a+15)*ell,v.settings.trial.K*2*v.settings.trial.bits,xs.map Fin.val))).cost ≤
        retryCap a ell (P.n+P.redEdges)+1+
          150*(P.n+2*P.redEdges+P.familyCountCap ell+(112*ell)*(2*P.n+5*P.redEdges)+1)
      have hv := hl.2.2
      omega

/-- Actual numerical work on every bit response and every bounded
family, including both retry and pre-execution failures. -/
-- Sketch: Every present guarded preparation already certifies
-- its complete owned retry allowance. Readout uses the retained
-- degree-weighted volume; the independent list draw has fixed size.
theorem familyCheckedM_work (b : P.Setup) (hbits : b.ell=scaleBits P.decisionScale)
    (hsize : P.n+P.redEdges ≤ Online.bound b.ell) (S a g : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (f : Family (P.n+P.redEdges))
    (hf : P.FamilyWithin b f) (bit : Method R (Fin 2)) :
    (P.familyCheckedM b S a g c q f.rows bit).Ensures (fun z => z.work ≤ P.familyCheckedBill b.ell a g) := by
  let pre := P.checkedFamilyPrepare b S a g c q f.rows
  have hp := P.familyPrepBill_valid b hbits hsize S a g c q f hf
  obtain ⟨hcount,hvol⟩ := P.familyWithin_caps b hbits f hf
  exact P.runPreparedFamily_work pre S b.ell a q bit _ hp hcount (fun v hv =>
    ⟨(P.checkedFamilyPrepare_limits b S a g c q f.rows v hv).1,
      (P.checkedFamilyPrepare_limits b S a g c q f.rows v hv).2,
      (P.checkedFamilyPrepare_volume b S a g c q f.rows v hv).le.trans hvol⟩)

end BlockFlow.MaxFlow.Input
