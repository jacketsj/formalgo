import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SketchKernels

set_option linter.all false

/-!
# Compiled 4-Level Word-RAM Matrix-Exponential Loops (`SketchLoops.lean`)
Linearly-owned 4-level `Countdown` pipeline (`sddColLoopReg` → `matColLoopReg` →
`taylorLoopReg` → `segLoopReg`), `sketchRunFn`, `sketchFullRegion`, accuracy specs,
tape-prefix determinism, `yCap` invariants, and unconditional cost bound.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open BlockFlow.Word.Program
open BlockFlow.Word.Applications.Direct
open BlockFlow.Word.Params.Primitives
open scoped Matrix

/-! ## 7. Compiled 4-Level Matrix-Exponential Loop & Exact-Centering Output Packer -/

theorem SketchInstance.Valid.σ_pos {S : SketchInstance} (hV : S.Valid) : 0 < S.σReal :=
  div_pos (Nat.cast_pos.mpr (by have := hV.σNum_pos; omega))
    (Nat.cast_pos.mpr (by have := hV.σDen_pos; omega))

theorem SketchInstance.Valid.ε₀_nonneg {S : SketchInstance} (_hV : S.Valid) : 0 ≤ S.ε₀Real :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem SketchInstance.Valid.κ_pos {S : SketchInstance} (hV : S.Valid) : 0 < S.κReal :=
  div_pos (Nat.cast_pos.mpr (by have := hV.κNum_pos; omega))
    (Nat.cast_pos.mpr (by have := hV.κDen_pos; omega))

theorem SketchInstance.Valid.η_nonneg {S : SketchInstance} (_hV : S.Valid) : 0 ≤ S.ηReal :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem SketchInstance.xReal_nonneg (S : SketchInstance) (s : Fin S.t) (e : Fin S.m) :
    0 ≤ S.xReal s e :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem SketchInstance.dReal_nonneg (S : SketchInstance) (s : Fin S.t) (v : Fin S.n) :
    0 ≤ S.dReal s v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-! ### 7.1 Linear-Ownership List Copy & Column-Operator Subregions -/

private def skLinMulEnv : Envelope where
  eval m i := m + m * i + 2 * i
  mono hm hi := Nat.add_le_add (Nat.add_le_add hm (Nat.mul_le_mul hm hi)) (Nat.mul_le_mul_left 2 hi)
  covers _ _ := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => f x + f x * g x) (g := fun x => 2 * g x)

private def skSliceOffWord (p : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ :=
  if p.2.getD (p.1.1 + i) 0 = 1 then 1 else 0
private def skSliceOffLen (p : (ℕ × ℕ) × List ℕ) : ℕ := p.1.2
private def skSliceOffKeepFn (z : ((ℕ × ℕ) × List ℕ) × ℕ) : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ :=
  (z, skSliceOffWord z.1 z.2)
private noncomputable def skSliceOffKeepReg :
    VerifiedRegion (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => (z, skSliceOffWord z.1 z.2)) :=
  (verified_action(skSliceOffKeepFn)).congr (fun _ => rfl)
private noncomputable def skSliceOffTree : InvariantProgram skSliceOffKeepReg.plan.kernel := .infer _
private noncomputable def skSliceOffBound :
    OutputBound (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => (z, skSliceOffWord z.1 z.2)) :=
  Classical.choice (skSliceOffKeepReg.code.outputBound
    (ht := skSliceOffKeepReg.growth) skSliceOffKeepReg.plan.correct)
private noncomputable def skSliceOffPlan :
    Algorithm (fun p : (ℕ × ℕ) × List ℕ =>
      (p, (List.range (skSliceOffLen p)).map (skSliceOffWord p))) :=
  OwnedTabulate.plan skSliceOffWord skSliceOffKeepReg.plan skSliceOffLen
private instance : Growth skSliceOffPlan.cost := by
  letI := skSliceOffKeepReg.growth
  change Growth (fun p : (ℕ × ℕ) × List ℕ =>
    skSliceOffLen p + 1 + OwnedTabulate.traverseWork skSliceOffWord skSliceOffKeepReg.plan skSliceOffLen p)
  unfold OwnedTabulate.traverseWork skSliceOffLen; infer_instance
private noncomputable def skSliceOffTabReg :
    VerifiedRegion (fun p : (ℕ × ℕ) × List ℕ =>
      (p, (List.range (skSliceOffLen p)).map (skSliceOffWord p))) :=
  VerifiedRegion.ofPlan skSliceOffPlan (compile_invariant_region(
    OwnedTabulate.tree skSliceOffWord skSliceOffKeepReg.plan skSliceOffLen
      skSliceOffKeepReg.code skSliceOffTree skSliceOffBound))

private theorem skSliceOffTabReg_cost (p : (ℕ × ℕ) × List ℕ) :
    skSliceOffTabReg.plan.cost p = 6 * p.1.2 + 4 :=
  ownedTabulate_action_cost skSliceOffLen skSliceOffWord skSliceOffKeepReg.plan (fun _ => rfl) p

private theorem countdown_charge_le_of_bound_rem {A : Type} (flag : A → ℕ) (step : A → A)
    (price : A → ℕ) (B : ℕ) (P : ℕ → A → Prop)
    (hstep : ∀ k s, P (k + 1) s → flag s = 0 → P k (step s))
    (hprice : ∀ k s, P (k + 1) s → flag s = 0 → price s ≤ B) :
    ∀ (k : ℕ) (s : A), P k s →
      Countdown.charge flag step price k s ≤ k * (B + 2) + 1 := by
  intro k
  induction k with
  | zero => intro s _; simp [Countdown.charge]
  | succ k ih =>
    intro s hs
    simp only [Countdown.charge]
    split_ifs with hf
    · have hp := hprice k s hs hf
      have hr := ih (step s) (hstep k s hs hf)
      rw [Nat.succ_mul]; omega
    · omega

private def copyWord (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0
private def copyKeepFn (z : List ℕ × ℕ) : (List ℕ × ℕ) × ℕ := (z, copyWord z.1 z.2)
private noncomputable def copyKeepReg : VerifiedRegion (fun z : List ℕ × ℕ => (z, copyWord z.1 z.2)) :=
  (verified_action(copyKeepFn)).congr (fun _ => rfl)
private noncomputable def copyTree : InvariantProgram copyKeepReg.plan.kernel := .infer _
private noncomputable def copyBound : OutputBound (fun z : List ℕ × ℕ => (z, copyWord z.1 z.2)) :=
  Classical.choice (copyKeepReg.code.outputBound (ht := copyKeepReg.growth) copyKeepReg.plan.correct)
private noncomputable def copyPlan :
    Algorithm (fun l : List ℕ => (l, (List.range l.length).map (copyWord l))) :=
  OwnedTabulate.plan copyWord copyKeepReg.plan List.length
private instance : Growth copyPlan.cost := by
  letI := copyKeepReg.growth
  change Growth (fun l : List ℕ =>
    l.length + 1 + OwnedTabulate.traverseWork copyWord copyKeepReg.plan List.length l)
  unfold OwnedTabulate.traverseWork; infer_instance
private noncomputable def copyListKeepRegion : VerifiedRegion (fun l : List ℕ => (l, l)) :=
  (VerifiedRegion.ofPlan copyPlan (compile_invariant_region(
    OwnedTabulate.tree copyWord copyKeepReg.plan List.length
      copyKeepReg.code copyTree copyBound))).congr (fun l => by
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, copyWord, List.getD_eq_getElem _ _ h2])

-- 1. Column `π`-mean `Countdown`: `((rem, v, k, col, mPos, mNeg), (piL, vPos, vNeg))`.
private abbrev ColMeanState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
private def colMeanRem (s : ColMeanState) : ℕ := s.1.1
private def colMeanDone (_ : ColMeanState) : ℕ := 0
private def colMeanStep (s : ColMeanState) : ColMeanState :=
  let rem := s.1.1; let v := s.1.2.1; let k := s.1.2.2.1; let col := s.1.2.2.2.1
  let mPos := s.1.2.2.2.2.1; let mNeg := s.1.2.2.2.2.2
  let pv := s.2.1.getD v 0
  let idx := v * k + col
  ((rem - 1, v + 1, k, col, mPos + pv * s.2.2.1.getD idx 0, mNeg + pv * s.2.2.2.getD idx 0), s.2)

private noncomputable def colMeanStepReg : VerifiedRegion colMeanStep := verified_action(colMeanStep)
private noncomputable def colMeanProbe : CheckedProbe (Countdown.more colMeanRem colMeanDone) :=
  compile_checked_probe(Countdown.more colMeanRem colMeanDone)

private def colMeanBound : IterationBound (Kernel.call colMeanStep colMeanStepReg.plan.cost) where
  cap := skQuadEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK m s.1.2.2.1 ∧ SizeOK m s.1.2.2.2.1 ∧
      SizeOK (m + 2 * m * m * k) s.1.2.2.2.2.1 ∧ SizeOK (m + 2 * m * m * k) s.1.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221, h12221,
      by simpa using h122221, by simpa using h122222, h21, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hk, hcol, hmp, hmn, hpi, hvp, hvn⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem; have hvv := SizeOK.nat_iff.mp hv
    have hmpv := SizeOK.nat_iff.mp hmp; have hmnv := SizeOK.nat_iff.mp hmn
    have hpi_v : s.2.1.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hpi hm)
    have hvp_v : s.2.2.1.getD (s.1.2.1 * s.1.2.2.1 + s.1.2.2.2.1) 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hvp hm)
    have hvn_v : s.2.2.2.getD (s.1.2.1 * s.1.2.2.1 + s.1.2.2.2.1) 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hvn hm)
    have hbound : m + 2 * m * m * k + 2 * m * m = m + 2 * m * m * (k + 1) := by ring
    have htp : s.2.1.getD s.1.2.1 0 * s.2.2.1.getD (s.1.2.1 * s.1.2.2.1 + s.1.2.2.2.1) 0 ≤ 2 * m * m := by
      nlinarith
    have htn : s.2.1.getD s.1.2.1 0 * s.2.2.2.getD (s.1.2.1 * s.1.2.2.1 + s.1.2.2.2.1) 0 ≤ 2 * m * m := by
      nlinarith
    exact ⟨hm, SizeOK.nat_iff.mpr (by unfold colMeanStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold colMeanStep; dsimp only; omega), hk, hcol,
      SizeOK.nat_iff.mpr (by unfold colMeanStep; dsimp only; rw [← hbound]; omega),
      SizeOK.nat_iff.mpr (by unfold colMeanStep; dsimp only; rw [← hbound]; omega), hpi, hvp, hvn⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hv, hk, hcol, hmp, hmn, hpi, hvp, hvn⟩ := hst
    change SizeOK (m + 2 * m * m * k + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hk.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hcol.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hmp.widen (by omega), hmn.widen (by omega)⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hpi.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hvp.widen (by omega), hvn.widen (by omega)⟩⟩⟩

private instance : Growth colMeanRem := by unfold colMeanRem; infer_instance
private noncomputable def colMeanLoopReg :
    VerifiedRegion (Countdown.output colMeanRem colMeanDone colMeanStep) :=
  VerifiedRegion.countdown colMeanRem colMeanDone colMeanStep colMeanStepReg colMeanProbe
    (fun _ _ => rfl) colMeanBound

private theorem colMeanStep_preserves_env (k : ℕ) (s : ColMeanState) :
    (Countdown.run colMeanDone colMeanStep k s).2 = s.2 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [Countdown.run, colMeanDone, ↓reduceIte]; exact ih (colMeanStep s)

-- 2. Exact RHS `Π (𝒫 V[:, col])` over `D_π² * D_Y` via two `OwnedTabulate`s.
private abbrev RhsIn := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
-- `((n, k, col, D_π, mPos, mNeg), (piL, vPos, vNeg))`
private def rhsLen (x : RhsIn) : ℕ := x.1.1
private def rhsPosWord (x : RhsIn) (v : ℕ) : ℕ :=
  let k := x.1.2.1; let col := x.1.2.2.1; let D_π := x.1.2.2.2.1
  let mPos := x.1.2.2.2.2.1; let mNeg := x.1.2.2.2.2.2
  let idx := v * k + col
  let rawP := D_π * x.2.2.1.getD idx 0 + mNeg
  let rawN := D_π * x.2.2.2.getD idx 0 + mPos
  let c := if rawP ≤ rawN then rawP else rawN
  x.2.1.getD v 0 * (rawP - c)
private def rhsNegWord (x : RhsIn) (v : ℕ) : ℕ :=
  let k := x.1.2.1; let col := x.1.2.2.1; let D_π := x.1.2.2.2.1
  let mPos := x.1.2.2.2.2.1; let mNeg := x.1.2.2.2.2.2
  let idx := v * k + col
  let rawP := D_π * x.2.2.1.getD idx 0 + mNeg
  let rawN := D_π * x.2.2.2.getD idx 0 + mPos
  let c := if rawP ≤ rawN then rawP else rawN
  x.2.1.getD v 0 * (rawN - c)

private def rhsPosKeepFn (z : RhsIn × ℕ) : (RhsIn × ℕ) × ℕ := (z, rhsPosWord z.1 z.2)
private def rhsNegKeepFn (z : RhsIn × ℕ) : (RhsIn × ℕ) × ℕ := (z, rhsNegWord z.1 z.2)
private noncomputable def rhsPosKeepReg : VerifiedRegion (fun z : RhsIn × ℕ => (z, rhsPosWord z.1 z.2)) :=
  (verified_action(rhsPosKeepFn)).congr (fun _ => rfl)
private noncomputable def rhsNegKeepReg : VerifiedRegion (fun z : RhsIn × ℕ => (z, rhsNegWord z.1 z.2)) :=
  (verified_action(rhsNegKeepFn)).congr (fun _ => rfl)
private noncomputable def rhsPosTree : InvariantProgram rhsPosKeepReg.plan.kernel := .infer _
private noncomputable def rhsNegTree : InvariantProgram rhsNegKeepReg.plan.kernel := .infer _
private noncomputable def rhsPosBound : OutputBound (fun z : RhsIn × ℕ => (z, rhsPosWord z.1 z.2)) :=
  Classical.choice (rhsPosKeepReg.code.outputBound (ht := rhsPosKeepReg.growth) rhsPosKeepReg.plan.correct)
private noncomputable def rhsNegBound : OutputBound (fun z : RhsIn × ℕ => (z, rhsNegWord z.1 z.2)) :=
  Classical.choice (rhsNegKeepReg.code.outputBound (ht := rhsNegKeepReg.growth) rhsNegKeepReg.plan.correct)
private noncomputable def rhsPosPlan :
    Algorithm (fun x : RhsIn => (x, (List.range (rhsLen x)).map (rhsPosWord x))) :=
  OwnedTabulate.plan rhsPosWord rhsPosKeepReg.plan rhsLen
private noncomputable def rhsNegPlan :
    Algorithm (fun x : RhsIn => (x, (List.range (rhsLen x)).map (rhsNegWord x))) :=
  OwnedTabulate.plan rhsNegWord rhsNegKeepReg.plan rhsLen
private instance : Growth rhsPosPlan.cost := by
  letI := rhsPosKeepReg.growth
  change Growth (fun x : RhsIn =>
    rhsLen x + 1 + OwnedTabulate.traverseWork rhsPosWord rhsPosKeepReg.plan rhsLen x)
  unfold OwnedTabulate.traverseWork rhsLen; infer_instance
private instance : Growth rhsNegPlan.cost := by
  letI := rhsNegKeepReg.growth
  change Growth (fun x : RhsIn =>
    rhsLen x + 1 + OwnedTabulate.traverseWork rhsNegWord rhsNegKeepReg.plan rhsLen x)
  unfold OwnedTabulate.traverseWork rhsLen; infer_instance
private noncomputable def rhsPosTabReg :
    VerifiedRegion (fun x : RhsIn => (x, (List.range (rhsLen x)).map (rhsPosWord x))) :=
  VerifiedRegion.ofPlan rhsPosPlan (compile_invariant_region(
    OwnedTabulate.tree rhsPosWord rhsPosKeepReg.plan rhsLen rhsPosKeepReg.code rhsPosTree rhsPosBound))
private noncomputable def rhsNegTabReg :
    VerifiedRegion (fun x : RhsIn => (x, (List.range (rhsLen x)).map (rhsNegWord x))) :=
  VerifiedRegion.ofPlan rhsNegPlan (compile_invariant_region(
    OwnedTabulate.tree rhsNegWord rhsNegKeepReg.plan rhsLen rhsNegKeepReg.code rhsNegTree rhsNegBound))

-- 3. Accumulate one SDD solution `zPairs` (over `D_out`) onto grid `1 / D_Y` clamped to `accCap`.
private abbrev AccAddState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × List (ℕ × ℕ)
-- `((rem, v, D_out, D_Y, accCap), (accPos, accNeg), zPairs)`
private def accAddRem (s : AccAddState) : ℕ := s.1.1
private def accAddDone (_ : AccAddState) : ℕ := 0
private def accAddStep (s : AccAddState) : AccAddState :=
  let rem := s.1.1; let v := s.1.2.1; let D_out := s.1.2.2.1
  let D_Y := s.1.2.2.2.1; let accCap := s.1.2.2.2.2
  let pr := s.2.2.getD v (0, 0)
  let c0 := if pr.1 ≤ pr.2 then pr.1 else pr.2
  let zP := ((pr.1 - c0) * D_Y) / D_out
  let zN := ((pr.2 - c0) * D_Y) / D_out
  let sP := s.2.1.1.getD v 0 + zP
  let sN := s.2.1.2.getD v 0 + zN
  let c1 := if sP ≤ sN then sP else sN
  let nP := if accCap ≤ sP - c1 then accCap else sP - c1
  let nN := if accCap ≤ sN - c1 then accCap else sN - c1
  ((rem - 1, v + 1, D_out, D_Y, accCap), (s.2.1.1.set v nP, s.2.1.2.set v nN), s.2.2)

private noncomputable def accAddStepReg : VerifiedRegion accAddStep := verified_action(accAddStep)
private noncomputable def accAddProbe : CheckedProbe (Countdown.more accAddRem accAddDone) :=
  compile_checked_probe(Countdown.more accAddRem accAddDone)

private def accAddBound : IterationBound (Kernel.call accAddStep accAddStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK m s.1.2.2.1 ∧ SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2 ∧
      SizeOK m s.2.1.1 ∧ SizeOK m s.2.1.2 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h211, h212⟩ := SizeOK.pair_iff.mp h21
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221, h12221, h12222, h211, h212, h22⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hDo, hDY, hCap, hap, han, hzp⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem; have hvv := SizeOK.nat_iff.mp hv
    have hCapv := SizeOK.nat_iff.mp hCap
    unfold accAddStep; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      hDo, hDY, hCap, SizeOK.set hap (SizeOK.nat_iff.mpr (by split_ifs <;> omega)),
      SizeOK.set han (SizeOK.nat_iff.mpr (by split_ifs <;> omega)), hzp⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hv, hDo, hDY, hCap, hap, han, hzp⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hDo.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hDY.widen (by omega), hCap.widen (by omega)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hap.widen (by omega), han.widen (by omega)⟩,
         hzp.widen (by omega)⟩⟩

private instance : Growth accAddRem := by unfold accAddRem; infer_instance
private noncomputable def accAddLoopReg :
    VerifiedRegion (Countdown.output accAddRem accAddDone accAddStep) :=
  VerifiedRegion.countdown accAddRem accAddDone accAddStep accAddStepReg accAddProbe
    (fun _ _ => rfl) accAddBound

-- 4. `π`-mean of accumulator `(accPos, accNeg)` (`n` steps).
private abbrev AccMeanState := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
-- `((rem, v, amPos, amNeg), (piL, accPos, accNeg))`
private def accMeanRem (s : AccMeanState) : ℕ := s.1.1
private def accMeanDone (_ : AccMeanState) : ℕ := 0
private def accMeanStep (s : AccMeanState) : AccMeanState :=
  let rem := s.1.1; let v := s.1.2.1; let amPos := s.1.2.2.1; let amNeg := s.1.2.2.2
  let pv := s.2.1.getD v 0
  ((rem - 1, v + 1, amPos + pv * s.2.2.1.getD v 0, amNeg + pv * s.2.2.2.getD v 0), s.2)

private noncomputable def accMeanStepReg : VerifiedRegion accMeanStep := verified_action(accMeanStep)
private noncomputable def accMeanProbe : CheckedProbe (Countdown.more accMeanRem accMeanDone) :=
  compile_checked_probe(Countdown.more accMeanRem accMeanDone)

private def accMeanBound : IterationBound (Kernel.call accMeanStep accMeanStepReg.plan.cost) where
  cap := skQuadEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK (m + 2 * m * m * k) s.1.2.2.1 ∧ SizeOK (m + 2 * m * m * k) s.1.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121,
      by simpa using h1221, by simpa using h1222, h21, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hmp, hmn, hpi, hap, han⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem; have hvv := SizeOK.nat_iff.mp hv
    have hmpv := SizeOK.nat_iff.mp hmp; have hmnv := SizeOK.nat_iff.mp hmn
    have hpi_v : s.2.1.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hpi hm)
    have hap_v : s.2.2.1.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hap hm)
    have han_v : s.2.2.2.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get han hm)
    have hbound : m + 2 * m * m * k + 2 * m * m = m + 2 * m * m * (k + 1) := by ring
    have htp : s.2.1.getD s.1.2.1 0 * s.2.2.1.getD s.1.2.1 0 ≤ 2 * m * m := by nlinarith
    have htn : s.2.1.getD s.1.2.1 0 * s.2.2.2.getD s.1.2.1 0 ≤ 2 * m * m := by nlinarith
    exact ⟨hm, SizeOK.nat_iff.mpr (by unfold accMeanStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold accMeanStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold accMeanStep; dsimp only; rw [← hbound]; omega),
      SizeOK.nat_iff.mpr (by unfold accMeanStep; dsimp only; rw [← hbound]; omega), hpi, hap, han⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hv, hmp, hmn, hpi, hap, han⟩ := hst
    change SizeOK (m + 2 * m * m * k + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hmp.widen (by omega), hmn.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hpi.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hap.widen (by omega), han.widen (by omega)⟩⟩⟩

private instance : Growth accMeanRem := by unfold accMeanRem; infer_instance
private noncomputable def accMeanLoopReg :
    VerifiedRegion (Countdown.output accMeanRem accMeanDone accMeanStep) :=
  VerifiedRegion.countdown accMeanRem accMeanDone accMeanStep accMeanStepReg accMeanProbe
    (fun _ _ => rfl) accMeanBound

private theorem accMeanStep_preserves_env (k : ℕ) (s : AccMeanState) :
    (Countdown.run accMeanDone accMeanStep k s).2 = s.2 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [Countdown.run, accMeanDone, ↓reduceIte]; exact ih (accMeanStep s)

-- 5. Center & scale `(accPos, accNeg)` by `ηNum / (2 * b * rPlus1 * ηDen * D_π)`, write col into
-- `(vnPos, vnNeg)` and accumulate into `(sPos, sNeg)` (clamped to `yCap`).
private abbrev ColWriteState :=
  ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) ×
  ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ))
-- `(((rem, v, k, col), (D_π, amPos, amNeg, ηNum, den, yCap)), ((accPos, accNeg), (vnPos, vnNeg), (sPos, sNeg)))`
private def colWriteRem (s : ColWriteState) : ℕ := s.1.1.1
private def colWriteDone (_ : ColWriteState) : ℕ := 0
private def colWriteStep (s : ColWriteState) : ColWriteState :=
  let rem := s.1.1.1; let v := s.1.1.2.1; let k := s.1.1.2.2.1; let col := s.1.1.2.2.2
  let D_π := s.1.2.1; let amPos := s.1.2.2.1; let amNeg := s.1.2.2.2.1
  let ηNum := s.1.2.2.2.2.1; let den := s.1.2.2.2.2.2.1; let yCap := s.1.2.2.2.2.2.2
  let accPos := s.2.1.1; let accNeg := s.2.1.2
  let vnPos := s.2.2.1.1; let vnNeg := s.2.2.1.2
  let sPos := s.2.2.2.1; let sNeg := s.2.2.2.2
  let idx := v * k + col
  let rawP := D_π * accPos.getD v 0 + amNeg
  let rawN := D_π * accNeg.getD v 0 + amPos
  let c := if rawP ≤ rawN then rawP else rawN
  let vP0 := ((rawP - c) * ηNum) / den
  let vN0 := ((rawN - c) * ηNum) / den
  let vP := if yCap ≤ vP0 then yCap else vP0
  let vN := if yCap ≤ vN0 then yCap else vN0
  let sumP := sPos.getD idx 0 + vP
  let sumN := sNeg.getD idx 0 + vN
  let cs := if sumP ≤ sumN then sumP else sumN
  let sP := if yCap ≤ sumP - cs then yCap else sumP - cs
  let sN := if yCap ≤ sumN - cs then yCap else sumN - cs
  (((rem - 1, v + 1, k, col), s.1.2),
   ((accPos, accNeg), (vnPos.set idx vP, vnNeg.set idx vN), (sPos.set idx sP, sNeg.set idx sN)))

private noncomputable def colWriteStepReg : VerifiedRegion colWriteStep := verified_action(colWriteStep)
private noncomputable def colWriteProbe : CheckedProbe (Countdown.more colWriteRem colWriteDone) :=
  compile_checked_probe(Countdown.more colWriteRem colWriteDone)

private def colWriteBound : IterationBound (Kernel.call colWriteStep colWriteStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1.1 ∧ SizeOK (m + k) s.1.1.2.1 ∧
      SizeOK m s.1.1.2.2.1 ∧ SizeOK m s.1.1.2.2.2 ∧ SizeOK m s.1.2 ∧
      SizeOK m s.1.2.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1.1 ∧ SizeOK m s.2.2.1.2 ∧
      SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h111, h112⟩ := SizeOK.pair_iff.mp h11
    obtain ⟨h1121, h1122⟩ := SizeOK.pair_iff.mp h112
    obtain ⟨h11221, h11222⟩ := SizeOK.pair_iff.mp h1122
    have hCap : SizeOK m s.1.2.2.2.2.2.2 :=
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h12).2).2).2).2).2
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2211, h2212⟩ := SizeOK.pair_iff.mp h221
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h111; omega
    exact ⟨hm, by simpa using h111, by simpa using h1121, h11221, h11222, h12, hCap,
      h21, h2211, h2212, h2221, h2222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hk, hcol, h12, hCap, h21, hvnp, hvnn, hsp, hsn⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem; have hvv := SizeOK.nat_iff.mp hv
    have hCapv := SizeOK.nat_iff.mp hCap
    unfold colWriteStep; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      hk, hcol, h12, hCap, h21,
      SizeOK.set hvnp (SizeOK.nat_iff.mpr (by split_ifs <;> omega)),
      SizeOK.set hvnn (SizeOK.nat_iff.mpr (by split_ifs <;> omega)),
      SizeOK.set hsp (SizeOK.nat_iff.mpr (by split_ifs <;> omega)),
      SizeOK.set hsn (SizeOK.nat_iff.mpr (by split_ifs <;> omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hv, hk, hcol, h12, _, h21, hvnp, hvnn, hsp, hsn⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hk.widen (by omega), hcol.widen (by omega)⟩⟩⟩,
         h12.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨h21.widen (by omega),
         SizeOK.pair_iff.mpr
          ⟨SizeOK.pair_iff.mpr ⟨hvnp.widen (by omega), hvnn.widen (by omega)⟩,
           SizeOK.pair_iff.mpr ⟨hsp.widen (by omega), hsn.widen (by omega)⟩⟩⟩⟩

private instance : Growth colWriteRem := by unfold colWriteRem; infer_instance
private noncomputable def colWriteLoopReg :
    VerifiedRegion (Countdown.output colWriteRem colWriteDone colWriteStep) :=
  VerifiedRegion.countdown colWriteRem colWriteDone colWriteStep colWriteStepReg colWriteProbe
    (fun _ _ => rfl) colWriteBound

private theorem accAddLoop_sizeOK (m : ℕ) :
    ∀ (k : ℕ) (s : AccAddState),
      SizeOK m s.2.1.1 → SizeOK m s.2.1.2 → SizeOK m s.1.2.2.2.2 →
      SizeOK m (Countdown.run accAddDone accAddStep k s).2.1.1 ∧
      SizeOK m (Countdown.run accAddDone accAddStep k s).2.1.2 := by
  intro k
  induction k with
  | zero => intro s h1 h2 _; exact ⟨h1, h2⟩
  | succ k ih =>
    intro s h1 h2 hCap
    simp only [Countdown.run, accAddDone, ↓reduceIte]
    have hCapv := SizeOK.nat_iff.mp hCap
    apply ih (accAddStep s)
    · exact SizeOK.set h1 (SizeOK.nat_iff.mpr (by split_ifs <;> omega))
    · exact SizeOK.set h2 (SizeOK.nat_iff.mpr (by split_ifs <;> omega))
    · exact hCap

private theorem colWriteLoop_sizeOK (m : ℕ) :
    ∀ (k : ℕ) (s : ColWriteState),
      SizeOK m s.2.2.1.1 → SizeOK m s.2.2.1.2 →
      SizeOK m s.2.2.2.1 → SizeOK m s.2.2.2.2 →
      SizeOK m s.1.2.2.2.2.2.2 →
      let fin := Countdown.run colWriteDone colWriteStep k s
      SizeOK m fin.2.2.1.1 ∧ SizeOK m fin.2.2.1.2 ∧
      SizeOK m fin.2.2.2.1 ∧ SizeOK m fin.2.2.2.2 := by
  intro k
  induction k with
  | zero => intro s h1 h2 h3 h4 _; exact ⟨h1, h2, h3, h4⟩
  | succ k ih =>
    intro s h1 h2 h3 h4 hCap
    simp only [Countdown.run, colWriteDone, ↓reduceIte]
    have hCapv := SizeOK.nat_iff.mp hCap
    apply ih (colWriteStep s)
    · exact SizeOK.set h1 (SizeOK.nat_iff.mpr (by split_ifs <;> omega))
    · exact SizeOK.set h2 (SizeOK.nat_iff.mpr (by split_ifs <;> omega))
    · exact SizeOK.set h3 (SizeOK.nat_iff.mpr (by split_ifs <;> omega))
    · exact SizeOK.set h4 (SizeOK.nat_iff.mpr (by split_ifs <;> omega))
    · exact hCap

private theorem list_sizeOK_of_all_lt {m : ℕ} {l : List ℕ}
    (hl : l.length < m) (h : ∀ x ∈ l, x < m) : SizeOK m l :=
  SizeOK.list_iff.mpr ⟨hl, h⟩

/-! ### 7.2 Four Nested Compiled Loops (`sddColLoop` → `matColLoop` → `taylorLoop` → `segLoop`) -/

private def skLinP2Env : Envelope where
  eval m i := m + 2 * i + 2
  mono hm hi := Nat.add_le_add_right (Nat.add_le_add hm (Nat.mul_le_mul_left 2 hi)) 2
  covers _ _ := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => f x + 2 * g x) (g := fun _ => 2)

private def skLinMulP2Env : Envelope where
  eval m i := m + m * i + 2 * i + 2
  mono hm hi := Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add hm (Nat.mul_le_mul hm hi)) (Nat.mul_le_mul_left 2 hi)) 2
  covers _ _ := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => f x + f x * g x + 2 * g x) (g := fun _ => 2)

private def skQuadP2Env : Envelope where
  eval m i := m + 2 * m * m * i + 2 * i + 2
  mono hm hi := Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add hm
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hm) hi))
      (Nat.mul_le_mul_left 2 hi)) 2
  covers _ _ := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => f x + 2 * f x * f x * g x + 2 * g x) (g := fun _ => 2)

private def skCubicP2Env : Envelope where
  eval m i := m + m * m * m * i + 2 * i + 2
  mono hm hi := Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add hm
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm) hi))
      (Nat.mul_le_mul_left 2 hi)) 2
  covers _ _ := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => f x + f x * f x * f x * g x + 2 * g x) (g := fun _ => 2)

-- Level 1: `t`-step SDD loop for one `(r, col)`.
private abbrev SDDColState :=
  (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × (SketchPreproc × List ℕ)
-- `((rem, s_idx, sliceIdx, failFlag), (accPos, accNeg), (rhsPos, rhsNeg), (prep, tape))`
private def sddColRem (s : SDDColState) : ℕ := s.1.1
private def sddColDone (s : SDDColState) : ℕ := s.1.2.2.2

private def sddColStepFn (sddRun : List ℕ × List ℕ → Output) (s : SDDColState) : SDDColState :=
  let rem := s.1.1; let s_idx := s.1.2.1; let sliceIdx := s.1.2.2.1; let fl := s.1.2.2.2
  let accPos := s.2.1.1; let accNeg := s.2.1.2
  let rhsPos := s.2.2.1.1; let rhsNeg := s.2.2.1.2
  let prep := s.2.2.2.1; let tape := s.2.2.2.2
  let n := prep.1.1.1.1; let m := prep.1.1.1.2.1; let D_π := prep.1.1.2.1
  let k := prep.1.2.1.1.1; let D_Y := prep.1.2.1.2.1; let accCap := prep.1.2.1.2.2.2
  let sddDM := prep.1.2.2.1.1.2.2
  let gScaleP := prep.1.2.2.1.2.1; let gScaleD := prep.1.2.2.1.2.2.1; let wScale := prep.1.2.2.1.2.2.2
  let sddIters := prep.1.2.2.2.1; let sddSliceLen := prep.1.2.2.2.2.1
  let eIn : SEmitIn :=
    (((n, m, sddDM, D_π * D_π * D_Y, D_Y, sddIters, s_idx), (gScaleP, gScaleD, wScale)),
     (prep.2.1, rhsPos, rhsNeg))
  let rawSDD := (List.range (sEmitLen eIn)).map (sEmitWord eIn)
  let sl := sliceBitOffset ((k * n + sliceIdx * sddSliceLen, sddSliceLen), tape)
  let y := sddRun (rawSDD, sl)
  let ok := y.1 = 1 ∧ 0 < y.2.1
  let remAdd := if ok then n else 0
  let added := Countdown.output accAddRem accAddDone accAddStep
    ((remAdd, 0, y.2.1, D_Y, accCap), (accPos, accNeg), y.2.2.2)
  let fl' := if fl = 0 ∧ ok then 0 else 1
  ((rem - 1, s_idx + 1, sliceIdx + 1, fl'), added.2.1, (rhsPos, rhsNeg), (prep, tape))

private noncomputable def sddColStepRegion (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) : VerifiedRegion (sddColStepFn sddRun) :=
  (verified_action(fun s : SDDColState =>
      let prep := s.2.2.2.1
      let n := prep.1.1.1.1; let m := prep.1.1.1.2.1; let D_π := prep.1.1.2.1
      let D_Y := prep.1.2.1.2.1
      let sddDM := prep.1.2.2.1.1.2.2
      let gScaleP := prep.1.2.2.1.2.1; let gScaleD := prep.1.2.2.1.2.2.1
      let wScale := prep.1.2.2.1.2.2.2; let sddIters := prep.1.2.2.2.1
      let eIn : SEmitIn :=
        (((n, m, sddDM, D_π * D_π * D_Y, D_Y, sddIters, s.1.2.1),
          (gScaleP, gScaleD, wScale)),
         (prep.2.1, s.2.2.1.1, s.2.2.1.2))
      (eIn, (s.1, s.2.1, (prep.1, (prep.2.2.1, prep.2.2.2)), s.2.2.2.2)))
    |>.thenDo (sketchSDDEmitKeepRegion.first
        ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (SkPreScalars × (List ℕ × List ℕ)) × List ℕ))
    |>.thenDo (verified_action(fun z :
        (SEmitIn × List ℕ) ×
        ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (SkPreScalars × (List ℕ × List ℕ)) × List ℕ) =>
      let eIn := z.1.1; let rawSDD := z.1.2
      let sc4 := z.2.1; let acc := z.2.2.1; let scP := z.2.2.2.1.1; let piq := z.2.2.2.1.2
      let tape := z.2.2.2.2
      let n := scP.1.1.1; let k := scP.2.1.1.1; let sddSliceLen := scP.2.2.2.2.1
      (((k * n + sc4.2.2.1 * sddSliceLen, sddSliceLen), tape),
       (rawSDD, sc4, acc, (eIn.2.2.1, eIn.2.2.2), (scP, (eIn.2.1, piq.1, piq.2))))))
    |>.thenDo (skSliceOffTabReg.first
        (List ℕ × (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × SketchPreproc))
    |>.thenDo (verified_action(fun z :
        (((ℕ × ℕ) × List ℕ) × List ℕ) ×
        (List ℕ × (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × SketchPreproc) =>
      ((z.2.1, z.1.2), (z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, (z.2.2.2.2.2, z.1.1.2)))))
    |>.thenDo (R_sdd.first
        ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × (SketchPreproc × List ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        Output × ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × (SketchPreproc × List ℕ)) =>
      let y := z.1; let sc4 := z.2.1; let acc := z.2.2.1; let rhs := z.2.2.2.1
      let prep := z.2.2.2.2.1; let tape := z.2.2.2.2.2
      let n := prep.1.1.1.1; let D_Y := prep.1.2.1.2.1; let accCap := prep.1.2.1.2.2.2
      let remAdd := if y.1 = 1 then (if 0 < y.2.1 then n else 0) else 0
      let fl' := if sc4.2.2.2 = 0 then (if y.1 = 1 then (if 0 < y.2.1 then 0 else 1) else 1) else 1
      ((((remAdd, 0, y.2.1, D_Y, accCap), acc, y.2.2.2) : AccAddState),
       ((sc4.1 - 1, sc4.2.1 + 1, sc4.2.2.1 + 1, fl'), rhs, (prep, tape)))))
    |>.thenDo (accAddLoopReg.first
        ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (SketchPreproc × List ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        AccAddState × ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (SketchPreproc × List ℕ)) =>
      ((z.2.1, z.1.2.1, z.2.2.1, z.2.2.2) : SDDColState))))
    |>.congr (fun s => by
      unfold sddColStepFn
      dsimp only [skSliceOffLen]
      set eIn : SEmitIn :=
        (((s.2.2.2.1.1.1.1.1, s.2.2.2.1.1.1.1.2.1, s.2.2.2.1.1.2.2.1.1.2.2,
          s.2.2.2.1.1.1.2.1 * s.2.2.2.1.1.1.2.1 * s.2.2.2.1.1.2.1.2.1,
          s.2.2.2.1.1.2.1.2.1, s.2.2.2.1.1.2.2.2.1, s.1.2.1),
          (s.2.2.2.1.1.2.2.1.2.1, s.2.2.2.1.1.2.2.1.2.2.1, s.2.2.2.1.1.2.2.1.2.2.2)),
          (s.2.2.2.1.2.1, s.2.2.1.1, s.2.2.1.2))
      have hsl : (List.range s.2.2.2.1.1.2.2.2.2.1).map
          (skSliceOffWord ((s.2.2.2.1.1.2.1.1.1 * s.2.2.2.1.1.1.1.1 +
            s.1.2.2.1 * s.2.2.2.1.1.2.2.2.2.1, s.2.2.2.1.1.2.2.2.2.1), s.2.2.2.2)) =
          sliceBitOffset ((s.2.2.2.1.1.2.1.1.1 * s.2.2.2.1.1.1.1.1 +
            s.1.2.2.1 * s.2.2.2.1.1.2.2.2.2.1, s.2.2.2.1.1.2.2.2.2.1), s.2.2.2.2) := by
        unfold sliceBitOffset skSliceOffWord; rfl
      rw [hsl]
      set y := sddRun ((List.range (sEmitLen eIn)).map (sEmitWord eIn),
        sliceBitOffset ((s.2.2.2.1.1.2.1.1.1 * s.2.2.2.1.1.1.1.1 +
          s.1.2.2.1 * s.2.2.2.1.1.2.2.2.2.1, s.2.2.2.1.1.2.2.2.2.1), s.2.2.2.2))
      by_cases h1 : y.1 = 1
      · by_cases h2 : 0 < y.2.1
        · by_cases h3 : s.1.2.2.2 = 0 <;> simp [h1, h2, h3]
        · by_cases h3 : s.1.2.2.2 = 0 <;> simp [h1, h2, h3]
      · by_cases h3 : s.1.2.2.2 = 0 <;> simp [h1, h3])

private noncomputable def sddColProbe : CheckedProbe (Countdown.more sddColRem sddColDone) :=
  compile_checked_probe(Countdown.more sddColRem sddColDone)

private noncomputable def sddColBound (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) :
    IterationBound (Kernel.call (sddColStepFn sddRun) (sddColStepRegion sddRun R_sdd).plan.cost) where
  cap := skLinP2Env
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2.1 ∧
      SizeOK (m + 2) s.1.2.2.2 ∧
      SizeOK m s.2.1.1 ∧ SizeOK m s.2.1.2 ∧
      SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h211, h212⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, by simpa using h1221,
      h1222.widen (by omega), h211, h212, h221, h2221, h2222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hsi, hsl, hfl, hap, han, hrhs, hprep, htape⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hsiv := SizeOK.nat_iff.mp hsi
    have hslv := SizeOK.nat_iff.mp hsl
    have hCap : SizeOK m s.2.2.2.1.1.2.1.2.2.2 :=
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hprep).1).2).1).2).2).2
    unfold sddColStepFn; dsimp only [Countdown.output, accAddRem]
    set eIn : SEmitIn :=
      (((s.2.2.2.1.1.1.1.1, s.2.2.2.1.1.1.1.2.1, s.2.2.2.1.1.2.2.1.1.2.2,
        s.2.2.2.1.1.1.2.1 * s.2.2.2.1.1.1.2.1 * s.2.2.2.1.1.2.1.2.1,
        s.2.2.2.1.1.2.1.2.1, s.2.2.2.1.1.2.2.2.1, s.1.2.1),
        (s.2.2.2.1.1.2.2.1.2.1, s.2.2.2.1.1.2.2.1.2.2.1, s.2.2.2.1.1.2.2.1.2.2.2)),
        (s.2.2.2.1.2.1, s.2.2.1.1, s.2.2.1.2))
    set sl : List ℕ := sliceBitOffset
      ((s.2.2.2.1.1.2.1.1.1 * s.2.2.2.1.1.1.1.1 + s.1.2.2.1 * s.2.2.2.1.1.2.2.2.2.1,
        s.2.2.2.1.1.2.2.2.2.1), s.2.2.2.2)
    set yS := sddRun ((List.range (sEmitLen eIn)).map (sEmitWord eIn), sl)
    set remA := if yS.1 = 1 ∧ 0 < yS.2.1 then s.2.2.2.1.1.1.1.1 else 0
    set aSt : AccAddState :=
      ((remA, 0, yS.2.1, s.2.2.2.1.1.2.1.2.1, s.2.2.2.1.1.2.1.2.2.2),
       (s.2.1.1, s.2.1.2), yS.2.2.2)
    have hadd := accAddLoop_sizeOK m remA aSt hap han hCap
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by split_ifs <;> omega),
      hadd.1, hadd.2, hrhs, hprep, htape⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hsi, hsl, hfl, hap, han, hrhs, hprep, htape⟩ := hst
    change SizeOK (m + 2 * k + 2) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hsi.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hsl.widen (by omega), hfl.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hap.widen (by omega), han.widen (by omega)⟩,
         SizeOK.pair_iff.mpr ⟨hrhs.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hprep.widen (by omega), htape.widen (by omega)⟩⟩⟩⟩

private instance : Growth sddColRem := by unfold sddColRem; infer_instance
private noncomputable def sddColLoopReg (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) :
    VerifiedRegion (Countdown.output sddColRem sddColDone (sddColStepFn sddRun)) :=
  VerifiedRegion.countdown sddColRem sddColDone (sddColStepFn sddRun)
    (sddColStepRegion sddRun R_sdd) sddColProbe (fun _ _ => rfl) (sddColBound sddRun R_sdd)

private theorem sddColLoop_preserves (sddRun : List ℕ × List ℕ → Output) :
    ∀ (k : ℕ) (s : SDDColState),
      let fin := Countdown.run sddColDone (sddColStepFn sddRun) k s
      fin.2.2.1 = s.2.2.1 ∧ fin.2.2.2 = s.2.2.2 ∧
      fin.1.2.2.1 ≤ s.1.2.2.1 + k ∧ fin.1.2.2.2 ≤ max s.1.2.2.2 1 := by
  intro k
  induction k with
  | zero => intro s; exact ⟨rfl, rfl, Nat.le_refl _, le_max_left _ _⟩
  | succ k ih =>
    intro s
    simp only [Countdown.run, sddColDone]
    split_ifs with h0
    · have ihs := ih (sddColStepFn sddRun s)
      dsimp only [sddColStepFn] at ihs ⊢
      refine ⟨ihs.1, ihs.2.1, by omega, ?_⟩
      have hfl_le : ∀ (p : Prop) [Decidable p] (x : ℕ),
          x ≤ max (if p then 0 else 1) 1 → x ≤ max s.1.2.2.2 1 := by
        intro p _ x hx; split_ifs at hx <;> omega
      exact hfl_le _ _ ihs.2.2.2
    · exact ⟨rfl, rfl, by omega, le_max_left _ _⟩

-- Level 2: `k_JL`-column loop for one Taylor degree `r`.
private abbrev MatColState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) ×
  ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
  (SketchPreproc × List ℕ)
-- `((rem, col, rPlus1, sliceIdx, failFlag), ((vPos, vNeg), (vnPos, vnNeg), (sPos, sNeg)), (prep, tape))`
private def matColRem (s : MatColState) : ℕ := s.1.1
private def matColDone (s : MatColState) : ℕ := s.1.2.2.2.2

private def matColStepFn (sddRun : List ℕ × List ℕ → Output) (s : MatColState) : MatColState :=
  let rem := s.1.1; let col := s.1.2.1; let rPlus1 := s.1.2.2.1
  let sliceIdx := s.1.2.2.2.1; let fl := s.1.2.2.2.2
  let vPos := s.2.1.1.1; let vNeg := s.2.1.1.2
  let vnPos := s.2.1.2.1.1; let vnNeg := s.2.1.2.1.2
  let sPos := s.2.1.2.2.1; let sNeg := s.2.1.2.2.2
  let prep := s.2.2.1; let tape := s.2.2.2
  let n := prep.1.1.1.1; let t := prep.1.1.1.2.2
  let D_π := prep.1.1.2.1; let b := prep.1.1.2.2.2
  let k := prep.1.2.1.1.1; let yCap := prep.1.2.1.2.2.1
  let ηNum := prep.1.2.2.1.1.1; let ηDen := prep.1.2.2.1.1.2.1
  let piL := prep.2.2.1
  let cm := Countdown.output colMeanRem colMeanDone colMeanStep
    ((n, 0, k, col, 0, 0), (piL, vPos, vNeg))
  let rIn : RhsIn := ((n, k, col, D_π, cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (piL, vPos, vNeg))
  let rhsPos := (List.range n).map (rhsPosWord rIn)
  let rhsNeg := (List.range n).map (rhsNegWord rIn)
  let sddRes := Countdown.output sddColRem sddColDone (sddColStepFn sddRun)
    ((t, 0, sliceIdx, fl), (List.replicate n 0, List.replicate n 0), (rhsPos, rhsNeg), (prep, tape))
  let am := Countdown.output accMeanRem accMeanDone accMeanStep
    ((n, 0, 0, 0), (piL, sddRes.2.1.1, sddRes.2.1.2))
  let fl' := sddRes.1.2.2.2
  let den := 2 * b * rPlus1 * ηDen * D_π
  let remW := if fl' = 0 then n else 0
  let cw := Countdown.output colWriteRem colWriteDone colWriteStep
    (((remW, 0, k, col), (D_π, am.1.2.2.1, am.1.2.2.2, ηNum, den, yCap)),
     ((sddRes.2.1.1, sddRes.2.1.2), (vnPos, vnNeg), (sPos, sNeg)))
  ((rem - 1, col + 1, rPlus1, sddRes.1.2.2.1, fl'),
   ((vPos, vNeg), cw.2.2.1, cw.2.2.2), (prep, tape))

private noncomputable def matColStage1Reg :=
  verified_action(fun s : MatColState =>
      let n := s.2.2.1.1.1.1.1; let k := s.2.2.1.1.2.1.1.1; let col := s.1.2.1
      ((((n, 0, k, col, 0, 0), (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2)) : ColMeanState),
       (s.1, (s.2.1.2.1, s.2.1.2.2), (s.2.2.1.1, (s.2.2.1.2.1, s.2.2.1.2.2.2)), s.2.2.2)))
    |>.thenDo (colMeanLoopReg.first
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
         (SkPreScalars × (List ℕ × List ℕ)) × List ℕ))
    |>.thenDo (verified_action(fun z :
        ColMeanState ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
         (SkPreScalars × (List ℕ × List ℕ)) × List ℕ) =>
      let cm := z.1; let sc5 := z.2.1; let vns := z.2.2.1
      let scP := z.2.2.2.1.1; let rq := z.2.2.2.1.2; let tape := z.2.2.2.2
      let n := scP.1.1.1; let k := scP.2.1.1.1; let D_π := scP.1.2.1
      ((((n, k, sc5.2.1, D_π, cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), cm.2) : RhsIn),
       (sc5, vns, scP, rq, tape))))
    |>.thenDo (rhsPosTabReg.first
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
         SkPreScalars × (List ℕ × List ℕ) × List ℕ))
    |>.thenDo (verified_action(fun z :
        (RhsIn × List ℕ) ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
         SkPreScalars × (List ℕ × List ℕ) × List ℕ) =>
      (z.1.1, (z.1.2, z.2))))
    |>.thenDo (rhsNegTabReg.first
        (List ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
         SkPreScalars × (List ℕ × List ℕ) × List ℕ))
    |>.thenDo (verified_action(fun z :
        (RhsIn × List ℕ) ×
        (List ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
         SkPreScalars × (List ℕ × List ℕ) × List ℕ) =>
      let rIn := z.1.1; let rhsNeg := z.1.2; let rhsPos := z.2.1
      let sc5 := z.2.2.1; let vns := z.2.2.2.1; let scP := z.2.2.2.2.1
      let rq := z.2.2.2.2.2.1; let tape := z.2.2.2.2.2.2
      let prep : SketchPreproc := (scP, (rq.1, rIn.2.1, rq.2))
      (scP.1.1.1, (sc5, (rIn.2.2, vns), (rhsPos, rhsNeg), (prep, tape)))))

private noncomputable def matColStage2Reg (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) :=
  zeroNatListRegion.first
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
         (List ℕ × List ℕ) × (SketchPreproc × List ℕ))
    |>.thenDo (verified_action(fun z :
        List ℕ × ((ℕ × ℕ × ℕ × ℕ × ℕ) ×
          ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
          (List ℕ × List ℕ) × (SketchPreproc × List ℕ)) =>
      (z.2.2.2.2.1.1.1.1.1, (z.1, z.2))))
    |>.thenDo (zeroNatListRegion.first
        (List ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) ×
          ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
          (List ℕ × List ℕ) × (SketchPreproc × List ℕ)))
    |>.thenDo (verified_action(fun z :
        List ℕ × (List ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) ×
          ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
          (List ℕ × List ℕ) × (SketchPreproc × List ℕ)) =>
      let accNeg0 := z.1; let accPos0 := z.2.1; let sc5 := z.2.2.1
      let mats := z.2.2.2.1; let rhs := z.2.2.2.2.1; let pt := z.2.2.2.2.2
      let t := pt.1.1.1.1.2.2
      ((((t, 0, sc5.2.2.2.1, sc5.2.2.2.2), (accPos0, accNeg0), rhs, pt) : SDDColState),
       (sc5, mats))))
    |>.thenDo ((sddColLoopReg sddRun R_sdd).first
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))))

private noncomputable def matColStage3Reg :=
  verified_moving_action(fun z :
        SDDColState ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))) =>
      let sr := z.1; let sc5 := z.2.1; let mats := z.2.2
      let prep := sr.2.2.2.1; let tape := sr.2.2.2.2
      let n := prep.1.1.1.1
      ((((n, 0, 0, 0), (prep.2.2.1, sr.2.1.1, sr.2.1.2)) : AccMeanState),
       ((sc5.1 - 1, sc5.2.1, sc5.2.2.1, sr.1.2.2.1, sr.1.2.2.2), mats,
        (prep.1, (prep.2.1, prep.2.2.2)), tape)))
    |>.thenDo (accMeanLoopReg.first
        ((ℕ × ℕ × ℕ × ℕ × ℕ) ×
         ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
         (SkPreScalars × (List ℕ × List ℕ)) × List ℕ))
    |>.thenDo (verified_action(fun z :
        AccMeanState ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) ×
         ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
         (SkPreScalars × (List ℕ × List ℕ)) × List ℕ) =>
      let am := z.1; let sc5 := z.2.1; let mats := z.2.2.1
      let scP := z.2.2.2.1.1; let rq := z.2.2.2.1.2; let tape := z.2.2.2.2
      let n := scP.1.1.1; let D_π := scP.1.2.1; let b := scP.1.2.2.2
      let k := scP.2.1.1.1; let yCap := scP.2.1.2.2.1
      let ηNum := scP.2.2.1.1.1; let ηDen := scP.2.2.1.1.2.1
      let den := 2 * b * sc5.2.2.1 * ηDen * D_π
      let remW := if sc5.2.2.2.2 = 0 then n else 0
      let prep : SketchPreproc := (scP, (rq.1, am.2.1, rq.2))
      (((((remW, 0, k, sc5.2.1), (D_π, am.1.2.2.1, am.1.2.2.2, ηNum, den, yCap)),
         ((am.2.2.1, am.2.2.2), mats.2.1, mats.2.2)) : ColWriteState),
       ((sc5.1, sc5.2.1 + 1, sc5.2.2.1, sc5.2.2.2.1, sc5.2.2.2.2), mats.1, (prep, tape)))))
    |>.thenDo (colWriteLoopReg.first
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (SketchPreproc × List ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        ColWriteState × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (SketchPreproc × List ℕ)) =>
      ((z.2.1, (z.2.2.1, z.1.2.2.1, z.1.2.2.2), z.2.2.2) : MatColState)))

private noncomputable def matColStepRegion (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) : VerifiedRegion (matColStepFn sddRun) :=
  ((matColStage1Reg |>.thenDo (matColStage2Reg sddRun R_sdd)) |>.thenDo matColStage3Reg).congr (fun s => by
    unfold matColStepFn
    dsimp only [Countdown.output, colMeanRem, rhsLen, sddColRem, accMeanRem, colWriteRem]
    have hcm := colMeanStep_preserves_env s.2.2.1.1.1.1.1
      ((s.2.2.1.1.1.1.1, 0, s.2.2.1.1.2.1.1.1, s.1.2.1, 0, 0),
       (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2))
    set cm := Countdown.run colMeanDone colMeanStep s.2.2.1.1.1.1.1
      ((s.2.2.1.1.1.1.1, 0, s.2.2.1.1.2.1.1.1, s.1.2.1, 0, 0),
       (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2))
    set rIn : RhsIn := ((s.2.2.1.1.1.1.1, s.2.2.1.1.2.1.1.1, s.1.2.1, s.2.2.1.1.1.2.1,
      cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2))
    set sdIn : SDDColState :=
      ((s.2.2.1.1.1.1.2.2, 0, s.1.2.2.2.1, s.1.2.2.2.2),
       (List.replicate s.2.2.1.1.1.1.1 0, List.replicate s.2.2.1.1.1.1.1 0),
       ((List.range s.2.2.1.1.1.1.1).map (rhsPosWord rIn),
        (List.range s.2.2.1.1.1.1.1).map (rhsNegWord rIn)),
       (s.2.2.1, s.2.2.2))
    have hsd := sddColLoop_preserves sddRun s.2.2.1.1.1.1.2.2 sdIn
    set sr := Countdown.run sddColDone (sddColStepFn sddRun) s.2.2.1.1.1.1.2.2 sdIn
    have ham := accMeanStep_preserves_env s.2.2.1.1.1.1.1
      ((s.2.2.1.1.1.1.1, 0, 0, 0), (s.2.2.1.2.2.1, sr.2.1.1, sr.2.1.2))
    rw [hcm]
    dsimp only
    rw [hsd.2.1]
    rw [ham])

private noncomputable def matColProbe : CheckedProbe (Countdown.more matColRem matColDone) :=
  compile_checked_probe(Countdown.more matColRem matColDone)

private noncomputable def matColBound (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) :
    IterationBound (Kernel.call (matColStepFn sddRun) (matColStepRegion sddRun R_sdd).plan.cost) where
  cap := skLinMulP2Env
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK m s.1.2.2.1 ∧
      SizeOK (m + m * k) s.1.2.2.2.1 ∧ SizeOK (m + 2) s.1.2.2.2.2 ∧
      SizeOK m s.2.1.1 ∧ SizeOK m s.2.1.2.1.1 ∧ SizeOK m s.2.1.2.1.2 ∧
      SizeOK m s.2.1.2.2.1 ∧ SizeOK m s.2.1.2.2.2 ∧
      SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h211, h212⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨h2121, h2122⟩ := SizeOK.pair_iff.mp h212
    obtain ⟨h21211, h21212⟩ := SizeOK.pair_iff.mp h2121
    obtain ⟨h21221, h21222⟩ := SizeOK.pair_iff.mp h2122
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221, by simpa using h12221,
      h12222.widen (by omega), h211, h21211, h21212, h21221, h21222, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hcol, hr1, hsl, hfl, hv, hvnp, hvnn, hsp, hsn, hprep, htape⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem; have hcolv := SizeOK.nat_iff.mp hcol
    have hslv := SizeOK.nat_iff.mp hsl; have hflv := SizeOK.nat_iff.mp hfl
    have ht_lt : s.2.2.1.1.1.1.2.2 < m := SizeOK.nat_iff.mp
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hprep).1).1).1).2).2
    have hCap : SizeOK m s.2.2.1.1.2.1.2.2.1 :=
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hprep).1).2).1).2).2).1
    have hbound : m + m * k + m = m + m * (k + 1) := by ring
    unfold matColStepFn
    dsimp only [Countdown.output, colMeanRem, sddColRem, accMeanRem, colWriteRem]
    set cm := Countdown.run colMeanDone colMeanStep s.2.2.1.1.1.1.1
      ((s.2.2.1.1.1.1.1, 0, s.2.2.1.1.2.1.1.1, s.1.2.1, 0, 0),
       (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2))
    set rIn : RhsIn := ((s.2.2.1.1.1.1.1, s.2.2.1.1.2.1.1.1, s.1.2.1, s.2.2.1.1.1.2.1,
      cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2))
    set sdIn : SDDColState :=
      ((s.2.2.1.1.1.1.2.2, 0, s.1.2.2.2.1, s.1.2.2.2.2),
       (List.replicate s.2.2.1.1.1.1.1 0, List.replicate s.2.2.1.1.1.1.1 0),
       ((List.range s.2.2.1.1.1.1.1).map (rhsPosWord rIn),
        (List.range s.2.2.1.1.1.1.1).map (rhsNegWord rIn)), (s.2.2.1, s.2.2.2))
    have hsd := sddColLoop_preserves sddRun s.2.2.1.1.1.1.2.2 sdIn
    set sr := Countdown.run sddColDone (sddColStepFn sddRun) s.2.2.1.1.1.1.2.2 sdIn
    set am := Countdown.run accMeanDone accMeanStep s.2.2.1.1.1.1.1
      ((s.2.2.1.1.1.1.1, 0, 0, 0), (s.2.2.1.2.2.1, sr.2.1.1, sr.2.1.2))
    set remW := if sr.1.2.2.2 = 0 then s.2.2.1.1.1.1.1 else 0
    set den := 2 * s.2.2.1.1.1.2.2.2 * s.1.2.2.1 * s.2.2.1.1.2.2.1.1.2.1 * s.2.2.1.1.1.2.1
    set cwIn : ColWriteState :=
      (((remW, 0, s.2.2.1.1.2.1.1.1, s.1.2.1),
        (s.2.2.1.1.1.2.1, am.1.2.2.1, am.1.2.2.2, s.2.2.1.1.2.2.1.1.1, den, s.2.2.1.1.2.1.2.2.1)),
       ((sr.2.1.1, sr.2.1.2), (s.2.1.2.1.1, s.2.1.2.1.2), (s.2.1.2.2.1, s.2.1.2.2.2)))
    have hcw := colWriteLoop_sizeOK m remW cwIn hvnp hvnn hsp hsn hCap
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hr1,
      SizeOK.nat_iff.mpr (by have := hsd.2.2.1; dsimp only [sdIn] at this; rw [← hbound]; omega),
      SizeOK.nat_iff.mpr (by have := hsd.2.2.2; dsimp only [sdIn] at this; omega),
      hv, hcw.1, hcw.2.1, hcw.2.2.1, hcw.2.2.2, hprep, htape⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hcol, hr1, hsl, hfl, hv, hvnp, hvnn, hsp, hsn, hprep, htape⟩ := hst
    change SizeOK (m + m * k + 2 * k + 2) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hcol.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hr1.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hsl.widen (by omega), hfl.widen (by omega)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
          SizeOK.pair_iff.mpr
            ⟨SizeOK.pair_iff.mpr ⟨hvnp.widen (by omega), hvnn.widen (by omega)⟩,
             SizeOK.pair_iff.mpr ⟨hsp.widen (by omega), hsn.widen (by omega)⟩⟩⟩,
         SizeOK.pair_iff.mpr ⟨hprep.widen (by omega), htape.widen (by omega)⟩⟩⟩

private instance : Growth matColRem := by unfold matColRem; infer_instance
private noncomputable def matColLoopReg (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) :
    VerifiedRegion (Countdown.output matColRem matColDone (matColStepFn sddRun)) :=
  VerifiedRegion.countdown matColRem matColDone (matColStepFn sddRun)
    (matColStepRegion sddRun R_sdd) matColProbe (fun _ _ => rfl) (matColBound sddRun R_sdd)

private theorem matColLoop_preserves (sddRun : List ℕ × List ℕ → Output) :
    ∀ (k : ℕ) (s : MatColState),
      let fin := Countdown.run matColDone (matColStepFn sddRun) k s
      fin.2.1.1 = s.2.1.1 ∧ fin.2.2 = s.2.2 ∧
      fin.1.2.2.2.1 ≤ s.1.2.2.2.1 + k * s.2.2.1.1.1.1.2.2 ∧
      fin.1.2.2.2.2 ≤ max s.1.2.2.2.2 1 := by
  intro k
  induction k with
  | zero =>
    intro s
    exact ⟨rfl, rfl, by change s.1.2.2.2.1 ≤ s.1.2.2.2.1 + 0 * _; omega, le_max_left _ _⟩
  | succ k ih =>
    intro s
    simp only [Countdown.run, matColDone]
    split_ifs with h0
    · have ihs := ih (matColStepFn sddRun s)
      dsimp only [matColStepFn, Countdown.output, colMeanRem, sddColRem, accMeanRem, colWriteRem] at ihs ⊢
      set cm := Countdown.run colMeanDone colMeanStep s.2.2.1.1.1.1.1
        ((s.2.2.1.1.1.1.1, 0, s.2.2.1.1.2.1.1.1, s.1.2.1, 0, 0),
         (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2))
      set rIn : RhsIn := ((s.2.2.1.1.1.1.1, s.2.2.1.1.2.1.1.1, s.1.2.1, s.2.2.1.1.1.2.1,
        cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2))
      set sdIn : SDDColState :=
        ((s.2.2.1.1.1.1.2.2, 0, s.1.2.2.2.1, s.1.2.2.2.2),
         (List.replicate s.2.2.1.1.1.1.1 0, List.replicate s.2.2.1.1.1.1.1 0),
         ((List.range s.2.2.1.1.1.1.1).map (rhsPosWord rIn),
          (List.range s.2.2.1.1.1.1.1).map (rhsNegWord rIn)), s.2.2)
      have hsd := sddColLoop_preserves sddRun s.2.2.1.1.1.1.2.2 sdIn
      refine ⟨ihs.1, ihs.2.1, ?_, ?_⟩
      · calc (Countdown.run matColDone (matColStepFn sddRun) k _).1.2.2.2.1
            ≤ (Countdown.run sddColDone (sddColStepFn sddRun) s.2.2.1.1.1.1.2.2 sdIn).1.2.2.1 +
              k * s.2.2.1.1.1.1.2.2 := ihs.2.2.1
          _ ≤ (s.1.2.2.2.1 + s.2.2.1.1.1.1.2.2) + k * s.2.2.1.1.1.1.2.2 :=
              Nat.add_le_add_right hsd.2.2.1 _
          _ = s.1.2.2.2.1 + (k + 1) * s.2.2.1.1.1.1.2.2 := by ring
      · calc (Countdown.run matColDone (matColStepFn sddRun) k _).1.2.2.2.2
            ≤ max (Countdown.run sddColDone (sddColStepFn sddRun) s.2.2.1.1.1.1.2.2 sdIn).1.2.2.2 1 := ihs.2.2.2
          _ ≤ max (max s.1.2.2.2.2 1) 1 := max_le_max_right 1 hsd.2.2.2
          _ = max s.1.2.2.2.2 1 := max_eq_left (le_max_right _ _)
    · exact ⟨rfl, rfl, by omega, le_max_left _ _⟩

private theorem matColLoop_sizeOK (sddRun : List ℕ × List ℕ → Output) (m : ℕ) :
    ∀ (k : ℕ) (s : MatColState),
      SizeOK m s.2.1.2.1.1 → SizeOK m s.2.1.2.1.2 →
      SizeOK m s.2.1.2.2.1 → SizeOK m s.2.1.2.2.2 →
      SizeOK m s.2.2.1.1.2.1.2.2.1 →
      let fin := Countdown.run matColDone (matColStepFn sddRun) k s
      SizeOK m fin.2.1.2.1.1 ∧ SizeOK m fin.2.1.2.1.2 ∧
      SizeOK m fin.2.1.2.2.1 ∧ SizeOK m fin.2.1.2.2.2 := by
  intro k
  induction k with
  | zero => intro s h1 h2 h3 h4 _; exact ⟨h1, h2, h3, h4⟩
  | succ k ih =>
    intro s h1 h2 h3 h4 hCap
    simp only [Countdown.run, matColDone]
    split_ifs with h0
    · set cm := Countdown.output colMeanRem colMeanDone colMeanStep
        ((s.2.2.1.1.1.1.1, 0, s.2.2.1.1.2.1.1.1, s.1.2.1, 0, 0),
         (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2))
      set rIn : RhsIn := ((s.2.2.1.1.1.1.1, s.2.2.1.1.2.1.1.1, s.1.2.1, s.2.2.1.1.1.2.1,
        cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2))
      set sr := Countdown.output sddColRem sddColDone (sddColStepFn sddRun)
        ((s.2.2.1.1.1.1.2.2, 0, s.1.2.2.2.1, s.1.2.2.2.2),
         (List.replicate s.2.2.1.1.1.1.1 0, List.replicate s.2.2.1.1.1.1.1 0),
         ((List.range s.2.2.1.1.1.1.1).map (rhsPosWord rIn),
          (List.range s.2.2.1.1.1.1.1).map (rhsNegWord rIn)), s.2.2)
      set am := Countdown.output accMeanRem accMeanDone accMeanStep
        ((s.2.2.1.1.1.1.1, 0, 0, 0), (s.2.2.1.2.2.1, sr.2.1.1, sr.2.1.2))
      set remW := if sr.1.2.2.2 = 0 then s.2.2.1.1.1.1.1 else 0
      set den := 2 * s.2.2.1.1.1.2.2.2 * s.1.2.2.1 * s.2.2.1.1.2.2.1.1.2.1 * s.2.2.1.1.1.2.1
      set cwIn : ColWriteState :=
        (((remW, 0, s.2.2.1.1.2.1.1.1, s.1.2.1),
          (s.2.2.1.1.1.2.1, am.1.2.2.1, am.1.2.2.2, s.2.2.1.1.2.2.1.1.1, den, s.2.2.1.1.2.1.2.2.1)),
         ((sr.2.1.1, sr.2.1.2), (s.2.1.2.1.1, s.2.1.2.1.2), (s.2.1.2.2.1, s.2.1.2.2.2)))
      have hcw := colWriteLoop_sizeOK m remW cwIn h1 h2 h3 h4 hCap
      exact ih (matColStepFn sddRun s) hcw.1 hcw.2.1 hcw.2.2.1 hcw.2.2.2 hCap
    · exact ⟨h1, h2, h3, h4⟩

-- Level 3: `d_Tay`-degree Taylor loop for one segment.
private abbrev TaylorState :=
  (ℕ × ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × (SketchPreproc × List ℕ)
-- `((rem, rPlus1, sliceIdx, failFlag), ((vPos, vNeg), (sPos, sNeg)), (prep, tape))`
private def taylorRem (s : TaylorState) : ℕ := s.1.1
def taylorDone (s : TaylorState) : ℕ := s.1.2.2.2

def taylorStepFn (sddRun : List ℕ × List ℕ → Output) (s : TaylorState) : TaylorState :=
  let rem := s.1.1; let rPlus1 := s.1.2.1; let sliceIdx := s.1.2.2.1; let fl := s.1.2.2.2
  let prep := s.2.2.1; let len := s.2.1.1.1.length; let k := prep.1.2.1.1.1
  let mc := Countdown.output matColRem matColDone (matColStepFn sddRun)
    ((k, 0, rPlus1, sliceIdx, fl),
     (s.2.1.1, (List.replicate len 0, List.replicate len 0), s.2.1.2), s.2.2)
  ((rem - 1, rPlus1 + 1, mc.1.2.2.2.1, mc.1.2.2.2.2), (mc.2.1.2.1, mc.2.1.2.2), mc.2.2)

private noncomputable def taylorStepRegion (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) : VerifiedRegion (taylorStepFn sddRun) :=
  (verified_action(fun s : TaylorState => (s.2.1.1.1.length, s))
    |>.thenDo (zeroNatListRegion.first TaylorState)
    |>.thenDo (verified_action(fun z : List ℕ × TaylorState =>
      (z.2.2.1.1.1.length, (z.1, z.2))))
    |>.thenDo (zeroNatListRegion.first (List ℕ × TaylorState))
    |>.thenDo (verified_action(fun z : List ℕ × (List ℕ × TaylorState) =>
      let vnNeg0 := z.1; let vnPos0 := z.2.1; let s := z.2.2
      let k := s.2.2.1.1.2.1.1.1
      ((((k, 0, s.1.2.1, s.1.2.2.1, s.1.2.2.2),
         (s.2.1.1, (vnPos0, vnNeg0), s.2.1.2), s.2.2) : MatColState), (s.1.1 - 1, s.1.2.1 + 1))))
    |>.thenDo ((matColLoopReg sddRun R_sdd).first (ℕ × ℕ))
    |>.thenDo (verified_moving_action(fun z : MatColState × (ℕ × ℕ) =>
      (((z.2.1, z.2.2, z.1.1.2.2.2.1, z.1.1.2.2.2.2),
        (z.1.2.1.2.1, z.1.2.1.2.2), z.1.2.2) : TaylorState))))
    |>.congr (fun _ => rfl)

private noncomputable def taylorProbe : CheckedProbe (Countdown.more taylorRem taylorDone) :=
  compile_checked_probe(Countdown.more taylorRem taylorDone)

private noncomputable def taylorBound (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) :
    IterationBound (Kernel.call (taylorStepFn sddRun) (taylorStepRegion sddRun R_sdd).plan.cost) where
  cap := skQuadP2Env
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK (m + 2 * m * m * k) s.1.2.2.1 ∧ SizeOK (m + 2) s.1.2.2.2 ∧
      SizeOK m s.2.1.1.1 ∧ SizeOK m s.2.1.1.2 ∧
      SizeOK m s.2.1.2.1 ∧ SizeOK m s.2.1.2.2 ∧
      SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h211, h212⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨h2111, h2112⟩ := SizeOK.pair_iff.mp h211
    obtain ⟨h2121, h2122⟩ := SizeOK.pair_iff.mp h212
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, by simpa using h1221,
      h1222.widen (by omega), h2111, h2112, h2121, h2122, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hr1, hsl, hfl, hvp, hvn, hsp, hsn, hprep, htape⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem; have hr1v := SizeOK.nat_iff.mp hr1
    have hslv := SizeOK.nat_iff.mp hsl; have hflv := SizeOK.nat_iff.mp hfl
    have hk_lt : s.2.2.1.1.2.1.1.1 < m := SizeOK.nat_iff.mp
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hprep).1).2).1).1).1
    have ht_lt : s.2.2.1.1.1.1.2.2 < m := SizeOK.nat_iff.mp
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hprep).1).1).1).2).2
    have hCap : SizeOK m s.2.2.1.1.2.1.2.2.1 :=
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hprep).1).2).1).2).2).1
    have hzero : SizeOK m (List.replicate s.2.1.1.1.length 0) :=
      list_sizeOK_of_all_lt (by simp; exact (SizeOK.list_iff.mp hvp).1)
        fun x hx => by simp [List.mem_replicate] at hx; omega
    have hmc_p := matColLoop_preserves sddRun s.2.2.1.1.2.1.1.1
      ((s.2.2.1.1.2.1.1.1, 0, s.1.2.1, s.1.2.2.1, s.1.2.2.2),
       (s.2.1.1, (List.replicate s.2.1.1.1.length 0,
                  List.replicate s.2.1.1.1.length 0), s.2.1.2), s.2.2)
    have hmc_s := matColLoop_sizeOK sddRun m s.2.2.1.1.2.1.1.1
      ((s.2.2.1.1.2.1.1.1, 0, s.1.2.1, s.1.2.2.1, s.1.2.2.2),
       (s.2.1.1, (List.replicate s.2.1.1.1.length 0,
                  List.replicate s.2.1.1.1.length 0), s.2.1.2), s.2.2)
      hzero hzero hsp hsn hCap
    have hkt : s.2.2.1.1.2.1.1.1 * s.2.2.1.1.1.1.2.2 ≤ 2 * m * m := by nlinarith
    have hbound : m + 2 * m * m * k + 2 * m * m = m + 2 * m * m * (k + 1) := by ring
    unfold taylorStepFn; dsimp only [Countdown.output, matColRem]
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr (by have := hmc_p.2.2.1; dsimp only at this; rw [← hbound]; omega),
      SizeOK.nat_iff.mpr (by have := hmc_p.2.2.2; dsimp only at this; omega),
      hmc_s.1, hmc_s.2.1, hmc_s.2.2.1, hmc_s.2.2.2,
      by rw [hmc_p.2.1]; exact hprep, by rw [hmc_p.2.1]; exact htape⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hr1, hsl, hfl, hvp, hvn, hsp, hsn, hprep, htape⟩ := hst
    change SizeOK (m + 2 * m * m * k + 2 * k + 2) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hr1.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hsl.widen (by omega), hfl.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr
          ⟨SizeOK.pair_iff.mpr ⟨hvp.widen (by omega), hvn.widen (by omega)⟩,
           SizeOK.pair_iff.mpr ⟨hsp.widen (by omega), hsn.widen (by omega)⟩⟩,
         SizeOK.pair_iff.mpr ⟨hprep.widen (by omega), htape.widen (by omega)⟩⟩⟩

private instance : Growth taylorRem := by unfold taylorRem; infer_instance
private noncomputable def taylorLoopReg (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) :
    VerifiedRegion (Countdown.output taylorRem taylorDone (taylorStepFn sddRun)) :=
  VerifiedRegion.countdown taylorRem taylorDone (taylorStepFn sddRun)
    (taylorStepRegion sddRun R_sdd) taylorProbe (fun _ _ => rfl) (taylorBound sddRun R_sdd)

private theorem taylorLoop_preserves (sddRun : List ℕ × List ℕ → Output) :
    ∀ (k : ℕ) (s : TaylorState),
      let fin := Countdown.run taylorDone (taylorStepFn sddRun) k s
      fin.2.2 = s.2.2 ∧
      fin.1.2.2.1 ≤ s.1.2.2.1 + k * (s.2.2.1.1.2.1.1.1 * s.2.2.1.1.1.1.2.2) ∧
      fin.1.2.2.2 ≤ max s.1.2.2.2 1 := by
  intro k
  induction k with
  | zero =>
    intro s
    exact ⟨rfl, by change s.1.2.2.1 ≤ s.1.2.2.1 + 0 * _; omega, le_max_left _ _⟩
  | succ k ih =>
    intro s
    simp only [Countdown.run, taylorDone]
    split_ifs with h0
    · have ihs := ih (taylorStepFn sddRun s)
      have hmc := matColLoop_preserves sddRun s.2.2.1.1.2.1.1.1
        ((s.2.2.1.1.2.1.1.1, 0, s.1.2.1, s.1.2.2.1, s.1.2.2.2),
         (s.2.1.1, (List.replicate s.2.1.1.1.length 0,
                    List.replicate s.2.1.1.1.length 0), s.2.1.2), s.2.2)
      dsimp only [taylorStepFn, Countdown.output, matColRem] at ihs ⊢
      refine ⟨by rw [ihs.1, hmc.2.1], ?_, ?_⟩
      · rw [hmc.2.1] at ihs ⊢
        calc _ ≤ _ := ihs.2.1
          _ ≤ (s.1.2.2.1 + s.2.2.1.1.2.1.1.1 * s.2.2.1.1.1.1.2.2) +
              k * (s.2.2.1.1.2.1.1.1 * s.2.2.1.1.1.1.2.2) := Nat.add_le_add_right hmc.2.2.1 _
          _ = s.1.2.2.1 + (k + 1) * (s.2.2.1.1.2.1.1.1 * s.2.2.1.1.1.1.2.2) := by ring
      · calc _ ≤ _ := ihs.2.2
          _ ≤ max (max s.1.2.2.2 1) 1 := max_le_max_right 1 hmc.2.2.2
          _ = max s.1.2.2.2 1 := max_eq_left (le_max_right _ _)
    · exact ⟨rfl, by omega, le_max_left _ _⟩

-- Level 4: `b`-segment scaling-and-squaring loop.
-- `((rem, sliceIdx, failFlag), (yPos, yNeg), (prep, tape))`
def segRem (s : SegState) : ℕ := s.1.1
def segDone (s : SegState) : ℕ := s.1.2.2

def segStepFn (sddRun : List ℕ × List ℕ → Output) (s : SegState) : SegState :=
  let rem := s.1.1; let sliceIdx := s.1.2.1; let fl := s.1.2.2
  let prep := s.2.2.1; let n := prep.1.1.1.1; let D_π := prep.1.1.2.1
  let k := prep.1.2.1.1.1; let d_Tay := prep.1.2.1.1.2.1
  let D_Y := prep.1.2.1.2.1; let yCap := prep.1.2.1.2.2.1
  let tl := Countdown.output taylorRem taylorDone (taylorStepFn sddRun)
    ((d_Tay, 1, sliceIdx, fl), (s.2.1, s.2.1), s.2.2)
  let nm := sketchNormKeepFn ((n, k, D_π, D_Y, yCap), (tl.2.2.1.2.2.1, tl.2.1.2.1, tl.2.1.2.2))
  let fl' := if tl.1.2.2.2 = 0 ∧ 0 < nm.1.1 then 0 else 1
  ((rem - 1, tl.1.2.2.1, fl'), nm.1.2,
   ((tl.2.2.1.1, (tl.2.2.1.2.1, nm.2, tl.2.2.1.2.2.2)), tl.2.2.2))

private noncomputable def segStepRegion (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) : VerifiedRegion (segStepFn sddRun) :=
  (verified_action(fun s : SegState => (s.2.1.1, (s.1, s.2.1.2, s.2.2)))
    |>.thenDo (copyListKeepRegion.first ((ℕ × ℕ × ℕ) × List ℕ × (SketchPreproc × List ℕ)))
    |>.thenDo (verified_action(fun z :
        (List ℕ × List ℕ) × ((ℕ × ℕ × ℕ) × List ℕ × (SketchPreproc × List ℕ)) =>
      (z.2.2.1, (z.1, z.2.1, z.2.2.2))))
    |>.thenDo (copyListKeepRegion.first
        ((List ℕ × List ℕ) × (ℕ × ℕ × ℕ) × (SketchPreproc × List ℕ)))
    |>.thenDo (verified_action(fun z :
        (List ℕ × List ℕ) × ((List ℕ × List ℕ) × (ℕ × ℕ × ℕ) × (SketchPreproc × List ℕ)) =>
      let yNeg := z.1.1; let sNeg0 := z.1.2
      let yPos := z.2.1.1; let sPos0 := z.2.1.2
      let sc3 := z.2.2.1; let pt := z.2.2.2
      let d_Tay := pt.1.1.2.1.1.2.1
      ((((d_Tay, 1, sc3.2.1, sc3.2.2), ((yPos, yNeg), (sPos0, sNeg0)), pt) : TaylorState),
       sc3.1 - 1)))
    |>.thenDo ((taylorLoopReg sddRun R_sdd).first ℕ)
    |>.thenDo (verified_moving_action(fun z : TaylorState × ℕ =>
      let tl := z.1; let rem' := z.2
      let prep := tl.2.2.1; let tape := tl.2.2.2
      let n := prep.1.1.1.1; let D_π := prep.1.1.2.1
      let k := prep.1.2.1.1.1; let D_Y := prep.1.2.1.2.1; let yCap := prep.1.2.1.2.2.1
      ((((n, k, D_π, D_Y, yCap), (prep.2.2.1, tl.2.1.2.1, tl.2.1.2.2)) : NormIn),
       ((rem', tl.1.2.2.1, tl.1.2.2.2), (prep.1, (prep.2.1, prep.2.2.2)), tape))))
    |>.thenDo (sketchNormKeepRegion.first
        ((ℕ × ℕ × ℕ) × (SkPreScalars × (List ℕ × List ℕ)) × List ℕ))
    |>.thenDo (verified_action(fun z :
        NormOut × ((ℕ × ℕ × ℕ) × (SkPreScalars × (List ℕ × List ℕ)) × List ℕ) =>
      let nm := z.1; let sc3 := z.2.1; let scP := z.2.2.1.1; let rq := z.2.2.1.2; let tape := z.2.2.2
      let fl' := if sc3.2.2 = 0 then (if 0 < nm.1.1 then 0 else 1) else 1
      (((sc3.1, sc3.2.1, fl'), nm.1.2, ((scP, (rq.1, nm.2, rq.2)), tape)) : SegState))))
    |>.congr (fun s => by
      unfold segStepFn
      dsimp only
      set tl := Countdown.output taylorRem taylorDone (taylorStepFn sddRun)
        ((s.2.2.1.1.2.1.1.2.1, 1, s.1.2.1, s.1.2.2), (s.2.1, s.2.1), s.2.2)
      have htl_pt : tl.2.2 = s.2.2 :=
        (taylorLoop_preserves sddRun s.2.2.1.1.2.1.1.2.1
          ((s.2.2.1.1.2.1.1.2.1, 1, s.1.2.1, s.1.2.2), (s.2.1, s.2.1), s.2.2)).1
      have htl_p : tl.2.2.1 = s.2.2.1 := congrArg Prod.fst htl_pt
      set nmIn : NormIn :=
        ((s.2.2.1.1.1.1.1, s.2.2.1.1.2.1.1.1, s.2.2.1.1.1.2.1, s.2.2.1.1.2.1.2.1, s.2.2.1.1.2.1.2.2.1),
         (s.2.2.1.2.2.1, tl.2.1.2.1, tl.2.1.2.2))
      rw [htl_p]
      by_cases h1 : tl.1.2.2.2 = 0
      · by_cases h2 : 0 < (sketchNormKeepFn nmIn).1.1 <;> simp [h1, h2]
      · simp [h1])

private noncomputable def segProbe : CheckedProbe (Countdown.more segRem segDone) :=
  compile_checked_probe(Countdown.more segRem segDone)

private theorem colWriteLoop_preserves_len :
    ∀ (k : ℕ) (s : ColWriteState),
      let fin := Countdown.run colWriteDone colWriteStep k s
      fin.2.2.1.1.length = s.2.2.1.1.length ∧ fin.2.2.1.2.length = s.2.2.1.2.length ∧
      fin.2.2.2.1.length = s.2.2.2.1.length ∧ fin.2.2.2.2.length = s.2.2.2.2.length := by
  intro k
  induction k with
  | zero => intro s; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro s
    simp only [Countdown.run, colWriteDone, ↓reduceIte]
    have h := ih (colWriteStep s)
    simpa [colWriteStep] using h

private theorem matColLoop_preserves_len (sddRun : List ℕ × List ℕ → Output) :
    ∀ (k : ℕ) (s : MatColState),
      let fin := Countdown.run matColDone (matColStepFn sddRun) k s
      fin.2.1.2.1.1.length = s.2.1.2.1.1.length ∧ fin.2.1.2.1.2.length = s.2.1.2.1.2.length ∧
      fin.2.1.2.2.1.length = s.2.1.2.2.1.length ∧ fin.2.1.2.2.2.length = s.2.1.2.2.2.length := by
  intro k
  induction k with
  | zero => intro s; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro s
    simp only [Countdown.run, matColDone]
    split_ifs with h0
    · have h := ih (matColStepFn sddRun s)
      set cm := Countdown.output colMeanRem colMeanDone colMeanStep
        ((s.2.2.1.1.1.1.1, 0, s.2.2.1.1.2.1.1.1, s.1.2.1, 0, 0),
         (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2))
      set rIn : RhsIn := ((s.2.2.1.1.1.1.1, s.2.2.1.1.2.1.1.1, s.1.2.1, s.2.2.1.1.1.2.1,
        cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (s.2.2.1.2.2.1, s.2.1.1.1, s.2.1.1.2))
      set sr := Countdown.output sddColRem sddColDone (sddColStepFn sddRun)
        ((s.2.2.1.1.1.1.2.2, 0, s.1.2.2.2.1, s.1.2.2.2.2),
         (List.replicate s.2.2.1.1.1.1.1 0, List.replicate s.2.2.1.1.1.1.1 0),
         ((List.range s.2.2.1.1.1.1.1).map (rhsPosWord rIn),
          (List.range s.2.2.1.1.1.1.1).map (rhsNegWord rIn)), s.2.2)
      set am := Countdown.output accMeanRem accMeanDone accMeanStep
        ((s.2.2.1.1.1.1.1, 0, 0, 0), (s.2.2.1.2.2.1, sr.2.1.1, sr.2.1.2))
      set remW := if sr.1.2.2.2 = 0 then s.2.2.1.1.1.1.1 else 0
      set den := 2 * s.2.2.1.1.1.2.2.2 * s.1.2.2.1 * s.2.2.1.1.2.2.1.1.2.1 * s.2.2.1.1.1.2.1
      set cwIn : ColWriteState :=
        (((remW, 0, s.2.2.1.1.2.1.1.1, s.1.2.1),
          (s.2.2.1.1.1.2.1, am.1.2.2.1, am.1.2.2.2, s.2.2.1.1.2.2.1.1.1, den, s.2.2.1.1.2.1.2.2.1)),
         ((sr.2.1.1, sr.2.1.2), (s.2.1.2.1.1, s.2.1.2.1.2), (s.2.1.2.2.1, s.2.1.2.2.2)))
      have hc := colWriteLoop_preserves_len remW cwIn
      dsimp only [matColStepFn, Countdown.output, colWriteRem] at h ⊢
      exact ⟨h.1.trans hc.1, h.2.1.trans hc.2.1, h.2.2.1.trans hc.2.2.1, h.2.2.2.trans hc.2.2.2⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem taylorLoop_preserves_len (sddRun : List ℕ × List ℕ → Output) :
    ∀ (k : ℕ) (s : TaylorState),
      let fin := Countdown.run taylorDone (taylorStepFn sddRun) k s
      fin.2.1.2.1.length = s.2.1.2.1.length ∧ fin.2.1.2.2.length = s.2.1.2.2.length := by
  intro k
  induction k with
  | zero => intro s; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro s
    simp only [Countdown.run, taylorDone]
    split_ifs with h0
    · have h := ih (taylorStepFn sddRun s)
      set mcIn : MatColState :=
        ((s.2.2.1.1.2.1.1.1, 0, s.1.2.1, s.1.2.2.1, s.1.2.2.2),
         (s.2.1.1, (List.replicate s.2.1.1.1.length 0, List.replicate s.2.1.1.1.length 0), s.2.1.2),
         s.2.2)
      have hm := matColLoop_preserves_len sddRun s.2.2.1.1.2.1.1.1 mcIn
      dsimp only [taylorStepFn, Countdown.output, matColRem] at h ⊢
      exact ⟨h.1.trans hm.2.2.1, h.2.trans hm.2.2.2⟩
    · exact ⟨rfl, rfl⟩

private theorem sketchNormKeep_sizeOK (m : ℕ) (x : NormIn)
    (hlen : x.2.2.1.length < m) (hCap : SizeOK m x.1.2.2.2.2) :
    SizeOK m (sketchNormKeepFn x).1.2.1 ∧ SizeOK m (sketchNormKeepFn x).1.2.2 := by
  have hCapv := SizeOK.nat_iff.mp hCap
  unfold sketchNormKeepFn; dsimp only
  constructor
  · apply list_sizeOK_of_all_lt (by simp [hlen]); intro w hw
    simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨idx, _, rfl⟩ := hw
    unfold cenRescalePosWord; dsimp only; split_ifs <;> omega
  · apply list_sizeOK_of_all_lt (by simp [hlen]); intro w hw
    simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨idx, _, rfl⟩ := hw
    unfold cenRescaleNegWord; dsimp only; split_ifs <;> omega

private noncomputable def segBound (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) :
    IterationBound (Kernel.call (segStepFn sddRun) (segStepRegion sddRun R_sdd).plan.cost) where
  cap := skCubicP2Env
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + m * m * m * k) s.1.2.1 ∧
      SizeOK (m + 2) s.1.2.2 ∧
      SizeOK m s.2.1.1 ∧ SizeOK m s.2.1.2 ∧
      SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h211, h212⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h122.widen (by omega),
      h211, h212, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hsl, hfl, hyp, hyn, hprep, htape⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem; have hslv := SizeOK.nat_iff.mp hsl
    have hk_lt : s.2.2.1.1.2.1.1.1 < m := SizeOK.nat_iff.mp
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hprep).1).2).1).1).1
    have hd_lt : s.2.2.1.1.2.1.1.2.1 < m := SizeOK.nat_iff.mp
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hprep).1).2).1).1).2).1
    have ht_lt : s.2.2.1.1.1.1.2.2 < m := SizeOK.nat_iff.mp
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hprep).1).1).1).2).2
    have hCap : SizeOK m s.2.2.1.1.2.1.2.2.1 :=
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
        (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hprep).1).2).1).2).2).1
    set tl := Countdown.run taylorDone (taylorStepFn sddRun) s.2.2.1.1.2.1.1.2.1
      ((s.2.2.1.1.2.1.1.2.1, 1, s.1.2.1, s.1.2.2), (s.2.1, s.2.1), s.2.2)
    have htl := taylorLoop_preserves sddRun s.2.2.1.1.2.1.1.2.1
      ((s.2.2.1.1.2.1.1.2.1, 1, s.1.2.1, s.1.2.2), (s.2.1, s.2.1), s.2.2)
    have htl_len := taylorLoop_preserves_len sddRun s.2.2.1.1.2.1.1.2.1
      ((s.2.2.1.1.2.1.1.2.1, 1, s.1.2.1, s.1.2.2), (s.2.1, s.2.1), s.2.2)
    set nmIn : NormIn :=
      ((s.2.2.1.1.1.1.1, s.2.2.1.1.2.1.1.1, s.2.2.1.1.1.2.1, s.2.2.1.1.2.1.2.1, s.2.2.1.1.2.1.2.2.1),
       (tl.2.2.1.2.2.1, tl.2.1.2.1, tl.2.1.2.2))
    have hnm := sketchNormKeep_sizeOK m nmIn (by dsimp only [nmIn]; rw [htl_len.1]; exact (SizeOK.list_iff.mp hyp).1) hCap
    have hdkt : s.2.2.1.1.2.1.1.2.1 * (s.2.2.1.1.2.1.1.1 * s.2.2.1.1.1.1.2.2) ≤ m * m * m := by
      have h1 : s.2.2.1.1.2.1.1.1 * s.2.2.1.1.1.1.2.2 ≤ m * m :=
        Nat.mul_le_mul (le_of_lt hk_lt) (le_of_lt ht_lt)
      calc _ ≤ m * (m * m) := Nat.mul_le_mul (le_of_lt hd_lt) h1
        _ = m * m * m := by ring
    have hbound : m + m * m * m * k + m * m * m = m + m * m * m * (k + 1) := by ring
    unfold segStepFn; dsimp only [Countdown.output, taylorRem]
    have hpt : tl.2.2 = s.2.2 := htl.1
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr (by have := htl.2.1; dsimp only at this; rw [← hbound]; omega),
      SizeOK.nat_iff.mpr (by split_ifs <;> omega),
      hnm.1, hnm.2, ?_, by rw [hpt]; exact htape⟩
    rw [hpt]; unfold sketchNormKeepFn; dsimp only; exact hprep
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hsl, hfl, hyp, hyn, hprep, htape⟩ := hst
    change SizeOK (m + m * m * m * k + 2 * k + 2) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hsl.widen (by omega), hfl.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hyp.widen (by omega), hyn.widen (by omega)⟩,
         SizeOK.pair_iff.mpr ⟨hprep.widen (by omega), htape.widen (by omega)⟩⟩⟩

private instance : Growth segRem := by unfold segRem; infer_instance
private noncomputable def segLoopReg (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) :
    VerifiedRegion (Countdown.output segRem segDone (segStepFn sddRun)) :=
  VerifiedRegion.countdown segRem segDone (segStepFn sddRun)
    (segStepRegion sddRun R_sdd) segProbe (fun _ _ => rfl) (segBound sddRun R_sdd)


/-- Complete pure runner for `sketchRegion`. -/
def sketchRunFn (a C_tS d_tS : ℕ) (sddRun : List ℕ × List ℕ → Output)
    (z : List ℕ × List ℕ) : Output :=
  let prep := sketchPreprocess a C_tS d_tS z.1
  let init := sketchInitYFn (prep, z.2)
  let b := prep.1.1.2.2.2
  let segFin := Countdown.output segRem segDone (segStepFn sddRun)
    ((b, 0, init.1.1), init.1.2, init.2)
  sketchPackFn segFin

/-- Complete compiled `VerifiedRegion` for `sketchRunFn`. -/
noncomputable def sketchFullRegion (a C_tS d_tS : ℕ) (sddRun : List ℕ × List ℕ → Output)
    (R_sdd : VerifiedRegion sddRun) : VerifiedRegion (sketchRunFn a C_tS d_tS sddRun) :=
  ((((sketchPreprocessRegion a C_tS d_tS).first (List ℕ))
      |>.thenDo sketchInitYRegion)
      |>.thenDo (verified_action(fun z : (ℕ × (List ℕ × List ℕ)) × (SketchPreproc × List ℕ) =>
        (((z.2.1.1.1.2.2.2, 0, z.1.1), z.1.2, z.2) : SegState)))
      |>.thenDo (segLoopReg sddRun R_sdd)
      |>.thenDo sketchPackRegion).congr (fun _ => rfl)


/-! ### 8.2 Column, SDD, Taylor, & Segment Accuracy Specs + Tape-Prefix Determinism -/

private theorem colMeanLoop_spec (n k col : ℕ) (piL vPos vNeg : List ℕ) :
    ∀ (rem v mPos mNeg : ℕ), v + rem = n →
      mPos = (∑ u : Fin n, if u.val < v then piL.getD u.val 0 * vPos.getD (u.val * k + col) 0 else 0) →
      mNeg = (∑ u : Fin n, if u.val < v then piL.getD u.val 0 * vNeg.getD (u.val * k + col) 0 else 0) →
      let fin := Countdown.run colMeanDone colMeanStep rem
        ((rem, v, k, col, mPos, mNeg), (piL, vPos, vNeg))
      fin.1.2.2.2.2.1 = ∑ u : Fin n, piL.getD u.val 0 * vPos.getD (u.val * k + col) 0 ∧
      fin.1.2.2.2.2.2 = ∑ u : Fin n, piL.getD u.val 0 * vNeg.getD (u.val * k + col) 0 := by
  intro rem
  induction rem with
  | zero =>
    intro v mPos mNeg hsum hmp hmn
    have hv : v = n := by omega
    subst hv
    simp only [Countdown.run, hmp, hmn]
    constructor <;> (apply Finset.sum_congr rfl; intro u _; simp [u.isLt])
  | succ rem ih =>
    intro v mPos mNeg hsum hmp hmn
    have hvlt : v < n := by omega
    let fv : Fin n := ⟨v, hvlt⟩
    simp only [Countdown.run, colMeanDone, ↓reduceIte, colMeanStep]
    apply ih (v + 1) _ _ (by omega)
    · rw [hmp]
      have hstep : ∀ u : Fin n,
          (if u.val < v + 1 then piL.getD u.val 0 * vPos.getD (u.val * k + col) 0 else 0) =
          (if u.val < v then piL.getD u.val 0 * vPos.getD (u.val * k + col) 0 else 0) +
          (if u = fv then piL.getD v 0 * vPos.getD (v * k + col) 0 else 0) := by
        intro u
        by_cases hu : u = fv
        · subst hu; simp [fv]
        · have hne : u.val ≠ v := fun h => hu (Fin.ext h)
          have hiff : u.val < v + 1 ↔ u.val < v := by omega
          simp [hu, hiff]
      simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [hmn]
      have hstep : ∀ u : Fin n,
          (if u.val < v + 1 then piL.getD u.val 0 * vNeg.getD (u.val * k + col) 0 else 0) =
          (if u.val < v then piL.getD u.val 0 * vNeg.getD (u.val * k + col) 0 else 0) +
          (if u = fv then piL.getD v 0 * vNeg.getD (v * k + col) 0 else 0) := by
        intro u
        by_cases hu : u = fv
        · subst hu; simp [fv]
        · have hne : u.val ≠ v := fun h => hu (Fin.ext h)
          have hiff : u.val < v + 1 ↔ u.val < v := by omega
          simp [hu, hiff]
      simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem accMeanLoop_spec (n : ℕ) (piL accPos accNeg : List ℕ) :
    ∀ (rem v amPos amNeg : ℕ), v + rem = n →
      amPos = (∑ u : Fin n, if u.val < v then piL.getD u.val 0 * accPos.getD u.val 0 else 0) →
      amNeg = (∑ u : Fin n, if u.val < v then piL.getD u.val 0 * accNeg.getD u.val 0 else 0) →
      let fin := Countdown.run accMeanDone accMeanStep rem
        ((rem, v, amPos, amNeg), (piL, accPos, accNeg))
      fin.1.2.2.1 = ∑ u : Fin n, piL.getD u.val 0 * accPos.getD u.val 0 ∧
      fin.1.2.2.2 = ∑ u : Fin n, piL.getD u.val 0 * accNeg.getD u.val 0 := by
  intro rem
  induction rem with
  | zero =>
    intro v amPos amNeg hsum hmp hmn
    have hv : v = n := by omega
    subst hv
    simp only [Countdown.run, hmp, hmn]
    constructor <;> (apply Finset.sum_congr rfl; intro u _; simp [u.isLt])
  | succ rem ih =>
    intro v amPos amNeg hsum hmp hmn
    have hvlt : v < n := by omega
    let fv : Fin n := ⟨v, hvlt⟩
    simp only [Countdown.run, accMeanDone, ↓reduceIte, accMeanStep]
    apply ih (v + 1) _ _ (by omega)
    · rw [hmp]
      have hstep : ∀ u : Fin n,
          (if u.val < v + 1 then piL.getD u.val 0 * accPos.getD u.val 0 else 0) =
          (if u.val < v then piL.getD u.val 0 * accPos.getD u.val 0 else 0) +
          (if u = fv then piL.getD v 0 * accPos.getD v 0 else 0) := by
        intro u
        by_cases hu : u = fv
        · subst hu; simp [fv]
        · have hne : u.val ≠ v := fun h => hu (Fin.ext h)
          have hiff : u.val < v + 1 ↔ u.val < v := by omega
          simp [hu, hiff]
      simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [hmn]
      have hstep : ∀ u : Fin n,
          (if u.val < v + 1 then piL.getD u.val 0 * accNeg.getD u.val 0 else 0) =
          (if u.val < v then piL.getD u.val 0 * accNeg.getD u.val 0 else 0) +
          (if u = fv then piL.getD v 0 * accNeg.getD v 0 else 0) := by
        intro u
        by_cases hu : u = fv
        · subst hu; simp [fv]
        · have hne : u.val ≠ v := fun h => hu (Fin.ext h)
          have hiff : u.val < v + 1 ↔ u.val < v := by omega
          simp [hu, hiff]
      simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact RHS identity and unconditional `≤ 2 * D_π² * yCap` bound for `rhsPosWord`/`rhsNegWord`. -/
theorem rhsTab_spec {n k D_π D_Y yCap : ℕ} (hDπ : 0 < D_π) (hDY : 0 < D_Y)
    (col : Fin k) (piL vPos vNeg : List ℕ) (π : ProbMeasure n)
    (hpi : ∀ v : Fin n, π v = (piL.getD v.val 0 : ℝ) / D_π)
    (hpi_sum : ∑ v : Fin n, piL.getD v.val 0 = D_π)
    (hvCap : ∀ i, vPos.getD i 0 ≤ yCap ∧ vNeg.getD i 0 ≤ yCap) :
    let cm := Countdown.output colMeanRem colMeanDone colMeanStep
      ((n, 0, k, col.val, 0, 0), (piL, vPos, vNeg))
    let rIn : RhsIn := ((n, k, col.val, D_π, cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (piL, vPos, vNeg))
    let rhsPos : Fin n → ℕ := fun v => rhsPosWord rIn v.val
    let rhsNeg : Fin n → ℕ := fun v => rhsNegWord rIn v.val
    let V : Matrix (Fin n) (Fin k) ℝ := fun v j =>
      ((vPos.getD (v.val * k + j.val) 0 : ℝ) - (vNeg.getD (v.val * k + j.val) 0 : ℝ)) / D_Y
    (∀ v : Fin n, rhsPos v ≤ 2 * D_π * D_π * yCap ∧ rhsNeg v ≤ 2 * D_π * D_π * yCap) ∧
    (∀ v : Fin n,
      ((rhsPos v : ℝ) - (rhsNeg v : ℝ)) / ((D_π * D_π * D_Y : ℕ) : ℝ) =
        (piDiag π * (piProj π * V)) v col) := by
  intro cm rIn rhsPos rhsNeg V
  have hDπr : (0 : ℝ) < D_π := Nat.cast_pos.mpr hDπ
  have hDYr : (0 : ℝ) < D_Y := Nat.cast_pos.mpr hDY
  have hcm := colMeanLoop_spec n k col.val piL vPos vNeg n 0 0 0 (by omega) (by simp) (by simp)
  have hmP_le : cm.1.2.2.2.2.1 ≤ D_π * yCap := by
    change (Countdown.run colMeanDone colMeanStep n _).1.2.2.2.2.1 ≤ _
    rw [hcm.1]
    calc ∑ u : Fin n, piL.getD u.val 0 * vPos.getD (u.val * k + col.val) 0
        ≤ ∑ u : Fin n, piL.getD u.val 0 * yCap :=
          Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ (hvCap _).1
      _ = (∑ u : Fin n, piL.getD u.val 0) * yCap := (Finset.sum_mul _ _ _).symm
      _ = D_π * yCap := by rw [hpi_sum]
  have hmN_le : cm.1.2.2.2.2.2 ≤ D_π * yCap := by
    change (Countdown.run colMeanDone colMeanStep n _).1.2.2.2.2.2 ≤ _
    rw [hcm.2]
    calc ∑ u : Fin n, piL.getD u.val 0 * vNeg.getD (u.val * k + col.val) 0
        ≤ ∑ u : Fin n, piL.getD u.val 0 * yCap :=
          Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ (hvCap _).2
      _ = (∑ u : Fin n, piL.getD u.val 0) * yCap := (Finset.sum_mul _ _ _).symm
      _ = D_π * yCap := by rw [hpi_sum]
  have hpi_le : ∀ v : Fin n, piL.getD v.val 0 ≤ D_π := fun v => by
    rw [← hpi_sum]
    exact Finset.single_le_sum (f := fun u : Fin n => piL.getD u.val 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  constructor
  · intro v
    unfold rhsPos rhsNeg rhsPosWord rhsNegWord; dsimp only [rIn]
    have h1 : D_π * vPos.getD (v.val * k + col.val) 0 + cm.1.2.2.2.2.2 ≤ 2 * D_π * yCap := by
      have := (hvCap (v.val * k + col.val)).1
      have : D_π * vPos.getD (v.val * k + col.val) 0 ≤ D_π * yCap := Nat.mul_le_mul_left _ this
      linarith
    have h2 : D_π * vNeg.getD (v.val * k + col.val) 0 + cm.1.2.2.2.2.1 ≤ 2 * D_π * yCap := by
      have := (hvCap (v.val * k + col.val)).2
      have : D_π * vNeg.getD (v.val * k + col.val) 0 ≤ D_π * yCap := Nat.mul_le_mul_left _ this
      linarith
    have h3 : piL.getD v.val 0 ≤ D_π := hpi_le v
    constructor
    · calc piL.getD v.val 0 * _ ≤ D_π * (2 * D_π * yCap) :=
            Nat.mul_le_mul h3 (Nat.sub_le_of_le_add (by omega))
        _ = 2 * D_π * D_π * yCap := by ring
    · calc piL.getD v.val 0 * _ ≤ D_π * (2 * D_π * yCap) :=
            Nat.mul_le_mul h3 (Nat.sub_le_of_le_add (by omega))
        _ = 2 * D_π * D_π * yCap := by ring
  · intro v
    unfold rhsPos rhsNeg rhsPosWord rhsNegWord; dsimp only [rIn]
    set rawP := D_π * vPos.getD (v.val * k + col.val) 0 + cm.1.2.2.2.2.2
    set rawN := D_π * vNeg.getD (v.val * k + col.val) 0 + cm.1.2.2.2.2.1
    set c := if rawP ≤ rawN then rawP else rawN
    have hsub : ((piL.getD v.val 0 * (rawP - c) : ℕ) : ℝ) - ((piL.getD v.val 0 * (rawN - c) : ℕ) : ℝ) =
        (piL.getD v.val 0 : ℝ) * ((rawP : ℝ) - (rawN : ℝ)) := by
      push_cast; rw [← mul_sub]; congr 1
      dsimp only [c]; split_ifs with h
      · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub h]; ring
      · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub (by omega)]; ring
    rw [hsub]
    have hdiag : (piDiag π * (piProj π * V)) v col = π v * (piProj π * V) v col := by
      simp [piDiag, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hdiag, hpi v]
    have hproj : (piProj π * V) v col = V v col - ∑ u : Fin n, π u * V u col := by
      rw [piProj, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
      congr 1
    rw [hproj]; dsimp only [V]
    have hmp : (cm.1.2.2.2.2.1 : ℝ) =
        ∑ u : Fin n, (piL.getD u.val 0 : ℝ) * (vPos.getD (u.val * k + col.val) 0 : ℝ) := by
      exact_mod_cast hcm.1
    have hmn : (cm.1.2.2.2.2.2 : ℝ) =
        ∑ u : Fin n, (piL.getD u.val 0 : ℝ) * (vNeg.getD (u.val * k + col.val) 0 : ℝ) := by
      exact_mod_cast hcm.2
    have hsum : ∑ u : Fin n, π u *
        (((vPos.getD (u.val * k + col.val) 0 : ℝ) - (vNeg.getD (u.val * k + col.val) 0 : ℝ)) / D_Y) =
        ((cm.1.2.2.2.2.1 : ℝ) - (cm.1.2.2.2.2.2 : ℝ)) / ((D_π : ℝ) * (D_Y : ℝ)) := by
      rw [hmp, hmn, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro u _
      rw [hpi u]; field_simp [ne_of_gt hDπr, ne_of_gt hDYr]
    rw [hsum]
    dsimp only [rawP, rawN]; push_cast
    field_simp [ne_of_gt hDπr, ne_of_gt hDYr]; ring

/-- Unconditional validity + scale bounds for every SDD subproblem emitted inside `sketchRegion`. -/
theorem sketchSDDInstance_uncond_valid (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (s : Fin S.t) (rhsPos rhsNeg : Fin S.n → ℕ)
    (hrhs : ∀ v : Fin S.n, rhsPos v ≤ 2 * S.D_π * S.D_π * (mkSketchParams a S).yCap ∧
      rhsNeg v ≤ 2 * S.D_π * S.D_π * (mkSketchParams a S).yCap) :
    let P := mkSketchParams a S
    let sddIt := 2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2
    let I := sketchSDDInstance S s P.D_Y P.D_Y sddIt rhsPos rhsNeg
    let R_sdd_max := sketchSDDRBound S.n S.m S.D_π S.sddDM
      (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
      (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
      (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d)
      S.xMaxNum S.dMaxNum P.D_Y P.yCap sddIt
    I.Valid ∧
    I.R ≤ R_sdd_max ∧
    2 * P.N_sdd + S.R + 2 ≤ I.R ∧
    C_tS * ((I.n + I.m + 1) * (I.iters + 1)) * (Nat.clog 2 I.R + 1) ^ d_tS ≤
      C_tS * ((S.n + S.m + 1) * (sddIt + 1)) * (Nat.clog 2 R_sdd_max + 1) ^ d_tS := by
  intro P sddIt I R_sdd_max
  have hn2 : 2 ≤ S.n := hV.n_ge2
  have hb_pos : 0 < P.b := by dsimp [P, mkSketchParams, SketchInstance.numSegs]; omega
  have hDζ_ge4 : 4 ≤ S.D_ζ := hV.D_ζ_ge4
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have : 1 ≤ S.D_ζ ^ 2 := by nlinarith
    have : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith
  have hDseg_pos : 0 < P.D_seg_inv := by
    dsimp [P, mkSketchParams]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) (by omega)) (by omega)
  have hDY_ge2 : 2 * P.N_sdd + S.R + 2 ≤ P.D_Y := le_max_right _ _
  have hDY_pos : 1 ≤ P.D_Y := by omega
  have hbMax_le : I.bMaxNum ≤ 2 * S.D_π * S.D_π * P.yCap := by
    unfold SDDInstance.bMaxNum
    refine Finset.sup_le fun v _ => max_le (hrhs v).1 (hrhs v).2
  have hreq_le : I.sddReqIters ≤ sddIt := by
    unfold SDDInstance.sddReqIters
    have harg : 2 * I.n * (I.bMaxNum + 1) * I.D_M * I.D_acc + 2 ≤
        2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2 := by
      dsimp only [I, sketchSDDInstance]
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right hbMax_le 1)))) 2
    have hcl := Nat.clog_mono_right 2 harg
    dsimp only [sddIt]; omega
  have hIval : I.Valid := sketchSDDInstance_valid S hV s hDY_pos hDY_pos rhsPos rhsNeg hreq_le
  have hgMax_le : I.gMaxNum ≤
      S.D_π * (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d) +
      S.dMaxNum * (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x) := by
    unfold SDDInstance.gMaxNum
    refine Finset.sup_le fun v _ => ?_
    dsimp only [I, sketchSDDInstance, SketchInstance.sddGNum]
    have hpi_le : S.piNum v ≤ S.D_π := by
      rw [← hV.piNum_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have hd_le : S.dNum s v ≤ S.dMaxNum :=
      (Finset.le_sup (f := fun v' => S.dNum s v') (Finset.mem_univ v)).trans
        (Finset.le_sup (f := fun s' => Finset.univ.sup fun v' => S.dNum s' v') (Finset.mem_univ s))
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hpi_le) (Nat.mul_le_mul_right _ hd_le)
  have hwMax_le : I.wMaxNum ≤
      S.xMaxNum * (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d) := by
    unfold SDDInstance.wMaxNum
    refine Finset.sup_le fun e _ => ?_
    dsimp only [I, sketchSDDInstance, SketchInstance.sddWNum]
    have hx_le : S.xNum s e ≤ S.xMaxNum :=
      (Finset.le_sup (f := fun e' => S.xNum s e') (Finset.mem_univ e)).trans
        (Finset.le_sup (f := fun s' => Finset.univ.sup fun e' => S.xNum s' e') (Finset.mem_univ s))
    exact Nat.mul_le_mul_right _ hx_le
  have hR_le : I.R ≤ R_sdd_max := by
    dsimp only [R_sdd_max]
    unfold SDDInstance.R sketchSDDRBound
    dsimp only
    have hIn : I.n = S.n := rfl
    have hIm : I.m = S.m := rfl
    have hIDM : I.D_M = S.sddDM := rfl
    have hIDb : I.D_b = S.D_π * S.D_π * P.D_Y := rfl
    have hIDa : I.D_acc = P.D_Y := rfl
    have hIit : I.iters = sddIt := rfl
    rw [hIn, hIm, hIDM, hIDb, hIDa, hIit]
    omega
  have hR_ge : 2 * P.N_sdd + S.R + 2 ≤ I.R := by
    unfold SDDInstance.R; dsimp only [I, sketchSDDInstance]; omega
  refine ⟨hIval, hR_le, hR_ge, ?_⟩
  have hcl : Nat.clog 2 I.R + 1 ≤ Nat.clog 2 R_sdd_max + 1 :=
    Nat.add_le_add_right (Nat.clog_mono_right 2 hR_le) 1
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcl d_tS)

-- Helper: `accAddLoopReg` exact specification when `accCap` is non-binding.
private theorem accAddLoop_spec {n D_out D_Y accCap : ℕ} (hDo : 0 < D_out) (hDY : 0 < D_Y)
    (zPairs : List (ℕ × ℕ)) :
    ∀ (rem v : ℕ) (accPos accNeg : List ℕ),
      v + rem = n → accPos.length = n → accNeg.length = n →
      let zGrid : Fin n → ℝ := fun u =>
        let pr := zPairs.getD u.val (0, 0)
        let c0 := if pr.1 ≤ pr.2 then pr.1 else pr.2
        ((((pr.1 - c0) * D_Y) / D_out : ℕ) : ℝ) / D_Y -
        ((((pr.2 - c0) * D_Y) / D_out : ℕ) : ℝ) / D_Y
      (∀ u : Fin n, v ≤ u.val →
        |((accPos.getD u.val 0 : ℝ) - (accNeg.getD u.val 0 : ℝ)) / D_Y + zGrid u| * D_Y ≤ accCap) →
      let fin := Countdown.run accAddDone accAddStep rem
        ((rem, v, D_out, D_Y, accCap), (accPos, accNeg), zPairs)
      fin.2.1.1.length = n ∧ fin.2.1.2.length = n ∧
      (∀ u : Fin n, u.val < v →
        fin.2.1.1.getD u.val 0 = accPos.getD u.val 0 ∧
        fin.2.1.2.getD u.val 0 = accNeg.getD u.val 0) ∧
      (∀ u : Fin n, v ≤ u.val →
        ((fin.2.1.1.getD u.val 0 : ℝ) - (fin.2.1.2.getD u.val 0 : ℝ)) / D_Y =
          ((accPos.getD u.val 0 : ℝ) - (accNeg.getD u.val 0 : ℝ)) / D_Y + zGrid u) := by
  intro rem
  have hDYr : (0 : ℝ) < D_Y := Nat.cast_pos.mpr hDY
  induction rem with
  | zero =>
    intro v accPos accNeg hsum hlp hln _ _
    have hv : v = n := by omega
    subst hv
    exact ⟨hlp, hln, fun _ _ => ⟨rfl, rfl⟩, fun u hu => by have := u.isLt; omega⟩
  | succ rem ih =>
    intro v accPos accNeg hsum hlp hln zGrid hcap
    have hvlt : v < n := by omega
    let fv : Fin n := ⟨v, hvlt⟩
    simp only [Countdown.run, accAddDone, ↓reduceIte, accAddStep, Nat.add_sub_cancel]
    set pr := zPairs.getD v (0, 0)
    set c0 := if pr.1 ≤ pr.2 then pr.1 else pr.2
    set zP := ((pr.1 - c0) * D_Y) / D_out
    set zN := ((pr.2 - c0) * D_Y) / D_out
    set sP := accPos.getD v 0 + zP
    set sN := accNeg.getD v 0 + zN
    set c1 := if sP ≤ sN then sP else sN
    have hnb_v : sP - c1 ≤ accCap ∧ sN - c1 ≤ accCap := by
      have hc := hcap fv le_rfl
      have hreal : ((accPos.getD v 0 : ℝ) - (accNeg.getD v 0 : ℝ)) / D_Y +
          (((zP : ℝ) / D_Y) - ((zN : ℝ) / D_Y)) = ((sP : ℝ) - (sN : ℝ)) / D_Y := by
        dsimp only [sP, sN]; push_cast; ring
      rw [hreal, abs_div, abs_of_pos hDYr, div_mul_cancel₀ _ (ne_of_gt hDYr)] at hc
      dsimp only [c1]
      split_ifs with h
      · rw [Nat.sub_self]; constructor
        · exact Nat.zero_le _
        · have : ((sN - sP : ℕ) : ℝ) ≤ (accCap : ℝ) := by
            rw [Nat.cast_sub h]; linarith [(abs_le.mp hc).1]
          exact_mod_cast this
      · rw [Nat.sub_self]; constructor
        · have : ((sP - sN : ℕ) : ℝ) ≤ (accCap : ℝ) := by
            rw [Nat.cast_sub (by omega)]; linarith [(abs_le.mp hc).2]
          exact_mod_cast this
        · exact Nat.zero_le _
    have hvalP : (if accCap ≤ sP - c1 then accCap else sP - c1) = sP - c1 := by
      split_ifs <;> omega
    have hvalN : (if accCap ≤ sN - c1 then accCap else sN - c1) = sN - c1 := by
      split_ifs <;> omega
    have hstep_ih := ih (v + 1) (accPos.set v (if accCap ≤ sP - c1 then accCap else sP - c1))
      (accNeg.set v (if accCap ≤ sN - c1 then accCap else sN - c1))
      (by omega) (by simp [hlp]) (by simp [hln]) (fun u hu => by
        have hne : v ≠ u.val := by omega
        rw [List.getD_eq_getElem?_getD (l := accPos.set _ _), List.getElem?_set_ne hne,
          ← List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD (l := accNeg.set _ _), List.getElem?_set_ne hne,
          ← List.getD_eq_getElem?_getD]
        exact hcap u (by omega))
    refine ⟨hstep_ih.1, hstep_ih.2.1, ?_, ?_⟩
    · intro u hu
      have hne : v ≠ u.val := by omega
      have h1 := hstep_ih.2.2.1 u (by omega)
      rw [h1.1, h1.2,
        List.getD_eq_getElem?_getD (l := accPos.set _ _), List.getElem?_set_ne hne,
        ← List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD (l := accNeg.set _ _), List.getElem?_set_ne hne,
        ← List.getD_eq_getElem?_getD]
      exact ⟨rfl, rfl⟩
    · intro u hu
      by_cases huv : u.val = v
      · have h1 := hstep_ih.2.2.1 u (by omega)
        rw [h1.1, h1.2, huv,
          List.getD_eq_getElem _ _ (by simp [hlp, hvlt]), List.getElem_set_self,
          List.getD_eq_getElem _ _ (by simp [hln, hvlt]), List.getElem_set_self,
          hvalP, hvalN]
        have hsub : (((sP - c1 : ℕ) : ℝ) - ((sN - c1 : ℕ) : ℝ)) = (sP : ℝ) - (sN : ℝ) := by
          dsimp only [c1]; split_ifs with h
          · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub h]; ring
          · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub (by omega)]; ring
        have hz : zGrid u = (zP : ℝ) / D_Y - (zN : ℝ) / D_Y := by
          dsimp only [zGrid, zP, zN, c0, pr]; rw [huv]
        rw [hsub, hz]; dsimp only [sP, sN]; push_cast; ring
      · have h1 := hstep_ih.2.2.2 u (by omega)
        have hne : v ≠ u.val := Ne.symm huv
        rw [h1,
          List.getD_eq_getElem?_getD (l := accPos.set _ _), List.getElem?_set_ne hne,
          ← List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD (l := accNeg.set _ _), List.getElem?_set_ne hne,
          ← List.getD_eq_getElem?_getD]

-- Helper: entrywise rounding error of `zGrid` vs `readNumber D_out (zPairs.getD v (0, 0))` is `≤ 1 / D_Y`.
private theorem zGrid_err_le {D_out D_Y : ℕ} (hDo : 0 < D_out) (hDY : 0 < D_Y) (pr : ℕ × ℕ) :
    let c0 := if pr.1 ≤ pr.2 then pr.1 else pr.2
    let zG : ℝ := ((((pr.1 - c0) * D_Y) / D_out : ℕ) : ℝ) / D_Y -
                  ((((pr.2 - c0) * D_Y) / D_out : ℕ) : ℝ) / D_Y
    |zG - readNumber D_out pr| ≤ 1 / (D_Y : ℝ) := by
  intro c0 zG
  have hDor : (0 : ℝ) < D_out := Nat.cast_pos.mpr hDo
  have hDYr : (0 : ℝ) < D_Y := Nat.cast_pos.mpr hDY
  have hread : readNumber D_out pr =
      ((((pr.1 - c0) * D_Y : ℕ) : ℝ) / (D_out : ℝ) -
       (((pr.2 - c0) * D_Y : ℕ) : ℝ) / (D_out : ℝ)) / (D_Y : ℝ) := by
    unfold readNumber; dsimp only [c0]
    split_ifs with h
    · simp only [Nat.sub_self, Nat.zero_mul, Nat.cast_zero, zero_div, zero_sub]
      rw [Nat.cast_mul, Nat.cast_sub h]; field_simp [ne_of_gt hDor, ne_of_gt hDYr]; ring
    · simp only [Nat.sub_self, Nat.zero_mul, Nat.cast_zero, zero_div, sub_zero]
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; field_simp [ne_of_gt hDor, ne_of_gt hDYr]
  rw [hread]; dsimp only [zG]
  rw [← sub_div, ← sub_div, abs_div, abs_of_pos hDYr]
  apply div_le_div_of_nonneg_right _ (le_of_lt hDYr)
  have hP := nat_div_real_err (a := (pr.1 - c0) * D_Y) hDo
  have hN := nat_div_real_err (a := (pr.2 - c0) * D_Y) hDo
  by_cases h : pr.1 ≤ pr.2
  · simp only [c0, h, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.zero_div,
      Nat.cast_zero, zero_div, zero_sub] at hP hN ⊢
    rw [abs_le]; constructor <;> linarith only [hN.1, hN.2]
  · simp only [c0, h, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.zero_div,
      Nat.cast_zero, zero_div, sub_zero] at hP hN ⊢
    rw [abs_le]; constructor <;> linarith only [hP.1, hP.2]

-- Helper: `colWriteLoopReg` exact specification when `yCap` is non-binding.
private theorem colWriteLoop_spec {n k D_π D_Y ηNum den yCap : ℕ}
    (hk : 0 < k) (hDπ : 0 < D_π) (hDY : 0 < D_Y) (hden : 0 < den)
    (col : Fin k) (amPos amNeg : ℕ) (accPos accNeg : List ℕ) :
    ∀ (rem v : ℕ) (vnPos vnNeg sPos sNeg : List ℕ),
      v + rem = n →
      vnPos.length = n * k → vnNeg.length = n * k →
      sPos.length = n * k → sNeg.length = n * k →
      let vTarget : Fin n → ℝ := fun u =>
        let rawP := D_π * accPos.getD u.val 0 + amNeg
        let rawN := D_π * accNeg.getD u.val 0 + amPos
        let c := if rawP ≤ rawN then rawP else rawN
        ((((rawP - c) * ηNum) / den : ℕ) : ℝ) / D_Y -
        ((((rawN - c) * ηNum) / den : ℕ) : ℝ) / D_Y
      (∀ u : Fin n, v ≤ u.val →
        |vTarget u| * D_Y ≤ yCap ∧
        |((sPos.getD (u.val * k + col.val) 0 : ℝ) - (sNeg.getD (u.val * k + col.val) 0 : ℝ)) / D_Y +
          vTarget u| * D_Y ≤ yCap) →
      let fin := Countdown.run colWriteDone colWriteStep rem
        (((rem, v, k, col.val), (D_π, amPos, amNeg, ηNum, den, yCap)),
         ((accPos, accNeg), (vnPos, vnNeg), (sPos, sNeg)))
      (∀ (u : Fin n) (j : Fin k), j ≠ col →
        fin.2.2.1.1.getD (u.val * k + j.val) 0 = vnPos.getD (u.val * k + j.val) 0 ∧
        fin.2.2.1.2.getD (u.val * k + j.val) 0 = vnNeg.getD (u.val * k + j.val) 0 ∧
        fin.2.2.2.1.getD (u.val * k + j.val) 0 = sPos.getD (u.val * k + j.val) 0 ∧
        fin.2.2.2.2.getD (u.val * k + j.val) 0 = sNeg.getD (u.val * k + j.val) 0) ∧
      (∀ u : Fin n, u.val < v →
        fin.2.2.1.1.getD (u.val * k + col.val) 0 = vnPos.getD (u.val * k + col.val) 0 ∧
        fin.2.2.1.2.getD (u.val * k + col.val) 0 = vnNeg.getD (u.val * k + col.val) 0 ∧
        fin.2.2.2.1.getD (u.val * k + col.val) 0 = sPos.getD (u.val * k + col.val) 0 ∧
        fin.2.2.2.2.getD (u.val * k + col.val) 0 = sNeg.getD (u.val * k + col.val) 0) ∧
      (∀ u : Fin n, v ≤ u.val →
        ((fin.2.2.1.1.getD (u.val * k + col.val) 0 : ℝ) -
         (fin.2.2.1.2.getD (u.val * k + col.val) 0 : ℝ)) / D_Y = vTarget u ∧
        ((fin.2.2.2.1.getD (u.val * k + col.val) 0 : ℝ) -
         (fin.2.2.2.2.getD (u.val * k + col.val) 0 : ℝ)) / D_Y =
          ((sPos.getD (u.val * k + col.val) 0 : ℝ) -
           (sNeg.getD (u.val * k + col.val) 0 : ℝ)) / D_Y + vTarget u) := by
  intro rem
  have hDYr : (0 : ℝ) < D_Y := Nat.cast_pos.mpr hDY
  induction rem with
  | zero =>
    intro v vnPos vnNeg sPos sNeg hsum _ _ _ _ _ _
    have hv : v = n := by omega
    subst hv
    exact ⟨fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
      fun u hu => by have := u.isLt; omega⟩
  | succ rem ih =>
    intro v vnPos vnNeg sPos sNeg hsum hlvp hlvn hlsp hlsn vTarget hcap
    have hvlt : v < n := by omega
    let fv : Fin n := ⟨v, hvlt⟩
    have hidx_lt : v * k + col.val < n * k := by
      calc v * k + col.val < v * k + k := Nat.add_lt_add_left col.isLt _
        _ = (v + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right k hvlt
    simp only [Countdown.run, colWriteDone, ↓reduceIte, colWriteStep, Nat.add_sub_cancel]
    set idx := v * k + col.val
    set rawP := D_π * accPos.getD v 0 + amNeg
    set rawN := D_π * accNeg.getD v 0 + amPos
    set c := if rawP ≤ rawN then rawP else rawN
    set vP0 := ((rawP - c) * ηNum) / den
    set vN0 := ((rawN - c) * ηNum) / den
    have hcap_v := hcap fv le_rfl
    have hv_nb : vP0 ≤ yCap ∧ vN0 ≤ yCap := by
      have hv1 := hcap_v.1
      have hv_eq : vTarget fv = ((vP0 : ℝ) - (vN0 : ℝ)) / D_Y := by
        dsimp only [vTarget, fv, vP0, vN0, c, rawP, rawN]; rw [sub_div]
      rw [hv_eq, abs_div, abs_of_pos hDYr, div_mul_cancel₀ _ (ne_of_gt hDYr)] at hv1
      dsimp only [vP0, vN0, c] at hv1 ⊢
      split_ifs at hv1 ⊢ with h
      · simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_div, Nat.cast_zero, zero_sub, abs_neg] at hv1 ⊢
        refine ⟨Nat.zero_le _, ?_⟩
        rw [abs_of_nonneg (Nat.cast_nonneg _)] at hv1; exact_mod_cast hv1
      · simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_div, Nat.cast_zero, sub_zero] at hv1 ⊢
        refine ⟨?_, Nat.zero_le _⟩
        rw [abs_of_nonneg (Nat.cast_nonneg _)] at hv1; exact_mod_cast hv1
    have hvP_eq : (if yCap ≤ vP0 then yCap else vP0) = vP0 := by split_ifs <;> omega
    have hvN_eq : (if yCap ≤ vN0 then yCap else vN0) = vN0 := by split_ifs <;> omega
    set sumP := sPos.getD idx 0 + (if yCap ≤ vP0 then yCap else vP0)
    set sumN := sNeg.getD idx 0 + (if yCap ≤ vN0 then yCap else vN0)
    set cs := if sumP ≤ sumN then sumP else sumN
    have hs_nb : sumP - cs ≤ yCap ∧ sumN - cs ≤ yCap := by
      have hs1 := hcap_v.2
      have heq : ((sPos.getD idx 0 : ℝ) - (sNeg.getD idx 0 : ℝ)) / D_Y +
          (((vP0 : ℝ) / D_Y) - ((vN0 : ℝ) / D_Y)) = ((sumP : ℝ) - (sumN : ℝ)) / D_Y := by
        dsimp only [sumP, sumN]; rw [hvP_eq, hvN_eq]; push_cast; ring
      rw [heq, abs_div, abs_of_pos hDYr, div_mul_cancel₀ _ (ne_of_gt hDYr)] at hs1
      dsimp only [cs]; split_ifs with h
      · rw [Nat.sub_self]; refine ⟨Nat.zero_le _, ?_⟩
        have : ((sumN - sumP : ℕ) : ℝ) ≤ yCap := by rw [Nat.cast_sub h]; linarith [(abs_le.mp hs1).1]
        exact_mod_cast this
      · rw [Nat.sub_self]; refine ⟨?_, Nat.zero_le _⟩
        have : ((sumP - sumN : ℕ) : ℝ) ≤ yCap := by rw [Nat.cast_sub (by omega)]; linarith [(abs_le.mp hs1).2]
        exact_mod_cast this
    have hsP_eq : (if yCap ≤ sumP - cs then yCap else sumP - cs) = sumP - cs := by split_ifs <;> omega
    have hsN_eq : (if yCap ≤ sumN - cs then yCap else sumN - cs) = sumN - cs := by split_ifs <;> omega
    have hih := ih (v + 1)
      (vnPos.set idx (if yCap ≤ vP0 then yCap else vP0))
      (vnNeg.set idx (if yCap ≤ vN0 then yCap else vN0))
      (sPos.set idx (if yCap ≤ sumP - cs then yCap else sumP - cs))
      (sNeg.set idx (if yCap ≤ sumN - cs then yCap else sumN - cs))
      (by omega) (by simp [hlvp]) (by simp [hlvn]) (by simp [hlsp]) (by simp [hlsn]) (fun u hu => by
        have hne : u.val * k + col.val ≠ idx := by
          intro h; have := congrArg (· / k) h
          rw [Nat.mul_comm u.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt col.isLt, Nat.add_zero] at this
          dsimp only [idx] at this
          rw [Nat.mul_comm v k, Nat.mul_add_div hk, Nat.div_eq_of_lt col.isLt, Nat.add_zero] at this; omega
        rw [List.getD_eq_getElem?_getD (l := sPos.set _ _), List.getElem?_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD (l := sNeg.set _ _), List.getElem?_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem?_getD]
        exact hcap u (by omega))
    refine ⟨?_, ?_, ?_⟩
    · intro u j hj
      have hne : u.val * k + j.val ≠ idx := by
        intro h; apply hj; apply Fin.ext
        have := congrArg (· % k) h
        rw [Nat.mul_comm u.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this
        dsimp only [idx] at this
        rwa [Nat.mul_comm v k, Nat.mul_add_mod, Nat.mod_eq_of_lt col.isLt] at this
      have h1 := hih.1 u j hj
      rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
        List.getD_eq_getElem?_getD (l := vnPos.set _ _), List.getElem?_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD (l := vnNeg.set _ _), List.getElem?_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD (l := sPos.set _ _), List.getElem?_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD (l := sNeg.set _ _), List.getElem?_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem?_getD]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro u hu
      have hne : u.val * k + col.val ≠ idx := by
        intro h; have := congrArg (· / k) h
        rw [Nat.mul_comm u.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt col.isLt, Nat.add_zero] at this
        dsimp only [idx] at this
        rw [Nat.mul_comm v k, Nat.mul_add_div hk, Nat.div_eq_of_lt col.isLt, Nat.add_zero] at this; omega
      have h1 := hih.2.1 u (by omega)
      rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
        List.getD_eq_getElem?_getD (l := vnPos.set _ _), List.getElem?_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD (l := vnNeg.set _ _), List.getElem?_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD (l := sPos.set _ _), List.getElem?_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD (l := sNeg.set _ _), List.getElem?_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem?_getD]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro u hu
      by_cases huv : u.val = v
      · have h1 := hih.2.1 u (by omega)
        have hidx_u : u.val * k + col.val = idx := by rw [huv]
        rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hidx_u,
          List.getD_eq_getElem _ _ (by simp [hlvp, hidx_lt]), List.getElem_set_self,
          List.getD_eq_getElem _ _ (by simp [hlvn, hidx_lt]), List.getElem_set_self,
          List.getD_eq_getElem _ _ (by simp [hlsp, hidx_lt]), List.getElem_set_self,
          List.getD_eq_getElem _ _ (by simp [hlsn, hidx_lt]), List.getElem_set_self,
          hvP_eq, hvN_eq, hsP_eq, hsN_eq]
        have hvt : vTarget u = (vP0 : ℝ) / D_Y - (vN0 : ℝ) / D_Y := by
          dsimp only [vTarget, vP0, vN0, c, rawP, rawN]; rw [huv]
        constructor
        · rw [hvt]; ring
        · have hsub : (((sumP - cs : ℕ) : ℝ) - ((sumN - cs : ℕ) : ℝ)) = (sumP : ℝ) - (sumN : ℝ) := by
            dsimp only [cs]; split_ifs with h
            · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub h]; ring
            · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub (by omega)]; ring
          rw [hsub, hvt]; dsimp only [sumP, sumN]; rw [hvP_eq, hvN_eq]
          push_cast; ring
      · have hne : u.val * k + col.val ≠ idx := by
          intro h; apply huv; have := congrArg (· / k) h
          rw [Nat.mul_comm u.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt col.isLt, Nat.add_zero] at this
          dsimp only [idx] at this
          rwa [Nat.mul_comm v k, Nat.mul_add_div hk, Nat.div_eq_of_lt col.isLt, Nat.add_zero] at this
        have h1 := hih.2.2 u (by omega)
        rw [h1.1, h1.2,
          List.getD_eq_getElem?_getD (l := sPos.set _ _), List.getElem?_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD (l := sNeg.set _ _), List.getElem?_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem?_getD]
        exact ⟨rfl, rfl⟩

-- Helper: `‖M⁻¹ (Π u)‖_Π ≤ ‖u‖_Π` for `M = Π + regLaplacian` via Cauchy-Schwarz!
private theorem piNorm_inv_regLaplacian_le {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v)
    (u : Fin n → ℝ) :
    let M := piDiag π + regLaplacian G σ ε₀ κ x d
    let z := M⁻¹ *ᵥ (piDiag π *ᵥ u)
    ∑ v : Fin n, π v * (z v) ^ 2 ≤ ∑ v : Fin n, π v * (u v) ^ 2 := by
  intro M z
  have hMpd := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx hd
  have hMz : M *ᵥ z = piDiag π *ᵥ u := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.PosDef.isUnit hMpd)
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have hle : ∑ v : Fin n, π v * (z v) ^ 2 ≤ z ⬝ᵥ (piDiag π *ᵥ u) := by
    have h1 := piNormSq_le_energySq_regLaplacian G π hσ hε₀ hκ hx hd z
    unfold energySq at h1
    rwa [hMz] at h1
  have hdot : z ⬝ᵥ (piDiag π *ᵥ u) = ∑ v : Fin n, (Real.sqrt (π v) * z v) * (Real.sqrt (π v) * u v) := by
    simp only [dotProduct, piDiag, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl; intro v _
    have hs : Real.sqrt (π v) * Real.sqrt (π v) = π v := Real.mul_self_sqrt (le_of_lt (π.pos v))
    calc z v * (π v * u v) = (Real.sqrt (π v) * Real.sqrt (π v)) * z v * u v := by rw [hs]; ring
      _ = (Real.sqrt (π v) * z v) * (Real.sqrt (π v) * u v) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun v => Real.sqrt (π v) * z v) (fun v => Real.sqrt (π v) * u v)
  have hsqz : ∑ v : Fin n, (Real.sqrt (π v) * z v) ^ 2 = ∑ v : Fin n, π v * (z v) ^ 2 := by
    apply Finset.sum_congr rfl; intro v _; rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]
  have hsqu : ∑ v : Fin n, (Real.sqrt (π v) * u v) ^ 2 = ∑ v : Fin n, π v * (u v) ^ 2 := by
    apply Finset.sum_congr rfl; intro v _; rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]
  rw [hsqz, hsqu, ← hdot] at hcs
  have hnn : 0 ≤ ∑ v : Fin n, π v * (z v) ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
  have hsq_le : (∑ v : Fin n, π v * (z v) ^ 2) ^ 2 ≤
      (∑ v : Fin n, π v * (z v) ^ 2) * (∑ v : Fin n, π v * (u v) ^ 2) :=
    (sq_le_sq' (by linarith) hle).trans hcs
  by_cases hz0 : ∑ v : Fin n, π v * (z v) ^ 2 = 0
  · rw [hz0]; exact Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)
  · have hpos : 0 < ∑ v : Fin n, π v * (z v) ^ 2 := lt_of_le_of_ne hnn (Ne.symm hz0)
    nlinarith

-- Helper: entry bound from Π-norm `∑ v, π v * (w v)² ≤ B² → |w v| ≤ B * D_π`.
private theorem abs_le_of_piNormSq_le {n D_π : ℕ} (hDπ : 0 < D_π) (π : ProbMeasure n)
    (hpi_lb : ∀ v : Fin n, (1 : ℝ) / D_π ≤ π v)
    (w : Fin n → ℝ) {B : ℝ} (hB : 0 ≤ B) (hsq : ∑ v : Fin n, π v * (w v) ^ 2 ≤ B ^ 2)
    (v : Fin n) : |w v| ≤ B * (D_π : ℝ) := by
  have hDπr : (0 : ℝ) < D_π := Nat.cast_pos.mpr hDπ
  have hDπ1 : (1 : ℝ) ≤ D_π := by exact_mod_cast hDπ
  have hv_sq : π v * (w v) ^ 2 ≤ B ^ 2 :=
    (Finset.single_le_sum (fun u _ => mul_nonneg (le_of_lt (π.pos u)) (sq_nonneg _)) (Finset.mem_univ v)).trans hsq
  have hw_sq : (w v) ^ 2 ≤ (B * (D_π : ℝ)) ^ 2 := by
    have h1 : 1 ≤ π v * D_π := (div_le_iff₀ hDπr).mp (hpi_lb v)
    have h2 : (w v) ^ 2 ≤ π v * (w v) ^ 2 * D_π := by nlinarith [sq_nonneg (w v)]
    have hDsq : (D_π : ℝ) ≤ (D_π : ℝ) ^ 2 := by nlinarith only [hDπ1]
    have h3 : B ^ 2 * D_π ≤ B ^ 2 * (D_π : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hDsq (sq_nonneg B)
    rw [mul_pow]; nlinarith
  have hrt := Real.sqrt_le_sqrt hw_sq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt

-- Helper: `sddColLoop` exact accuracy when every SDD call `s < t` succeeds.
private theorem sddColLoop_spec (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep)
    (sddRun : List ℕ × List ℕ → Output) (xs : List ℕ)
    (rhsPos rhsNeg : Fin S.n → ℕ) (rpL rnL : List ℕ)
    (hrp : ∀ v : Fin S.n, rpL.getD v.val 0 = rhsPos v)
    (hrn : ∀ v : Fin S.n, rnL.getD v.val 0 = rhsNeg v)
    (u_col : Fin S.n → ℝ)
    (hu_eq : ∀ v : Fin S.n, ((rhsPos v : ℝ) - (rhsNeg v : ℝ)) / ((S.D_π * S.D_π * (mkSketchParams a S).D_Y : ℕ) : ℝ) =
      S.probMeasure hV v * u_col v)
    (hu_norm : ∑ v : Fin S.n, S.probMeasure hV v * (u_col v) ^ 2 ≤ 16)
    (slice0 : ℕ)
    (hSDD_ok : ∀ s : Fin S.t,
      let P := mkSketchParams a S
      let sddIt := prep.1.2.2.2.1
      let I := sketchSDDInstance S s P.D_Y P.D_Y sddIt rhsPos rhsNeg
      let sl := sliceBitOffset ((P.k_JL * S.n + (slice0 + s.val) * prep.1.2.2.2.2.1,
        prep.1.2.2.2.2.1), xs)
      let y := sddRun (Formalgo.Code.encode (Value := ℕ) I.sections, sl)
      y.1 = 1 ∧ 0 < y.2.1 ∧
      ∀ hIv : I.Valid, SDDInput.accepts ⟨I, hIv⟩ y)
    (hrhs_cap : ∀ v : Fin S.n, rhsPos v ≤ 2 * S.D_π * S.D_π * (mkSketchParams a S).yCap ∧
      rhsNeg v ≤ 2 * S.D_π * S.D_π * (mkSketchParams a S).yCap) :
    let P := mkSketchParams a S
    let π := S.probMeasure hV
    let fin := Countdown.output sddColRem sddColDone (sddColStepFn sddRun)
      ((S.t, 0, slice0, 0), (List.replicate S.n 0, List.replicate S.n 0), (rpL, rnL), (prep, xs))
    let acc_vec : Fin S.n → ℝ := fun v =>
      ((fin.2.1.1.getD v.val 0 : ℝ) - (fin.2.1.2.getD v.val 0 : ℝ)) / P.D_Y
    fin.1.2.2.1 = slice0 + S.t ∧ fin.1.2.2.2 = 0 ∧
    fin.2.1.1.length = S.n ∧ fin.2.1.2.length = S.n ∧
    ∃ ZHat : Fin S.t → Fin S.n → ℝ,
      (∀ s : Fin S.t,
        energyNorm (piDiag π + regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s))
          (ZHat s - (piDiag π + regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s))⁻¹ *ᵥ
            (piDiag π *ᵥ u_col)) ≤ 1 / (P.D_Y : ℝ)) ∧
      (∀ v : Fin S.n, |acc_vec v - ∑ s : Fin S.t, ZHat s v| ≤ (S.t : ℝ) / (P.D_Y : ℝ)) := by
  intro P π fin acc_vec
  have hDπ_pos : 0 < S.D_π := hV.D_π_pos
  have hDπr : (0 : ℝ) < S.D_π := Nat.cast_pos.mpr hDπ_pos
  have hDY_pos : 0 < P.D_Y := by
    have : 2 * P.N_sdd + S.R + 2 ≤ P.D_Y := le_max_right _ _; omega
  have hDYr : (0 : ℝ) < P.D_Y := Nat.cast_pos.mpr hDY_pos
  have hpi_lb : ∀ v : Fin S.n, (1 : ℝ) / S.D_π ≤ π v := fun v =>
    div_le_div_of_nonneg_right (by exact_mod_cast hV.piNum_pos v) (le_of_lt hDπr)
  -- For each `s : Fin S.t`, define `y_s`, `ZHat s`, `zGrid s` explicitly.
  let I_of : Fin S.t → SDDInstance := fun s =>
    sketchSDDInstance S s P.D_Y P.D_Y prep.1.2.2.2.1 rhsPos rhsNeg
  let sl_of : Fin S.t → List ℕ := fun s =>
    sliceBitOffset ((P.k_JL * S.n + (slice0 + s.val) * prep.1.2.2.2.2.1, prep.1.2.2.2.2.1), xs)
  let y_of : Fin S.t → Output := fun s =>
    sddRun (Formalgo.Code.encode (Value := ℕ) (I_of s).sections, sl_of s)
  let ZHat : Fin S.t → Fin S.n → ℝ := fun s v =>
    readNumber (y_of s).2.1 ((y_of s).2.2.2.getD v.val (0, 0))
  let zGrid : Fin S.t → Fin S.n → ℝ := fun s v =>
    let pr := (y_of s).2.2.2.getD v.val (0, 0)
    let c0 := if pr.1 ≤ pr.2 then pr.1 else pr.2
    ((((pr.1 - c0) * P.D_Y) / (y_of s).2.1 : ℕ) : ℝ) / P.D_Y -
    ((((pr.2 - c0) * P.D_Y) / (y_of s).2.1 : ℕ) : ℝ) / P.D_Y
  have hI_val : ∀ s : Fin S.t, (I_of s).Valid := fun s => by
    have h := sketchSDDInstance_uncond_valid a C_tS d_tS S hV s rhsPos rhsNeg hrhs_cap
    dsimp only [I_of] at h ⊢; rw [hprep.sddIters_eq]; exact h.1
  have hZ_acc : ∀ s : Fin S.t,
      energyNorm (piDiag π + regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s))
        (ZHat s - (piDiag π + regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s))⁻¹ *ᵥ
          (piDiag π *ᵥ u_col)) ≤ 1 / (P.D_Y : ℝ) := by
    intro s
    have hacc := (hSDD_ok s).2.2 (hI_val s)
    have hmat : (I_of s).matrix =
        piDiag π + regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s) := by
      have hm := hV.sddMatrix_eq s
      unfold SDDInstance.matrix
      rw [← hm]; rfl
    have hb_eq : (I_of s).bReal = piDiag π *ᵥ u_col := by
      ext v
      simp only [SDDInstance.bReal, I_of, sketchSDDInstance, piDiag, Matrix.mulVec_diagonal]
      exact hu_eq v
    have hzs : (I_of s).zStar =
        (piDiag π + regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s))⁻¹ *ᵥ
          (piDiag π *ᵥ u_col) := by
      unfold SDDInstance.zStar; rw [hmat, hb_eq]; rfl
    have hdv : (I_of s).deltaVec = 1 / (P.D_Y : ℝ) := rfl
    have herr := hacc.2.2
    rw [hmat, hzs, hdv] at herr
    exact herr.2
  have hzG_bound : ∀ (s : Fin S.t) (v : Fin S.n), |zGrid s v| ≤ 6 * (S.D_π : ℝ) := by
    intro s v
    have hDo : 0 < (y_of s).2.1 := (hSDD_ok s).2.1
    have herr_g := zGrid_err_le hDo hDY_pos ((y_of s).2.2.2.getD v.val (0, 0))
    have hM_exact := piNorm_inv_regLaplacian_le S.digraph π hV.σ_pos hV.ε₀_nonneg hV.κ_pos
      (fun e => S.xReal_nonneg s e) (fun u => S.dReal_nonneg s u) u_col
    set M := piDiag π + regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s)
    set zEx := M⁻¹ *ᵥ (piDiag π *ᵥ u_col)
    have hZ_ex_abs : |zEx v| ≤ 4 * (S.D_π : ℝ) :=
      abs_le_of_piNormSq_le hDπ_pos π hpi_lb zEx (by norm_num) (hM_exact.trans (by linarith)) v
    have hdiff_sq : ∑ u : Fin S.n, π u * (ZHat s u - zEx u) ^ 2 ≤ (1 / (P.D_Y : ℝ)) ^ 2 := by
      have h1 := piNormSq_le_energySq_regLaplacian S.digraph π hV.σ_pos hV.ε₀_nonneg hV.κ_pos
        (fun e => S.xReal_nonneg s e) (fun u => S.dReal_nonneg s u) (ZHat s - zEx)
      have hMpd := piDiag_add_regLaplacian_posDef S.digraph π hV.σ_pos hV.ε₀_nonneg hV.κ_pos
        (fun e => S.xReal_nonneg s e) (fun u => S.dReal_nonneg s u)
      have h2 : energySq M (ZHat s - zEx) = (energyNorm M (ZHat s - zEx)) ^ 2 :=
        (Real.sq_sqrt (energySq_nonneg hMpd.posSemidef _)).symm
      have hpos : (0 : ℝ) ≤ 1 / (P.D_Y : ℝ) := by positivity
      have h3 : (energyNorm M (ZHat s - zEx)) ^ 2 ≤ (1 / (P.D_Y : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith only [energyNorm_nonneg M (ZHat s - zEx), hpos]) (hZ_acc s)
      exact h1.trans (h2.trans_le h3)
    have hZ_diff_abs : |ZHat s v - zEx v| ≤ (1 / (P.D_Y : ℝ)) * (S.D_π : ℝ) :=
      abs_le_of_piNormSq_le hDπ_pos π hpi_lb (fun u => ZHat s u - zEx u) (by positivity) hdiff_sq v
    have h1DY : (1 : ℝ) / P.D_Y ≤ 1 := by rw [div_le_one hDYr]; exact_mod_cast hDY_pos
    have hDπ1 : (1 : ℝ) ≤ S.D_π := by exact_mod_cast hDπ_pos
    have htri1 : |ZHat s v| ≤ |ZHat s v - zEx v| + |zEx v| := by
      have := abs_add_le (ZHat s v - zEx v) (zEx v); rwa [sub_add_cancel] at this
    have htri2 : |zGrid s v| ≤ |zGrid s v - ZHat s v| + |ZHat s v| := by
      have := abs_add_le (zGrid s v - ZHat s v) (ZHat s v); rwa [sub_add_cancel] at this
    nlinarith
  -- Induction over `rem` steps of `sddColStepFn`.
  have hind : ∀ (rem s_idx : ℕ) (accPos accNeg : List ℕ),
      s_idx + rem = S.t → accPos.length = S.n → accNeg.length = S.n →
      (∀ v : Fin S.n,
        ((accPos.getD v.val 0 : ℝ) - (accNeg.getD v.val 0 : ℝ)) / P.D_Y =
          ∑ s : Fin S.t, if s.val < s_idx then zGrid s v else 0) →
      let res := Countdown.run sddColDone (sddColStepFn sddRun) rem
        ((rem, s_idx, slice0 + s_idx, 0), (accPos, accNeg), (rpL, rnL), (prep, xs))
      res.1.2.2.1 = slice0 + S.t ∧ res.1.2.2.2 = 0 ∧
      res.2.1.1.length = S.n ∧ res.2.1.2.length = S.n ∧
      ∀ v : Fin S.n,
        ((res.2.1.1.getD v.val 0 : ℝ) - (res.2.1.2.getD v.val 0 : ℝ)) / P.D_Y =
          ∑ s : Fin S.t, zGrid s v := by
    intro rem
    induction rem with
    | zero =>
      intro s_idx accPos accNeg hsum hlp hln hacc
      have hs : s_idx = S.t := by omega
      subst hs
      refine ⟨rfl, rfl, hlp, hln, fun v => ?_⟩
      simp only [Countdown.run, hacc v]
      apply Finset.sum_congr rfl; intro s _; simp [s.isLt]
    | succ rem ih =>
      intro s_idx accPos accNeg hsum hlp hln hacc
      have hslt : s_idx < S.t := by omega
      let fs : Fin S.t := ⟨s_idx, hslt⟩
      simp only [Countdown.run, sddColDone, ↓reduceIte]
      set eIn : SEmitIn :=
        (((prep.1.1.1.1, prep.1.1.1.2.1, prep.1.2.2.1.1.2.2,
          prep.1.1.2.1 * prep.1.1.2.1 * prep.1.2.1.2.1, prep.1.2.1.2.1, prep.1.2.2.2.1, s_idx),
          (prep.1.2.2.1.2.1, prep.1.2.2.1.2.2.1, prep.1.2.2.1.2.2.2)),
         (prep.2.1, rpL, rnL))
      have hemit : (List.range (sEmitLen eIn)).map (sEmitWord eIn) =
          Formalgo.Code.encode (Value := ℕ) (I_of fs).sections := by
        dsimp only [eIn, sEmitLen, sEmitWord, I_of]
        rw [hprep.n_eq, hprep.m_eq, hprep.sddDM_eq, hprep.Dπ_eq, hprep.DY_eq,
          hprep.gScaleP_eq, hprep.gScaleD_eq, hprep.wScale_eq, hprep.raw_eq]
        exact sketchSDDEmit_eq S fs P.D_Y P.D_Y prep.1.2.2.2.1 rhsPos rhsNeg rpL rnL hrp hrn
      have hsl_eq : sliceBitOffset ((prep.1.2.1.1.1 * prep.1.1.1.1 +
          (slice0 + s_idx) * prep.1.2.2.2.2.1, prep.1.2.2.2.2.1), xs) = sl_of fs := by
        dsimp only [sl_of, fs]; rw [hprep.k_eq, hprep.n_eq]
      have hok_s : (y_of fs).1 = 1 ∧ 0 < (y_of fs).2.1 := ⟨(hSDD_ok fs).1, (hSDD_ok fs).2.1⟩
      have hcap_add : ∀ u : Fin S.n, 0 ≤ u.val →
          |((accPos.getD u.val 0 : ℝ) - (accNeg.getD u.val 0 : ℝ)) / P.D_Y + zGrid fs u| * P.D_Y ≤
            (prep.1.2.1.2.2.2 : ℝ) := by
        intro u _
        rw [hacc u, hprep.accCap_eq]
        have hsum_le : |∑ s : Fin S.t, if s.val < s_idx then zGrid s u else 0| ≤
            (S.t : ℝ) * (6 * (S.D_π : ℝ)) := by
          calc _ ≤ ∑ s : Fin S.t, |if s.val < s_idx then zGrid s u else 0| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _s : Fin S.t, (6 * (S.D_π : ℝ)) := by
                refine Finset.sum_le_sum fun s _ => ?_
                split_ifs
                · exact hzG_bound s u
                · rw [abs_zero]; positivity
            _ = (S.t : ℝ) * (6 * (S.D_π : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        have htot : |((∑ s : Fin S.t, if s.val < s_idx then zGrid s u else 0) + zGrid fs u)| ≤
            ((S.t : ℝ) + 1) * (6 * (S.D_π : ℝ)) := by
          have := abs_add_le (∑ s : Fin S.t, if s.val < s_idx then zGrid s u else 0) (zGrid fs u)
          linarith [hzG_bound fs u]
        have hyCap_ge : 10 * (S.D_π : ℝ) * (P.D_Y : ℝ) ≤ (P.yCap : ℝ) := by
          have : 10 * S.D_π * P.D_Y ≤ P.yCap := by dsimp [P, mkSketchParams]; omega
          exact_mod_cast this
        push_cast
        nlinarith [htot, hyCap_ge]
      have hadd := accAddLoop_spec hok_s.2 hDY_pos (y_of fs).2.2.2 S.n 0 accPos accNeg
        (by omega) hlp hln hcap_add
      have hstep_eq : sddColStepFn sddRun
          ((rem + 1, s_idx, slice0 + s_idx, 0), (accPos, accNeg), (rpL, rnL), (prep, xs)) =
          ((rem, s_idx + 1, slice0 + (s_idx + 1), 0),
           (Countdown.run accAddDone accAddStep S.n
              ((S.n, 0, (y_of fs).2.1, P.D_Y, prep.1.2.1.2.2.2), (accPos, accNeg), (y_of fs).2.2.2)).2.1,
           (rpL, rnL), (prep, xs)) := by
        unfold sddColStepFn
        dsimp only [Countdown.output, accAddRem]
        dsimp only [eIn] at hemit
        rw [hemit, hsl_eq]
        change ((rem, s_idx + 1, slice0 + s_idx + 1, if 0 = 0 ∧ (y_of fs).1 = 1 ∧ 0 < (y_of fs).2.1 then 0 else 1),
          (Countdown.run accAddDone accAddStep (if (y_of fs).1 = 1 ∧ 0 < (y_of fs).2.1 then prep.1.1.1.1 else 0)
            ((if (y_of fs).1 = 1 ∧ 0 < (y_of fs).2.1 then prep.1.1.1.1 else 0, 0, (y_of fs).2.1,
              prep.1.2.1.2.1, prep.1.2.1.2.2.2), (accPos, accNeg), (y_of fs).2.2.2)).2.1,
          (rpL, rnL), (prep, xs)) = _
        rw [if_pos ⟨rfl, hok_s⟩, if_pos hok_s, hprep.n_eq, hprep.DY_eq, Nat.add_assoc]
      rw [hstep_eq]
      apply ih (s_idx + 1) _ _ (by omega) hadd.1 hadd.2.1
      intro v
      rw [hadd.2.2.2 v (Nat.zero_le _), hacc v]
      have hstep_sum : ∀ s : Fin S.t,
          (if s.val < s_idx + 1 then zGrid s v else 0) =
          (if s.val < s_idx then zGrid s v else 0) + (if s = fs then zGrid fs v else 0) := by
        intro s
        by_cases hs : s = fs
        · subst hs; simp [fs]
        · have hne : s.val ≠ s_idx := fun h => hs (Fin.ext h)
          have hiff : s.val < s_idx + 1 ↔ s.val < s_idx := by omega
          simp [hs, hiff]
      simp only [hstep_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
  have hfin := hind S.t 0 (List.replicate S.n 0) (List.replicate S.n 0) (by omega) (by simp) (by simp)
    (fun v => by simp [List.getD_eq_getElem?_getD, v.isLt])
  dsimp only [fin, Countdown.output, sddColRem]
  rw [Nat.add_zero] at hfin
  refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, ZHat, hZ_acc, fun v => ?_⟩
  dsimp only [acc_vec, fin, Countdown.output, sddColRem]
  rw [hfin.2.2.2.2 v, ← Finset.sum_sub_distrib]
  calc |∑ s : Fin S.t, (zGrid s v - ZHat s v)|
      ≤ ∑ s : Fin S.t, |zGrid s v - ZHat s v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin S.t, (1 / (P.D_Y : ℝ)) :=
        Finset.sum_le_sum fun s _ => zGrid_err_le (hSDD_ok s).2.1 hDY_pos ((y_of s).2.2.2.getD v.val (0, 0))
    _ = (S.t : ℝ) / (P.D_Y : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

-- Helper: `η * t / (2 * b) ≤ 1` from `b = max 1 ((ηNum * t + 2 * ηDen - 1) / (2 * ηDen))`.
theorem eta_t_div_two_b_le_one (a : ℕ) (S : SketchInstance) (hV : S.Valid) :
    S.ηReal * (S.t : ℝ) / (2 * ((mkSketchParams a S).b : ℝ)) ≤ 1 := by
  have hηD : 0 < S.ηDen := hV.ηDen_pos
  have h2ηD : 0 < 2 * S.ηDen := by omega
  have h2ηDr : (0 : ℝ) < 2 * S.ηDen := by exact_mod_cast h2ηD
  have hb_ge : (S.ηNum * S.t + 2 * S.ηDen - 1) / (2 * S.ηDen) ≤ (mkSketchParams a S).b :=
    le_max_right _ _
  have hb_pos : 0 < (mkSketchParams a S).b := by
    dsimp [mkSketchParams, SketchInstance.numSegs]; omega
  have hmul_nat : S.ηNum * S.t ≤ 2 * S.ηDen * (mkSketchParams a S).b := by
    by_cases h0 : S.ηNum * S.t = 0
    · rw [h0]; exact Nat.zero_le _
    · have h1 : S.ηNum * S.t ≤ 2 * S.ηDen * ((S.ηNum * S.t + 2 * S.ηDen - 1) / (2 * S.ηDen)) := by
        have hlt := Nat.lt_mul_div_succ (S.ηNum * S.t + 2 * S.ηDen - 1) h2ηD
        have hdist : 2 * S.ηDen * ((S.ηNum * S.t + 2 * S.ηDen - 1) / (2 * S.ηDen) + 1) =
            2 * S.ηDen * ((S.ηNum * S.t + 2 * S.ηDen - 1) / (2 * S.ηDen)) + 2 * S.ηDen := by ring
        omega
      exact h1.trans (Nat.mul_le_mul_left _ hb_ge)
  have hmul_r : (S.ηNum : ℝ) * (S.t : ℝ) ≤ 2 * (S.ηDen : ℝ) * ((mkSketchParams a S).b : ℝ) := by
    exact_mod_cast hmul_nat
  have hbr : (0 : ℝ) < (mkSketchParams a S).b := Nat.cast_pos.mpr hb_pos
  have hηDr : (0 : ℝ) < S.ηDen := Nat.cast_pos.mpr hηD
  unfold SketchInstance.ηReal
  rw [div_mul_eq_mul_div, div_div, div_le_one (by positivity)]
  linarith

-- Helper: `piFrobNorm π (X_pi * Z) ≤ piFrobNorm π Z` whenever `0 ⪯ X_U ⪯ 1` and `Π^{1/2} X_pi Π^{-1/2} = X_U`.
private theorem piFrobNorm_conj_le_of_psd_le_one {n k : ℕ} (π : ProbMeasure n)
    {X_pi X_U : Matrix (Fin n) (Fin n) ℝ}
    (hconj : piSqrt π * X_pi * piInvSqrt π = X_U)
    (hX_psd : X_U.PosSemidef) (hX_le1 : ((1 : Matrix (Fin n) (Fin n) ℝ) - X_U).PosSemidef)
    (Z : Matrix (Fin n) (Fin k) ℝ) :
    piFrobNorm π (X_pi * Z) ≤ piFrobNorm π Z := by
  have hHerm := hX_psd.1
  have heig : ∀ i : Fin n, |hHerm.eigenvalues i| ≤ 1 := by
    intro i
    have hlo : 0 ≤ hHerm.eigenvalues i := hX_psd.eigenvalues_nonneg i
    let U : Matrix (Fin n) (Fin n) ℝ := hHerm.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
    have hspec : X_U = U * Matrix.diagonal hHerm.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hHerm.spectral_theorem
    have h1U : (1 : Matrix (Fin n) (Fin n) ℝ) =
        U * Matrix.diagonal (fun _ => (1 : ℝ)) * star U := by
      simp [Matrix.diagonal_one, hUU]
    have hdiag : (U * Matrix.diagonal (fun j => 1 - hHerm.eigenvalues j) * star U).PosSemidef := by
      have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - X_U =
          U * Matrix.diagonal (fun j => 1 - hHerm.eigenvalues j) * star U := by
        rw [h1U]; conv_lhs => arg 2; rw [hspec]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
      rwa [← heq]
    have hD := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := hHerm.eigenvectorUnitary))).mp hdiag
    rw [abs_of_nonneg hlo]; linarith [Matrix.posSemidef_diagonal_iff.mp hD i]
  unfold piFrobNorm
  have hm : piSqrt π * (X_pi * Z) = X_U * (piSqrt π * Z) := by
    calc piSqrt π * (X_pi * Z)
        = (piSqrt π * X_pi) * Z := (Matrix.mul_assoc _ _ _).symm
      _ = (piSqrt π * X_pi * (piInvSqrt π * piSqrt π)) * Z := by
          rw [piInvSqrt_mul_piSqrt, Matrix.mul_one]
      _ = (piSqrt π * X_pi * piInvSqrt π) * (piSqrt π * Z) := by
          simp only [Matrix.mul_assoc]
      _ = X_U * (piSqrt π * Z) := by rw [hconj]
  rw [hm]
  simpa using frobNorm_mul_le_of_eig_le hHerm (by norm_num) heig (piSqrt π * Z)

-- Helper: `colWriteStep` preserves `≤ yCap` on all `getD` lookups.
private theorem colWrite_getD_cap_inv (yCap : ℕ) :
    ∀ (r' : ℕ) (st : ColWriteState),
      (∀ i, st.2.2.1.1.getD i 0 ≤ yCap ∧ st.2.2.1.2.getD i 0 ≤ yCap) →
      (∀ i, st.2.2.2.1.getD i 0 ≤ yCap ∧ st.2.2.2.2.getD i 0 ≤ yCap) →
      st.1.2.2.2.2.2.2 = yCap →
      let f := Countdown.run colWriteDone colWriteStep r' st
      (∀ i, f.2.2.1.1.getD i 0 ≤ yCap ∧ f.2.2.1.2.getD i 0 ≤ yCap) ∧
      (∀ i, f.2.2.2.1.getD i 0 ≤ yCap ∧ f.2.2.2.2.getD i 0 ≤ yCap) := by
  intro r'
  induction r' with
  | zero => intro st h1 h2 _; exact ⟨h1, h2⟩
  | succ r' ihr =>
    intro st h1 h2 hcy
    simp only [Countdown.run, colWriteDone, ↓reduceIte]
    apply ihr (colWriteStep st) _ _ hcy
    · intro i; unfold colWriteStep; dsimp only; rw [hcy]
      constructor
      · by_cases hi : i = st.1.1.2.1 * st.1.1.2.2.1 + st.1.1.2.2.2
        · subst hi
          by_cases hlt : st.1.1.2.1 * st.1.1.2.2.1 + st.1.1.2.2.2 < st.2.2.1.1.length
          · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set_self]; split_ifs <;> omega
          · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi), ← List.getD_eq_getElem?_getD]
          exact (h1 i).1
      · by_cases hi : i = st.1.1.2.1 * st.1.1.2.2.1 + st.1.1.2.2.2
        · subst hi
          by_cases hlt : st.1.1.2.1 * st.1.1.2.2.1 + st.1.1.2.2.2 < st.2.2.1.2.length
          · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set_self]; split_ifs <;> omega
          · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi), ← List.getD_eq_getElem?_getD]
          exact (h1 i).2
    · intro i; unfold colWriteStep; dsimp only; rw [hcy]
      constructor
      · by_cases hi : i = st.1.1.2.1 * st.1.1.2.2.1 + st.1.1.2.2.2
        · subst hi
          by_cases hlt : st.1.1.2.1 * st.1.1.2.2.1 + st.1.1.2.2.2 < st.2.2.2.1.length
          · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set_self]; split_ifs <;> omega
          · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi), ← List.getD_eq_getElem?_getD]
          exact (h2 i).1
      · by_cases hi : i = st.1.1.2.1 * st.1.1.2.2.1 + st.1.1.2.2.2
        · subst hi
          by_cases hlt : st.1.1.2.1 * st.1.1.2.2.1 + st.1.1.2.2.2 < st.2.2.2.2.length
          · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set_self]; split_ifs <;> omega
          · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi), ← List.getD_eq_getElem?_getD]
          exact (h2 i).2

-- Helper: Frobenius error and entrywise cap bounds for the target matrix `T_mat` of `matColLoop`.
private theorem matColLoop_T_bounds (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep)
    (sddRun : List ℕ × List ℕ → Output) (xs : List ℕ)
    (rPlus1 : ℕ) (hr1 : 1 ≤ rPlus1) (slice0 : ℕ)
    (vPos vNeg sPos sNeg : List ℕ)
    (hvCap : ∀ i, vPos.getD i 0 ≤ (mkSketchParams a S).yCap ∧ vNeg.getD i 0 ≤ (mkSketchParams a S).yCap)
    (hV_norm : piFrobNorm (S.probMeasure hV)
        (fun (v : Fin S.n) (j : Fin (mkSketchParams a S).k_JL) =>
          ((vPos.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ) -
           (vNeg.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ)) / (mkSketchParams a S).D_Y) ≤ 3)
    (hS_norm : piFrobNorm (S.probMeasure hV)
        (fun (v : Fin S.n) (j : Fin (mkSketchParams a S).k_JL) =>
          ((sPos.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ) -
           (sNeg.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ)) / (mkSketchParams a S).D_Y) ≤ 6.5)
    (hSDD_all : ∀ (col : Fin (mkSketchParams a S).k_JL) (s : Fin S.t),
      let P := mkSketchParams a S
      let cm := Countdown.output colMeanRem colMeanDone colMeanStep
        ((S.n, 0, P.k_JL, col.val, 0, 0), (prep.2.2.1, vPos, vNeg))
      let rIn : RhsIn := ((S.n, P.k_JL, col.val, S.D_π, cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (prep.2.2.1, vPos, vNeg))
      let I := sketchSDDInstance S s P.D_Y P.D_Y prep.1.2.2.2.1
        (fun v => rhsPosWord rIn v.val) (fun v => rhsNegWord rIn v.val)
      let sl := sliceBitOffset ((P.k_JL * S.n + (slice0 + col.val * S.t + s.val) * prep.1.2.2.2.2.1,
        prep.1.2.2.2.2.1), xs)
      let y := sddRun (Formalgo.Code.encode (Value := ℕ) I.sections, sl)
      y.1 = 1 ∧ 0 < y.2.1 ∧ ∀ hIv : I.Valid, SDDInput.accepts ⟨I, hIv⟩ y) :
    let P := mkSketchParams a S
    let π := S.probMeasure hV
    let V : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((vPos.getD (v.val * P.k_JL + j.val) 0 : ℝ) - (vNeg.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    let S_in : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((sPos.getD (v.val * P.k_JL + j.val) 0 : ℝ) - (sNeg.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    let X_pi := ((1 : ℝ) / P.b) • mmwuExpMatPi S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
    let srOf : Fin P.k_JL → SDDColState := fun col =>
      let cm := Countdown.output colMeanRem colMeanDone colMeanStep
        ((S.n, 0, P.k_JL, col.val, 0, 0), (prep.2.2.1, vPos, vNeg))
      let rIn : RhsIn := ((S.n, P.k_JL, col.val, S.D_π, cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (prep.2.2.1, vPos, vNeg))
      let rpL := (List.range S.n).map (rhsPosWord rIn)
      let rnL := (List.range S.n).map (rhsNegWord rIn)
      Countdown.output sddColRem sddColDone (sddColStepFn sddRun)
        ((S.t, 0, slice0 + col.val * S.t, 0), (List.replicate S.n 0, List.replicate S.n 0), (rpL, rnL), (prep, xs))
    let T_mat : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v col =>
      let am := Countdown.output accMeanRem accMeanDone accMeanStep
        ((S.n, 0, 0, 0), (prep.2.2.1, (srOf col).2.1.1, (srOf col).2.1.2))
      let rawP := S.D_π * (srOf col).2.1.1.getD v.val 0 + am.1.2.2.2
      let rawN := S.D_π * (srOf col).2.1.2.getD v.val 0 + am.1.2.2.1
      let c := if rawP ≤ rawN then rawP else rawN
      let den := 2 * P.b * rPlus1 * S.ηDen * S.D_π
      ((((rawP - c) * S.ηNum) / den : ℕ) : ℝ) / P.D_Y -
      ((((rawN - c) * S.ηNum) / den : ℕ) : ℝ) / P.D_Y
    (∀ col : Fin P.k_JL, (srOf col).1.2.2.1 = slice0 + col.val * S.t + S.t ∧ (srOf col).1.2.2.2 = 0) ∧
    piFrobNorm π (T_mat - (1 / (rPlus1 : ℝ)) • (X_pi * V)) ≤ 3 * Real.sqrt (P.k_JL : ℝ) / P.D_Y ∧
    (∀ (col : Fin P.k_JL) (u : Fin S.n),
      |T_mat u col| * (P.D_Y : ℝ) ≤ (P.yCap : ℝ) ∧
      |S_in u col + T_mat u col| * (P.D_Y : ℝ) ≤ (P.yCap : ℝ)) := by
  intro P π V S_in X_pi srOf T_mat
  have hDπ_pos : 0 < S.D_π := hV.D_π_pos
  have hDπr : (0 : ℝ) < S.D_π := Nat.cast_pos.mpr hDπ_pos
  have hDζ_ge4 : 4 ≤ S.D_ζ := hV.D_ζ_ge4
  have hb_pos : 0 < P.b := by dsimp [P, mkSketchParams, SketchInstance.numSegs]; omega
  have hbr : (0 : ℝ) < P.b := Nat.cast_pos.mpr hb_pos
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have : 1 ≤ S.D_ζ ^ 2 := by nlinarith
    have : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith
  have hDseg_pos : 0 < P.D_seg_inv := by
    dsimp [P, mkSketchParams]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) (by have := hV.n_ge2; omega)) (by omega)
  have hDY_ge : 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv ≤ P.D_Y := le_max_left _ _
  have hDY_pos : 0 < P.D_Y := by
    have : 0 < 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hk_pos) hDseg_pos
    omega
  have hDYr : (0 : ℝ) < P.D_Y := Nat.cast_pos.mpr hDY_pos
  have hηD_pos : 0 < S.ηDen := hV.ηDen_pos
  have hηDr : (0 : ℝ) < S.ηDen := Nat.cast_pos.mpr hηD_pos
  have hden_pos : 0 < 2 * P.b * rPlus1 * S.ηDen * S.D_π :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) hr1) hηD_pos) hDπ_pos
  have hpi_lb : ∀ v : Fin S.n, (1 : ℝ) / S.D_π ≤ π v := fun v =>
    div_le_div_of_nonneg_right (by exact_mod_cast hV.piNum_pos v) (le_of_lt hDπr)
  have hpi_sum : ∑ v : Fin S.n, prep.2.2.1.getD v.val 0 = S.D_π := by
    have := hV.piNum_sum
    rw [← this]; apply Finset.sum_congr rfl; intro v _; exact hprep.piL_get v
  have hηtb := eta_t_div_two_b_le_one a S hV
  have hsk_le : Real.sqrt (P.k_JL : ℝ) / P.D_Y ≤ 1 / 64 := by
    have hsq : Real.sqrt (P.k_JL : ℝ) ≤ (P.k_JL : ℝ) := by
      have hk1 : (1 : ℝ) ≤ P.k_JL := by exact_mod_cast hk_pos
      have : (P.k_JL : ℝ) ≤ (P.k_JL : ℝ) ^ 2 := by nlinarith
      simpa [Real.sqrt_sq (Nat.cast_nonneg P.k_JL)] using Real.sqrt_le_sqrt this
    have h64 : 64 * (P.k_JL : ℝ) ≤ P.D_Y := by
      have : 64 * P.k_JL ≤ P.D_Y := by
        have h1 : 1 ≤ P.d_Tay + 1 := Nat.succ_pos _
        calc 64 * P.k_JL = 64 * 1 * P.k_JL * 1 := by ring
          _ ≤ 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv :=
              Nat.mul_le_mul (Nat.mul_le_mul_right P.k_JL (Nat.mul_le_mul_left 64 h1)) hDseg_pos
          _ ≤ P.D_Y := hDY_ge
      exact_mod_cast this
    rw [div_le_div_iff₀ hDYr (by norm_num)]; linarith
  have hcol_data : ∀ col : Fin P.k_JL,
      let sr := srOf col
      let acc_v : Fin S.n → ℝ := fun v => ((sr.2.1.1.getD v.val 0 : ℝ) - (sr.2.1.2.getD v.val 0 : ℝ)) / P.D_Y
      sr.1.2.2.1 = slice0 + col.val * S.t + S.t ∧ sr.1.2.2.2 = 0 ∧
      ∃ ZHat_c : Fin S.t → Fin S.n → ℝ,
        (∀ s : Fin S.t,
          energyNorm (piDiag π + regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s))
            (ZHat_c s - (piDiag π + regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s))⁻¹ *ᵥ
              (piDiag π *ᵥ (fun v => (piProj π * V) v col))) ≤ 1 / (P.D_Y : ℝ)) ∧
        (∀ v : Fin S.n, |acc_v v - ∑ s : Fin S.t, ZHat_c s v| ≤ (S.t : ℝ) / (P.D_Y : ℝ)) := by
    intro col sr acc_v
    have hrhs := rhsTab_spec hDπ_pos hDY_pos col prep.2.2.1 vPos vNeg π
      (fun v => by rw [hprep.piL_get v]; rfl) hpi_sum hvCap
    have hu_norm : ∑ v : Fin S.n, π v * ((piProj π * V) v col) ^ 2 ≤ 16 := by
      have h1 : ∑ v : Fin S.n, π v * ((piProj π * V) v col) ^ 2 ≤ piFrobSq π (piProj π * V) := by
        rw [piFrobSq_eq_sum]
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ col)) (le_of_lt (π.pos v))
      have h2 : piFrobNorm π (piProj π * V) ≤ 4 :=
        ((piFrobNorm_piProj_mul_le π V).trans hV_norm).trans (by norm_num)
      have h3 : piFrobSq π (piProj π * V) ≤ 16 := by
        unfold piFrobSq; rw [← frobNorm_sq]; unfold piFrobNorm at h2
        nlinarith [frobNorm_nonneg (piSqrt π * (piProj π * V))]
      linarith
    set cm := Countdown.output colMeanRem colMeanDone colMeanStep
      ((S.n, 0, P.k_JL, col.val, 0, 0), (prep.2.2.1, vPos, vNeg))
    set rIn : RhsIn := ((S.n, P.k_JL, col.val, S.D_π, cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (prep.2.2.1, vPos, vNeg))
    set rpL := (List.range S.n).map (rhsPosWord rIn)
    set rnL := (List.range S.n).map (rhsNegWord rIn)
    have hu_eq : ∀ v : Fin S.n,
        ((rhsPosWord rIn v.val : ℝ) - (rhsNegWord rIn v.val : ℝ)) / ((S.D_π * S.D_π * P.D_Y : ℕ) : ℝ) =
          π v * (piProj π * V) v col := by
      intro v
      have h := hrhs.2 v
      have hd : (piDiag π * (piProj π * V)) v col = π v * (piProj π * V) v col := by
        simp [piDiag, Matrix.mul_apply, Matrix.diagonal_apply]
      rwa [hd] at h
    have hsdd := sddColLoop_spec a C_tS d_tS S hV prep hprep sddRun xs
      (fun v => rhsPosWord rIn v.val) (fun v => rhsNegWord rIn v.val) rpL rnL
      (fun v => by dsimp [rpL]; rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range])
      (fun v => by dsimp [rnL]; rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range])
      (fun v => (piProj π * V) v col) hu_eq hu_norm (slice0 + col.val * S.t) (hSDD_all col) hrhs.1
    exact ⟨hsdd.1, hsdd.2.1, hsdd.2.2.2.2⟩
  let ZHat : Fin S.t → Matrix (Fin S.n) (Fin P.k_JL) ℝ :=
    fun s v col => (Classical.choose (hcol_data col).2.2) s v
  have hZHat_sdd : ∀ (s : Fin S.t) (col : Fin P.k_JL),
      energyNorm (piDiag π + regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s))
        ((fun v => ZHat s v col) -
          (piDiag π + regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s))⁻¹ *ᵥ
            (fun v => (piDiag π * (piProj π * V)) v col)) ≤ 1 / (P.D_Y : ℝ) := by
    intro s col
    have h := (Classical.choose_spec (hcol_data col).2.2).1 s
    have hd : (fun v => (piDiag π * (piProj π * V)) v col) = piDiag π *ᵥ (fun v => (piProj π * V) v col) := by
      ext v; simp [piDiag, Matrix.mul_apply, Matrix.mulVec_diagonal, Matrix.diagonal_apply]
    rwa [hd]
  let A_mat : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v col =>
    (((srOf col).2.1.1.getD v.val 0 : ℝ) - ((srOf col).2.1.2.getD v.val 0 : ℝ)) / P.D_Y
  have hT_err_A : ∀ (v : Fin S.n) (col : Fin P.k_JL),
      |T_mat v col - (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) * (piProj π * A_mat) v col| ≤
        1 / (P.D_Y : ℝ) := by
    intro v col
    set am := Countdown.output accMeanRem accMeanDone accMeanStep
      ((S.n, 0, 0, 0), (prep.2.2.1, (srOf col).2.1.1, (srOf col).2.1.2))
    have ham := accMeanLoop_spec S.n prep.2.2.1 (srOf col).2.1.1 (srOf col).2.1.2 S.n 0 0 0
      (by omega) (by simp) (by simp)
    set rawP := S.D_π * (srOf col).2.1.1.getD v.val 0 + am.1.2.2.2
    set rawN := S.D_π * (srOf col).2.1.2.getD v.val 0 + am.1.2.2.1
    set c := if rawP ≤ rawN then rawP else rawN
    set den := 2 * P.b * rPlus1 * S.ηDen * S.D_π
    have hcen : (piProj π * A_mat) v col = ((rawP : ℝ) - (rawN : ℝ)) / ((S.D_π : ℝ) * (P.D_Y : ℝ)) := by
      have hproj : (piProj π * A_mat) v col = A_mat v col - ∑ u : Fin S.n, π u * A_mat u col := by
        rw [piProj, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
        congr 1
      rw [hproj]; dsimp only [A_mat]
      have hmp : (am.1.2.2.1 : ℝ) = ∑ u : Fin S.n, (prep.2.2.1.getD u.val 0 : ℝ) * ((srOf col).2.1.1.getD u.val 0 : ℝ) := by
        exact_mod_cast ham.1
      have hmn : (am.1.2.2.2 : ℝ) = ∑ u : Fin S.n, (prep.2.2.1.getD u.val 0 : ℝ) * ((srOf col).2.1.2.getD u.val 0 : ℝ) := by
        exact_mod_cast ham.2
      have hsum : ∑ u : Fin S.n, π u * ((((srOf col).2.1.1.getD u.val 0 : ℝ) - ((srOf col).2.1.2.getD u.val 0 : ℝ)) / P.D_Y) =
          ((am.1.2.2.1 : ℝ) - (am.1.2.2.2 : ℝ)) / ((S.D_π : ℝ) * (P.D_Y : ℝ)) := by
        rw [hmp, hmn, ← Finset.sum_sub_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro u _
        change ((S.piNum u : ℝ) / S.D_π) * _ = _
        rw [hprep.piL_get u]; field_simp [ne_of_gt hDπr, ne_of_gt hDYr]
      rw [hsum]; dsimp only [rawP, rawN]; push_cast; field_simp [ne_of_gt hDπr, ne_of_gt hDYr]; ring
    have hexact : (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) * (piProj π * A_mat) v col =
        ((((rawP - c) * S.ηNum : ℕ) : ℝ) / (den : ℝ) -
         (((rawN - c) * S.ηNum : ℕ) : ℝ) / (den : ℝ)) / (P.D_Y : ℝ) := by
      rw [hcen]; unfold SketchInstance.ηReal
      have hdiff : (((rawP - c : ℕ) : ℝ) - ((rawN - c : ℕ) : ℝ)) = (rawP : ℝ) - (rawN : ℝ) := by
        dsimp only [c]; split_ifs with h
        · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub h]; ring
        · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub (by omega)]; ring
      have hr1r : (0 : ℝ) < rPlus1 := Nat.cast_pos.mpr hr1
      dsimp only [den]; push_cast; rw [← sub_div, ← sub_mul, hdiff]
      field_simp [ne_of_gt hDπr, ne_of_gt hDYr, ne_of_gt hbr, ne_of_gt hr1r, ne_of_gt hηDr]
    have hT_eq : T_mat v col = ((((rawP - c) * S.ηNum) / den : ℕ) : ℝ) / P.D_Y -
        ((((rawN - c) * S.ηNum) / den : ℕ) : ℝ) / P.D_Y := rfl
    rw [hT_eq, hexact]
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos hDYr]
    apply div_le_div_of_nonneg_right _ (le_of_lt hDYr)
    have hP := nat_div_real_err (a := (rawP - c) * S.ηNum) hden_pos
    have hN := nat_div_real_err (a := (rawN - c) * S.ηNum) hden_pos
    by_cases h : rawP ≤ rawN
    · simp only [c, h, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.zero_div,
        Nat.cast_zero, zero_div, zero_sub] at hP hN ⊢
      rw [abs_le]; constructor <;> linarith only [hN.1, hN.2]
    · simp only [c, h, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.zero_div,
        Nat.cast_zero, zero_div, sub_zero] at hP hN ⊢
      rw [abs_le]; constructor <;> linarith only [hP.1, hP.2]
  have hT_frob_err : piFrobNorm π (T_mat - (1 / (rPlus1 : ℝ)) • (X_pi * V)) ≤
      3 * Real.sqrt (P.k_JL : ℝ) / P.D_Y := by
    have h1 : piFrobNorm π (T_mat - (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * A_mat)) ≤
        Real.sqrt (P.k_JL : ℝ) / P.D_Y := by
      have h := piFrobNorm_le_of_entry_le π
        (T_mat - (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * A_mat))
        (ε := 1 / (P.D_Y : ℝ)) (by positivity) (fun v j => by simpa using hT_err_A v j)
      rwa [mul_one_div] at h
    have h2 : piFrobNorm π ((S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * A_mat) -
        (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * ∑ s : Fin S.t, ZHat s)) ≤
        Real.sqrt (P.k_JL : ℝ) / P.D_Y := by
      have heq : (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * A_mat) -
          (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * ∑ s : Fin S.t, ZHat s) =
          (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * (A_mat - ∑ s : Fin S.t, ZHat s)) := by
        rw [← smul_sub, ← Matrix.mul_sub]
      rw [heq]
      have hsc : piFrobNorm π ((S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) •
          (piProj π * (A_mat - ∑ s : Fin S.t, ZHat s))) =
          (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) * piFrobNorm π (piProj π * (A_mat - ∑ s : Fin S.t, ZHat s)) := by
        unfold piFrobNorm; rw [Matrix.mul_smul, frobNorm_smul, abs_of_nonneg (by
          have := hV.η_nonneg; positivity)]
      rw [hsc]
      have hent : ∀ v col, |(A_mat - ∑ s : Fin S.t, ZHat s) v col| ≤ (S.t : ℝ) / P.D_Y := by
        intro v col
        have h := (Classical.choose_spec (hcol_data col).2.2).2 v
        simpa [A_mat, ZHat, Matrix.sum_apply] using h
      have hA_diff := piFrobNorm_le_of_entry_le π (A_mat - ∑ s : Fin S.t, ZHat s) (by positivity) hent
      have hproj := (piFrobNorm_piProj_mul_le π _).trans hA_diff
      have hcoef : (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) * (S.t : ℝ) ≤ 1 := by
        have hr1_ge1 : (1 : ℝ) ≤ rPlus1 := by exact_mod_cast hr1
        have h1 : S.ηReal * (S.t : ℝ) / (2 * (P.b : ℝ) * (rPlus1 : ℝ)) ≤
            S.ηReal * (S.t : ℝ) / (2 * (P.b : ℝ)) := by
          apply div_le_div_of_nonneg_left (mul_nonneg hV.η_nonneg (Nat.cast_nonneg _)) (by positivity)
          nlinarith
        calc (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) * (S.t : ℝ)
            = S.ηReal * (S.t : ℝ) / (2 * (P.b : ℝ) * (rPlus1 : ℝ)) := by ring
          _ ≤ S.ηReal * (S.t : ℝ) / (2 * (P.b : ℝ)) := h1
          _ ≤ 1 := hηtb
      calc (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) * piFrobNorm π (piProj π * (A_mat - ∑ s : Fin S.t, ZHat s))
          ≤ (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) * (Real.sqrt (P.k_JL : ℝ) * ((S.t : ℝ) / P.D_Y)) :=
            mul_le_mul_of_nonneg_left hproj (by have := hV.η_nonneg; positivity)
        _ = ((S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) * (S.t : ℝ)) * (Real.sqrt (P.k_JL : ℝ) / P.D_Y) := by ring
        _ ≤ 1 * (Real.sqrt (P.k_JL : ℝ) / P.D_Y) := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = _ := one_mul _
    have h3 : piFrobNorm π ((S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * ∑ s : Fin S.t, ZHat s) -
        (1 / (rPlus1 : ℝ)) • (X_pi * V)) ≤ Real.sqrt (P.k_JL : ℝ) / P.D_Y := by
      have hop := piOp_apply_err_of_sdd S.digraph π hV.σ_pos hV.ε₀_nonneg hV.κ_pos hV.η_nonneg hbr
        (by positivity : (0 : ℝ) ≤ 1 / (P.D_Y : ℝ))
        (fun s e => S.xReal_nonneg s e) (fun s v => S.dReal_nonneg s v) V ZHat hZHat_sdd
      have hrew : (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * ∑ s : Fin S.t, ZHat s) -
          (1 / (rPlus1 : ℝ)) • (X_pi * V) =
          (1 / (rPlus1 : ℝ)) •
            ((S.ηReal / (2 * (P.b : ℝ))) • (∑ s : Fin S.t, piProj π * ZHat s) -
             ((1 : ℝ) / (P.b : ℝ)) • mmwuExpMatPi S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal * V) := by
        have hL : (S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * ∑ s : Fin S.t, ZHat s) =
            (1 / (rPlus1 : ℝ)) • ((S.ηReal / (2 * (P.b : ℝ))) • (∑ s : Fin S.t, piProj π * ZHat s)) := by
          rw [Matrix.mul_sum, smul_smul]; congr 1; ring
        have hR : (1 / (rPlus1 : ℝ)) • (X_pi * V) =
            (1 / (rPlus1 : ℝ)) • (((1 : ℝ) / (P.b : ℝ)) •
              mmwuExpMatPi S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal * V) := rfl
        rw [hL, hR, ← smul_sub]
      rw [hrew]
      have hsc : ∀ M : Matrix (Fin S.n) (Fin P.k_JL) ℝ,
          piFrobNorm π ((1 / (rPlus1 : ℝ)) • M) = (1 / (rPlus1 : ℝ)) * piFrobNorm π M := fun M => by
        unfold piFrobNorm; rw [Matrix.mul_smul, frobNorm_smul, abs_of_nonneg (by positivity)]
      rw [hsc]
      have hr1_le : (1 : ℝ) / (rPlus1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hr1
      calc (1 / (rPlus1 : ℝ)) * _
          ≤ 1 * ((S.ηReal * (S.t : ℝ) / (2 * (P.b : ℝ))) * Real.sqrt (P.k_JL : ℝ) * (1 / (P.D_Y : ℝ))) :=
            mul_le_mul hr1_le hop (frobNorm_nonneg _) (by norm_num)
        _ ≤ 1 * (1 * Real.sqrt (P.k_JL : ℝ) * (1 / (P.D_Y : ℝ))) := by
            rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hηtb (Real.sqrt_nonneg _)) (by positivity)
        _ = Real.sqrt (P.k_JL : ℝ) / P.D_Y := by ring
    have htri1 := frobNorm_sub_le (piSqrt π * T_mat)
      (piSqrt π * ((S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * A_mat)))
      (piSqrt π * ((1 / (rPlus1 : ℝ)) • (X_pi * V)))
    have htri2 := frobNorm_sub_le
      (piSqrt π * ((S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * A_mat)))
      (piSqrt π * ((S.ηReal / (2 * (P.b : ℝ) * (rPlus1 : ℝ))) • (piProj π * ∑ s : Fin S.t, ZHat s)))
      (piSqrt π * ((1 / (rPlus1 : ℝ)) • (X_pi * V)))
    simp only [← Matrix.mul_sub] at htri1 htri2
    unfold piFrobNorm at h1 h2 h3 ⊢
    have h3eq : Real.sqrt (P.k_JL : ℝ) / P.D_Y + Real.sqrt (P.k_JL : ℝ) / P.D_Y +
        Real.sqrt (P.k_JL : ℝ) / P.D_Y = 3 * Real.sqrt (P.k_JL : ℝ) / P.D_Y := by ring
    linarith only [h1, h2, h3, htri1, htri2, h3eq]
  have hX_op : piFrobNorm π ((1 / (rPlus1 : ℝ)) • (X_pi * V)) ≤ 3 := by
    have hXU_eq : piSqrt π * X_pi * piInvSqrt π =
        ((1 : ℝ) / P.b) • mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal := by
      dsimp only [X_pi]; rw [Matrix.mul_smul, Matrix.smul_mul, piSqrt_mul_mmwuExpMatPi_mul_piInvSqrt]
    have hC_bds := mmwuExpMatU_bounds S.digraph π hV.σ_pos hV.ε₀_nonneg hV.κ_pos hV.η_nonneg
      (fun s e => S.xReal_nonneg s e) (fun s v => S.dReal_nonneg s v)
    have hX_psd : (((1 : ℝ) / P.b) • mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal).PosSemidef :=
      hC_bds.1.smul (by positivity)
    have hX_le1 : ((1 : Matrix (Fin S.n) (Fin S.n) ℝ) -
        ((1 : ℝ) / P.b) • mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal).PosSemidef := by
      have h1 : (1 : Matrix (Fin S.n) (Fin S.n) ℝ) -
          ((1 : ℝ) / P.b) • mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal =
          ((1 - S.ηReal * (S.t : ℝ) / (2 * (P.b : ℝ))) • (1 : Matrix (Fin S.n) (Fin S.n) ℝ)) +
          ((1 : ℝ) / P.b) • (((S.ηReal * (S.t : ℝ) / 2) • (1 : Matrix (Fin S.n) (Fin S.n) ℝ)) -
            mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal) := by
        rw [smul_sub, smul_smul]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]; split_ifs <;> ring
      rw [h1]
      exact (Matrix.PosSemidef.one.smul (by linarith)).add (hC_bds.2.smul (by positivity))
    have hXV : piFrobNorm π (X_pi * V) ≤ piFrobNorm π V :=
      piFrobNorm_conj_le_of_psd_le_one π hXU_eq hX_psd hX_le1 V
    have hr1_le : (1 : ℝ) / (rPlus1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hr1
    unfold piFrobNorm at hXV ⊢
    rw [Matrix.mul_smul, frobNorm_smul, abs_of_nonneg (by positivity)]
    have hV_le : frobNorm (piSqrt π * V) ≤ 3 := hV_norm
    have : (1 / (rPlus1 : ℝ)) * frobNorm (piSqrt π * (X_pi * V)) ≤ 1 * 3 :=
      mul_le_mul hr1_le (hXV.trans hV_le) (frobNorm_nonneg _) (by norm_num)
    linarith
  have hT_norm_le : piFrobNorm π T_mat ≤ 3 + 3 / 64 := by
    have htri := (abs_le.mp (abs_frobNorm_sub_le (piSqrt π * T_mat)
      (piSqrt π * ((1 / (rPlus1 : ℝ)) • (X_pi * V))))).2
    rw [← Matrix.mul_sub] at htri
    have h3sk : 3 * Real.sqrt (P.k_JL : ℝ) / P.D_Y ≤ 3 / 64 := by
      have heq : 3 * Real.sqrt (P.k_JL : ℝ) / P.D_Y = 3 * (Real.sqrt (P.k_JL : ℝ) / P.D_Y) := by ring
      linarith only [hsk_le, heq]
    unfold piFrobNorm at hT_frob_err hX_op ⊢
    linarith only [htri, hT_frob_err, hX_op, h3sk]
  have hST_norm_le : piFrobNorm π (S_in + T_mat) ≤ 10 := by
    have hadd : piFrobNorm π (S_in + T_mat) ≤ piFrobNorm π S_in + piFrobNorm π T_mat := by
      unfold piFrobNorm; rw [Matrix.mul_add]; exact frobNorm_add_le _ _
    have hS_in_le : piFrobNorm π S_in ≤ 6.5 := hS_norm
    linarith only [hadd, hS_in_le, hT_norm_le]
  have hcap_entries : ∀ (col : Fin P.k_JL) (u : Fin S.n),
      |T_mat u col| * (P.D_Y : ℝ) ≤ (P.yCap : ℝ) ∧
      |S_in u col + T_mat u col| * (P.D_Y : ℝ) ≤ (P.yCap : ℝ) := by
    intro col u
    have hyCap_ge : 10 * (S.D_π : ℝ) * (P.D_Y : ℝ) ≤ (P.yCap : ℝ) := by
      have : 10 * S.D_π * P.D_Y ≤ P.yCap := by dsimp [P, mkSketchParams]; omega
      exact_mod_cast this
    have hT_sq : ∑ v : Fin S.n, π v * (T_mat v col) ^ 2 ≤ (10 : ℝ) ^ 2 := by
      have h1 : ∑ v : Fin S.n, π v * (T_mat v col) ^ 2 ≤ piFrobSq π T_mat := by
        rw [piFrobSq_eq_sum]
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j : Fin P.k_JL => (T_mat v j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ col)) (le_of_lt (π.pos v))
      unfold piFrobSq at h1; rw [← frobNorm_sq] at h1
      have hT10 : frobNorm (piSqrt π * T_mat) ≤ 10 := by unfold piFrobNorm at hT_norm_le; linarith only [hT_norm_le]
      have hsq10 : (frobNorm (piSqrt π * T_mat)) ^ 2 ≤ 10 ^ 2 :=
        sq_le_sq' (by linarith only [frobNorm_nonneg (piSqrt π * T_mat)]) hT10
      exact h1.trans hsq10
    have hST_sq : ∑ v : Fin S.n, π v * (S_in v col + T_mat v col) ^ 2 ≤ (10 : ℝ) ^ 2 := by
      have h1 : ∑ v : Fin S.n, π v * (S_in v col + T_mat v col) ^ 2 ≤ piFrobSq π (S_in + T_mat) := by
        rw [piFrobSq_eq_sum]
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j : Fin P.k_JL => (S_in v j + T_mat v j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ col)) (le_of_lt (π.pos v))
      unfold piFrobSq at h1; rw [← frobNorm_sq] at h1
      have hST10 : frobNorm (piSqrt π * (S_in + T_mat)) ≤ 10 := hST_norm_le
      have hsq10 : (frobNorm (piSqrt π * (S_in + T_mat))) ^ 2 ≤ 10 ^ 2 :=
        sq_le_sq' (by linarith only [frobNorm_nonneg (piSqrt π * (S_in + T_mat))]) hST10
      exact h1.trans hsq10
    have h1 := abs_le_of_piNormSq_le hDπ_pos π hpi_lb (fun v => T_mat v col) (by norm_num) hT_sq u
    have h2 := abs_le_of_piNormSq_le hDπ_pos π hpi_lb (fun v => S_in v col + T_mat v col) (by norm_num) hST_sq u
    exact ⟨(mul_le_mul_of_nonneg_right h1 (le_of_lt hDYr)).trans hyCap_ge,
           (mul_le_mul_of_nonneg_right h2 (le_of_lt hDYr)).trans hyCap_ge⟩
  exact ⟨fun col => ⟨(hcol_data col).1, (hcol_data col).2.1⟩, hT_frob_err, hcap_entries⟩

-- Helper: `matColLoop` exact accuracy for one Taylor step `r → r + 1`.
private theorem matColLoop_spec (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep)
    (sddRun : List ℕ × List ℕ → Output) (xs : List ℕ)
    (rPlus1 : ℕ) (hr1 : 1 ≤ rPlus1) (slice0 : ℕ)
    (vPos vNeg sPos sNeg : List ℕ)
    (hvLen : vPos.length = S.n * (mkSketchParams a S).k_JL ∧ vNeg.length = S.n * (mkSketchParams a S).k_JL)
    (hsLen : sPos.length = S.n * (mkSketchParams a S).k_JL ∧ sNeg.length = S.n * (mkSketchParams a S).k_JL)
    (hvCap : ∀ i, vPos.getD i 0 ≤ (mkSketchParams a S).yCap ∧ vNeg.getD i 0 ≤ (mkSketchParams a S).yCap)
    (hsCap : ∀ i, sPos.getD i 0 ≤ (mkSketchParams a S).yCap ∧ sNeg.getD i 0 ≤ (mkSketchParams a S).yCap)
    (hV_norm : piFrobNorm (S.probMeasure hV)
        (fun (v : Fin S.n) (j : Fin (mkSketchParams a S).k_JL) =>
          ((vPos.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ) -
           (vNeg.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ)) / (mkSketchParams a S).D_Y) ≤ 3)
    (hS_norm : piFrobNorm (S.probMeasure hV)
        (fun (v : Fin S.n) (j : Fin (mkSketchParams a S).k_JL) =>
          ((sPos.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ) -
           (sNeg.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ)) / (mkSketchParams a S).D_Y) ≤ 6.5)
    (hSDD_all : ∀ (col : Fin (mkSketchParams a S).k_JL) (s : Fin S.t),
      let P := mkSketchParams a S
      let cm := Countdown.output colMeanRem colMeanDone colMeanStep
        ((S.n, 0, P.k_JL, col.val, 0, 0), (prep.2.2.1, vPos, vNeg))
      let rIn : RhsIn := ((S.n, P.k_JL, col.val, S.D_π, cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (prep.2.2.1, vPos, vNeg))
      let I := sketchSDDInstance S s P.D_Y P.D_Y prep.1.2.2.2.1
        (fun v => rhsPosWord rIn v.val) (fun v => rhsNegWord rIn v.val)
      let sl := sliceBitOffset ((P.k_JL * S.n + (slice0 + col.val * S.t + s.val) * prep.1.2.2.2.2.1,
        prep.1.2.2.2.2.1), xs)
      let y := sddRun (Formalgo.Code.encode (Value := ℕ) I.sections, sl)
      y.1 = 1 ∧ 0 < y.2.1 ∧ ∀ hIv : I.Valid, SDDInput.accepts ⟨I, hIv⟩ y) :
    let P := mkSketchParams a S
    let π := S.probMeasure hV
    let V : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((vPos.getD (v.val * P.k_JL + j.val) 0 : ℝ) - (vNeg.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    let S_in : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((sPos.getD (v.val * P.k_JL + j.val) 0 : ℝ) - (sNeg.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    let X_pi := ((1 : ℝ) / P.b) • mmwuExpMatPi S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
    let fin := Countdown.output matColRem matColDone (matColStepFn sddRun)
      ((P.k_JL, 0, rPlus1, slice0, 0),
       ((vPos, vNeg), (List.replicate (S.n * P.k_JL) 0, List.replicate (S.n * P.k_JL) 0), (sPos, sNeg)),
       (prep, xs))
    let V_next : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((fin.2.1.2.1.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
       (fin.2.1.2.1.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    let S_out : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((fin.2.1.2.2.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
       (fin.2.1.2.2.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    fin.1.2.2.2.1 = slice0 + P.k_JL * S.t ∧ fin.1.2.2.2.2 = 0 ∧
    fin.2.1.2.1.1.length = S.n * P.k_JL ∧ fin.2.1.2.1.2.length = S.n * P.k_JL ∧
    fin.2.1.2.2.1.length = S.n * P.k_JL ∧ fin.2.1.2.2.2.length = S.n * P.k_JL ∧
    (∀ i, fin.2.1.2.1.1.getD i 0 ≤ P.yCap ∧ fin.2.1.2.1.2.getD i 0 ≤ P.yCap) ∧
    (∀ i, fin.2.1.2.2.1.getD i 0 ≤ P.yCap ∧ fin.2.1.2.2.2.getD i 0 ≤ P.yCap) ∧
    S_out = S_in + V_next ∧
    piFrobNorm π (V_next - (1 / (rPlus1 : ℝ)) • (X_pi * V)) ≤ 3 * Real.sqrt (P.k_JL : ℝ) / P.D_Y := by
  intro P π V S_in X_pi fin V_next S_out
  have hDπ_pos : 0 < S.D_π := hV.D_π_pos
  have hDζ_ge4 : 4 ≤ S.D_ζ := hV.D_ζ_ge4
  have hb_pos : 0 < P.b := by dsimp [P, mkSketchParams, SketchInstance.numSegs]; omega
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have : 1 ≤ S.D_ζ ^ 2 := by nlinarith
    have : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith
  have hDseg_pos : 0 < P.D_seg_inv := by
    dsimp [P, mkSketchParams]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) (by have := hV.n_ge2; omega)) (by omega)
  have hDY_pos : 0 < P.D_Y := by
    have hDY_ge : 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv ≤ P.D_Y := le_max_left _ _
    have : 0 < 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hk_pos) hDseg_pos
    omega
  have hden_pos : 0 < 2 * P.b * rPlus1 * S.ηDen * S.D_π :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) hr1) hV.ηDen_pos) hDπ_pos
  have hTb := matColLoop_T_bounds a C_tS d_tS S hV prep hprep sddRun xs rPlus1 hr1 slice0
    vPos vNeg sPos sNeg hvCap hV_norm hS_norm hSDD_all
  dsimp only at hTb
  obtain ⟨hcol_sr, hT_frob_err, hcap_entries⟩ := hTb
  let srOf : Fin P.k_JL → SDDColState := fun col =>
    let cm := Countdown.output colMeanRem colMeanDone colMeanStep
      ((S.n, 0, P.k_JL, col.val, 0, 0), (prep.2.2.1, vPos, vNeg))
    let rIn : RhsIn := ((S.n, P.k_JL, col.val, S.D_π, cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (prep.2.2.1, vPos, vNeg))
    let rpL := (List.range S.n).map (rhsPosWord rIn)
    let rnL := (List.range S.n).map (rhsNegWord rIn)
    Countdown.output sddColRem sddColDone (sddColStepFn sddRun)
      ((S.t, 0, slice0 + col.val * S.t, 0), (List.replicate S.n 0, List.replicate S.n 0), (rpL, rnL), (prep, xs))
  let T_mat : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v col =>
    let am := Countdown.output accMeanRem accMeanDone accMeanStep
      ((S.n, 0, 0, 0), (prep.2.2.1, (srOf col).2.1.1, (srOf col).2.1.2))
    let rawP := S.D_π * (srOf col).2.1.1.getD v.val 0 + am.1.2.2.2
    let rawN := S.D_π * (srOf col).2.1.2.getD v.val 0 + am.1.2.2.1
    let c := if rawP ≤ rawN then rawP else rawN
    let den := 2 * P.b * rPlus1 * S.ηDen * S.D_π
    ((((rawP - c) * S.ηNum) / den : ℕ) : ℝ) / P.D_Y -
    ((((rawN - c) * S.ηNum) / den : ℕ) : ℝ) / P.D_Y
  have hind : ∀ (rem colIdx : ℕ) (vnP vnN sP sN : List ℕ),
      colIdx + rem = P.k_JL →
      vnP.length = S.n * P.k_JL → vnN.length = S.n * P.k_JL →
      sP.length = S.n * P.k_JL → sN.length = S.n * P.k_JL →
      (∀ i, vnP.getD i 0 ≤ P.yCap ∧ vnN.getD i 0 ≤ P.yCap) →
      (∀ i, sP.getD i 0 ≤ P.yCap ∧ sN.getD i 0 ≤ P.yCap) →
      (∀ (v : Fin S.n) (j : Fin P.k_JL), j.val < colIdx →
        ((vnP.getD (v.val * P.k_JL + j.val) 0 : ℝ) - (vnN.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y = T_mat v j ∧
        ((sP.getD (v.val * P.k_JL + j.val) 0 : ℝ) - (sN.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y = S_in v j + T_mat v j) →
      (∀ (v : Fin S.n) (j : Fin P.k_JL), colIdx ≤ j.val →
        sP.getD (v.val * P.k_JL + j.val) 0 = sPos.getD (v.val * P.k_JL + j.val) 0 ∧
        sN.getD (v.val * P.k_JL + j.val) 0 = sNeg.getD (v.val * P.k_JL + j.val) 0) →
      let res := Countdown.run matColDone (matColStepFn sddRun) rem
        ((rem, colIdx, rPlus1, slice0 + colIdx * S.t, 0), ((vPos, vNeg), (vnP, vnN), (sP, sN)), (prep, xs))
      res.1.2.2.2.1 = slice0 + P.k_JL * S.t ∧ res.1.2.2.2.2 = 0 ∧
      res.2.1.2.1.1.length = S.n * P.k_JL ∧ res.2.1.2.1.2.length = S.n * P.k_JL ∧
      res.2.1.2.2.1.length = S.n * P.k_JL ∧ res.2.1.2.2.2.length = S.n * P.k_JL ∧
      (∀ i, res.2.1.2.1.1.getD i 0 ≤ P.yCap ∧ res.2.1.2.1.2.getD i 0 ≤ P.yCap) ∧
      (∀ i, res.2.1.2.2.1.getD i 0 ≤ P.yCap ∧ res.2.1.2.2.2.getD i 0 ≤ P.yCap) ∧
      (∀ (v : Fin S.n) (j : Fin P.k_JL),
        ((res.2.1.2.1.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
         (res.2.1.2.1.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y = T_mat v j ∧
        ((res.2.1.2.2.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
         (res.2.1.2.2.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y = S_in v j + T_mat v j) := by
    intro rem
    induction rem with
    | zero =>
      intro colIdx vnP vnN sP sN hsum hl1 hl2 hl3 hl4 hc1 hc2 hdone _
      have hc : colIdx = P.k_JL := by omega
      subst hc
      exact ⟨rfl, rfl, hl1, hl2, hl3, hl4, hc1, hc2, fun v j => hdone v j j.isLt⟩
    | succ rem ih =>
      intro colIdx vnP vnN sP sN hsum hl1 hl2 hl3 hl4 hc1 hc2 hdone hrem_s
      have hclt : colIdx < P.k_JL := by omega
      let fcol : Fin P.k_JL := ⟨colIdx, hclt⟩
      simp only [Countdown.run, matColDone, ↓reduceIte]
      have hcd := hcol_sr fcol
      set am := Countdown.output accMeanRem accMeanDone accMeanStep
        ((S.n, 0, 0, 0), (prep.2.2.1, (srOf fcol).2.1.1, (srOf fcol).2.1.2))
      set den := 2 * P.b * rPlus1 * S.ηDen * S.D_π
      have hcw_spec := colWriteLoop_spec hk_pos hDπ_pos hDY_pos hden_pos fcol
        am.1.2.2.1 am.1.2.2.2 (srOf fcol).2.1.1 (srOf fcol).2.1.2
        S.n 0 vnP vnN sP sN (by omega) hl1 hl2 hl3 hl4 (fun u _ => by
          have hs_eq := hrem_s u fcol le_rfl
          rw [hs_eq.1, hs_eq.2]
          exact hcap_entries fcol u)
      have hcw_len := colWriteLoop_preserves_len S.n
        (((S.n, 0, P.k_JL, colIdx), (S.D_π, am.1.2.2.1, am.1.2.2.2, S.ηNum, den, P.yCap)),
         (((srOf fcol).2.1.1, (srOf fcol).2.1.2), (vnP, vnN), (sP, sN)))
      have hcap_next := colWrite_getD_cap_inv P.yCap S.n
        (((S.n, 0, P.k_JL, colIdx), (S.D_π, am.1.2.2.1, am.1.2.2.2, S.ηNum, den, P.yCap)),
         (((srOf fcol).2.1.1, (srOf fcol).2.1.2), (vnP, vnN), (sP, sN))) hc1 hc2 rfl
      have hstep_eq : matColStepFn sddRun
          ((rem + 1, colIdx, rPlus1, slice0 + colIdx * S.t, 0), ((vPos, vNeg), (vnP, vnN), (sP, sN)), (prep, xs)) =
          ((rem, colIdx + 1, rPlus1, slice0 + (colIdx + 1) * S.t, 0),
           ((vPos, vNeg),
            (Countdown.run colWriteDone colWriteStep S.n
              (((S.n, 0, P.k_JL, colIdx), (S.D_π, am.1.2.2.1, am.1.2.2.2, S.ηNum, den, P.yCap)),
               (((srOf fcol).2.1.1, (srOf fcol).2.1.2), (vnP, vnN), (sP, sN)))).2.2.1,
            (Countdown.run colWriteDone colWriteStep S.n
              (((S.n, 0, P.k_JL, colIdx), (S.D_π, am.1.2.2.1, am.1.2.2.2, S.ηNum, den, P.yCap)),
               (((srOf fcol).2.1.1, (srOf fcol).2.1.2), (vnP, vnN), (sP, sN)))).2.2.2),
           (prep, xs)) := by
        unfold matColStepFn
        dsimp only
        rw [hprep.n_eq, hprep.t_eq, hprep.Dπ_eq, hprep.b_eq, hprep.k_eq, hprep.yCap_eq,
          hprep.ηNum_eq, hprep.ηDen_eq]
        have hfl0 : (srOf fcol).1.2.2.2 = 0 := hcd.2
        have hsl_n : (srOf fcol).1.2.2.1 = slice0 + (colIdx + 1) * S.t := by
          rw [hcd.1]; ring
        change ((rem + 1 - 1, colIdx + 1, rPlus1, (srOf fcol).1.2.2.1, (srOf fcol).1.2.2.2),
          ((vPos, vNeg),
           (Countdown.output colWriteRem colWriteDone colWriteStep
             (((if (srOf fcol).1.2.2.2 = 0 then S.n else 0, 0, P.k_JL, colIdx),
               (S.D_π, am.1.2.2.1, am.1.2.2.2, S.ηNum, den, P.yCap)),
              (((srOf fcol).2.1.1, (srOf fcol).2.1.2), (vnP, vnN), (sP, sN)))).2.2.1,
           (Countdown.output colWriteRem colWriteDone colWriteStep
             (((if (srOf fcol).1.2.2.2 = 0 then S.n else 0, 0, P.k_JL, colIdx),
               (S.D_π, am.1.2.2.1, am.1.2.2.2, S.ηNum, den, P.yCap)),
              (((srOf fcol).2.1.1, (srOf fcol).2.1.2), (vnP, vnN), (sP, sN)))).2.2.2),
          (prep, xs)) = _
        rw [hfl0, hsl_n, if_pos rfl, Nat.add_sub_cancel]
        rfl
      rw [hstep_eq]
      apply ih (colIdx + 1) _ _ _ _ (by omega)
        (hcw_len.1.trans hl1) (hcw_len.2.1.trans hl2) (hcw_len.2.2.1.trans hl3) (hcw_len.2.2.2.trans hl4)
        hcap_next.1 hcap_next.2
      · intro v j hj
        by_cases hje : j = fcol
        · subst hje
          have hs_eq := hrem_s v fcol le_rfl
          have h1 := hcw_spec.2.2 v (Nat.zero_le _)
          rw [hs_eq.1, hs_eq.2] at h1
          exact h1
        · have h1 := hcw_spec.1 v j hje
          rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
          exact hdone v j (by have : j.val ≠ colIdx := fun h => hje (Fin.ext h); omega)
      · intro v j hj
        have hne : j ≠ fcol := fun h => by subst h; dsimp [fcol] at hj; omega
        have h1 := hcw_spec.1 v j hne
        rw [h1.2.2.1, h1.2.2.2]
        exact hrem_s v j (by omega)
  have hfin := hind P.k_JL 0 (List.replicate (S.n * P.k_JL) 0) (List.replicate (S.n * P.k_JL) 0) sPos sNeg
    (by omega) (by simp) (by simp) hsLen.1 hsLen.2
    (fun i => by
      have h0 : (List.replicate (S.n * P.k_JL) 0).getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD]; by_cases h : i < S.n * P.k_JL <;> simp [h]
      rw [h0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩)
    hsCap
    (fun _ _ hj => by omega)
    (fun _ _ _ => ⟨rfl, rfl⟩)
  dsimp only [fin, Countdown.output, matColRem]
  rw [Nat.zero_mul, Nat.add_zero] at hfin
  refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1, hfin.2.2.2.2.2.1,
    hfin.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · ext v j
    have h := hfin.2.2.2.2.2.2.2.2 v j
    rw [Matrix.add_apply]
    dsimp only [S_out, V_next, fin, Countdown.output, matColRem]; rw [h.1, h.2]
  · have hVeq : V_next = T_mat := by
      ext v j; dsimp only [V_next, fin, Countdown.output, matColRem]
      exact (hfin.2.2.2.2.2.2.2.2 v j).1
    rw [hVeq]; exact hT_frob_err

-- Helper: `∑ j ∈ range (r + 1), (1 / j!) ≤ 3` for all `r : ℕ`.
private theorem sum_inv_factorial_le_three (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), ((Nat.factorial j : ℝ)⁻¹) ≤ 3 := by
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]; ring
  cases r with
  | zero => simp
  | succ r =>
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one]
    have hle : ∑ j ∈ Finset.range (r + 1), ((Nat.factorial (j + 1) : ℝ)⁻¹) ≤
        ∑ j ∈ Finset.range (r + 1), ((1 / 2 : ℝ) ^ j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h2j : (2 : ℝ) ^ j ≤ (Nat.factorial (j + 1) : ℝ) := by
        exact_mod_cast two_pow_le_factorial_succ j
      have h1 : ((Nat.factorial (j + 1) : ℝ)⁻¹) ≤ ((2 : ℝ) ^ j)⁻¹ :=
        inv_anti₀ (by positivity) h2j
      simpa [one_div, inv_pow] using h1
    rw [hgeom] at hle
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) := by positivity
    linarith

/-- Reusable SDD-call correctness predicate for `(sliceIdx, s, rhsPos, rhsNeg)`. -/
def sddCallOK (a : ℕ) (S : SketchInstance) (prep : SketchPreproc)
    (sddRun : List ℕ × List ℕ → Output) (xs : List ℕ)
    (sliceIdx : ℕ) (s : Fin S.t) (rhsPos rhsNeg : Fin S.n → ℕ) : Prop :=
  let P := mkSketchParams a S
  let I := sketchSDDInstance S s P.D_Y P.D_Y prep.1.2.2.2.1 rhsPos rhsNeg
  let sl := sliceBitOffset ((P.k_JL * S.n + sliceIdx * prep.1.2.2.2.2.1, prep.1.2.2.2.2.1), xs)
  let y := sddRun (Formalgo.Code.encode (Value := ℕ) I.sections, sl)
  y.1 = 1 ∧ 0 < y.2.1 ∧ ∀ hIv : I.Valid, SDDInput.accepts ⟨I, hIv⟩ y

/-- Helper: RHS pair produced by `colMeanLoop` + `rhsPosWord`/`rhsNegWord` for column `col`. -/
def colRhsOf (S : SketchInstance) (k : ℕ) (piL vPos vNeg : List ℕ) (col : Fin k) :
    (Fin S.n → ℕ) × (Fin S.n → ℕ) :=
  let cm := Countdown.output colMeanRem colMeanDone colMeanStep
    ((S.n, 0, k, col.val, 0, 0), (piL, vPos, vNeg))
  let rIn : RhsIn := ((S.n, k, col.val, S.D_π, cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (piL, vPos, vNeg))
  (fun v => rhsPosWord rIn v.val, fun v => rhsNegWord rIn v.val)

/-- Exact accuracy of `taylorLoopReg` for one segment (`d_Tay` Taylor steps). -/
private theorem taylorLoop_spec (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep)
    (sddRun : List ℕ × List ℕ → Output) (xs : List ℕ) (slice0 : ℕ)
    (yPos yNeg : List ℕ)
    (hyLen : yPos.length = S.n * (mkSketchParams a S).k_JL ∧ yNeg.length = S.n * (mkSketchParams a S).k_JL)
    (hyCap : ∀ i, yPos.getD i 0 ≤ (mkSketchParams a S).yCap ∧ yNeg.getD i 0 ≤ (mkSketchParams a S).yCap)
    (hY_norm : piFrobNorm (S.probMeasure hV)
        (fun (v : Fin S.n) (j : Fin (mkSketchParams a S).k_JL) =>
          ((yPos.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ) -
           (yNeg.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ)) / (mkSketchParams a S).D_Y) ≤ 2)
    (hSDD_tay : ∀ (r : Fin (mkSketchParams a S).d_Tay) (col : Fin (mkSketchParams a S).k_JL) (s : Fin S.t),
      let P := mkSketchParams a S
      let st_r := Countdown.run taylorDone (taylorStepFn sddRun) r.val
        ((P.d_Tay, 1, slice0, 0), ((yPos, yNeg), (yPos, yNeg)), (prep, xs))
      let rhs := colRhsOf S P.k_JL prep.2.2.1 st_r.2.1.1.1 st_r.2.1.1.2 col
      sddCallOK a S prep sddRun xs (slice0 + (r.val * P.k_JL + col.val) * S.t + s.val) s rhs.1 rhs.2) :
    let P := mkSketchParams a S
    let π := S.probMeasure hV
    let Y_in : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((yPos.getD (v.val * P.k_JL + j.val) 0 : ℝ) - (yNeg.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    let E_pi := piInvSqrt π *
      NormedSpace.exp (((1 : ℝ) / P.b) • mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal) *
      piSqrt π
    let fin := Countdown.output taylorRem taylorDone (taylorStepFn sddRun)
      ((P.d_Tay, 1, slice0, 0), ((yPos, yNeg), (yPos, yNeg)), (prep, xs))
    let S_out : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((fin.2.1.2.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
       (fin.2.1.2.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    fin.1.2.2.1 = slice0 + P.d_Tay * P.k_JL * S.t ∧ fin.1.2.2.2 = 0 ∧
    fin.2.1.2.1.length = S.n * P.k_JL ∧ fin.2.1.2.2.length = S.n * P.k_JL ∧
    fin.2.2 = (prep, xs) ∧
    piFrobNorm π (S_out - E_pi * Y_in) ≤
      (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_in +
      6 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y := by
  intro P π Y_in E_pi fin S_out
  have hb_pos : 0 < P.b := by dsimp [P, mkSketchParams, SketchInstance.numSegs]; omega
  have hDζ_ge4 : 4 ≤ S.D_ζ := hV.D_ζ_ge4
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have : 1 ≤ S.D_ζ ^ 2 := by nlinarith
    have : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith
  have hDseg_pos : 0 < P.D_seg_inv := by
    dsimp [P, mkSketchParams]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) (by have := hV.n_ge2; omega)) (by omega)
  have hDY_ge : 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv ≤ P.D_Y := le_max_left _ _
  have hDY_pos : 0 < P.D_Y := by
    have : 0 < 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hk_pos) hDseg_pos
    omega
  have hDYr : (0 : ℝ) < P.D_Y := Nat.cast_pos.mpr hDY_pos
  set X_pi := ((1 : ℝ) / P.b) • mmwuExpMatPi S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
  set X_U := ((1 : ℝ) / P.b) • mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
  have hconj : piSqrt π * X_pi * piInvSqrt π = X_U := by
    dsimp only [X_pi, X_U]; rw [Matrix.mul_smul, Matrix.smul_mul, piSqrt_mul_mmwuExpMatPi_mul_piInvSqrt]
  have hηtb := eta_t_div_two_b_le_one a S hV
  have hC_bds := mmwuExpMatU_bounds S.digraph π hV.σ_pos hV.ε₀_nonneg hV.κ_pos hV.η_nonneg
    (fun s e => S.xReal_nonneg s e) (fun s v => S.dReal_nonneg s v)
  have hX_psd : X_U.PosSemidef := hC_bds.1.smul (by positivity)
  have hX_le1 : ((1 : Matrix (Fin S.n) (Fin S.n) ℝ) - X_U).PosSemidef := by
    have h1 : (1 : Matrix (Fin S.n) (Fin S.n) ℝ) - X_U =
        ((1 - S.ηReal * (S.t : ℝ) / (2 * (P.b : ℝ))) • (1 : Matrix (Fin S.n) (Fin S.n) ℝ)) +
        ((1 : ℝ) / P.b) • (((S.ηReal * (S.t : ℝ) / 2) • (1 : Matrix (Fin S.n) (Fin S.n) ℝ)) -
          mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal) := by
      rw [smul_sub, smul_smul]; ext i j; simp only [X_U, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]; split_ifs <;> ring
    rw [h1]
    exact (Matrix.PosSemidef.one.smul (by linarith)).add (hC_bds.2.smul (by positivity))
  set δ_op : ℝ := 3 * Real.sqrt (P.k_JL : ℝ) / P.D_Y
  have hδop_bound : 2 * ((P.d_Tay + 1 : ℕ) : ℝ) * δ_op ≤ 6 / (64 : ℝ) := by
    have hsq : Real.sqrt (P.k_JL : ℝ) ≤ (P.k_JL : ℝ) := by
      have hk1 : (1 : ℝ) ≤ P.k_JL := by exact_mod_cast hk_pos
      have : (P.k_JL : ℝ) ≤ (P.k_JL : ℝ) ^ 2 := by nlinarith
      simpa [Real.sqrt_sq (Nat.cast_nonneg P.k_JL)] using Real.sqrt_le_sqrt this
    have hDY64 : 64 * ((P.d_Tay + 1 : ℕ) : ℝ) * (P.k_JL : ℝ) ≤ (P.D_Y : ℝ) := by
      have : 64 * (P.d_Tay + 1) * P.k_JL ≤ P.D_Y := by
        calc 64 * (P.d_Tay + 1) * P.k_JL = 64 * (P.d_Tay + 1) * P.k_JL * 1 := by ring
          _ ≤ 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv := Nat.mul_le_mul_left _ hDseg_pos
          _ ≤ P.D_Y := hDY_ge
      exact_mod_cast this
    dsimp only [δ_op]
    have hmul : 2 * ((P.d_Tay + 1 : ℕ) : ℝ) * (3 * Real.sqrt (P.k_JL : ℝ) / P.D_Y) =
        (6 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ)) / P.D_Y := by ring
    rw [hmul, div_le_div_iff₀ hDYr (by norm_num)]
    nlinarith
  -- Track iterate `st r := (taylorStepFn sddRun)^[r] s0` and `V r`, `S_seq r` for `r ≤ d_Tay`!
  let s0 : TaylorState := ((P.d_Tay, 1, slice0, 0), ((yPos, yNeg), (yPos, yNeg)), (prep, xs))
  let st : ℕ → TaylorState := fun r => (taylorStepFn sddRun)^[r] s0
  let V_seq : ℕ → Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun r v j =>
    (((st r).2.1.1.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
     ((st r).2.1.1.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
  let S_seq : ℕ → Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun r v j =>
    (((st r).2.1.2.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
     ((st r).2.1.2.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
  -- Operator contraction `piFrobNorm π (X_pi ^ j * Y_in) ≤ 2` for all `j : ℕ`.
  have hX_pow_le : ∀ j : ℕ, piFrobNorm π (X_pi ^ j * Y_in) ≤ 2 := by
    intro j
    have hX_op : ∀ Z : Matrix (Fin S.n) (Fin P.k_JL) ℝ, piFrobNorm π (X_pi * Z) ≤ piFrobNorm π Z :=
      piFrobNorm_conj_le_of_psd_le_one π hconj hX_psd hX_le1
    induction j with
    | zero => rw [pow_zero, Matrix.one_mul]; exact hY_norm
    | succ j ih => rw [pow_succ', Matrix.mul_assoc]; exact (hX_op _).trans ih
  -- Induct on `r ≤ d_Tay` maintaining all invariants + `hstep` for `iterative_taylor_approx_err`!
  have hind : ∀ r ≤ P.d_Tay,
      (st r).1.1 = P.d_Tay - r ∧ (st r).1.2.1 = r + 1 ∧
      (st r).1.2.2.1 = slice0 + r * P.k_JL * S.t ∧ (st r).1.2.2.2 = 0 ∧
      Countdown.run taylorDone (taylorStepFn sddRun) r s0 = st r ∧
      (st r).2.1.1.1.length = S.n * P.k_JL ∧ (st r).2.1.1.2.length = S.n * P.k_JL ∧
      (st r).2.1.2.1.length = S.n * P.k_JL ∧ (st r).2.1.2.2.length = S.n * P.k_JL ∧
      (st r).2.2 = (prep, xs) ∧
      (∀ i, (st r).2.1.1.1.getD i 0 ≤ P.yCap ∧ (st r).2.1.1.2.getD i 0 ≤ P.yCap) ∧
      (∀ i, (st r).2.1.2.1.getD i 0 ≤ P.yCap ∧ (st r).2.1.2.2.getD i 0 ≤ P.yCap) ∧
      S_seq r = ∑ j ∈ Finset.range (r + 1), V_seq j ∧
      (∀ j < r, piFrobNorm π (V_seq (j + 1) - (1 / ((j + 1 : ℕ) : ℝ)) • (X_pi * V_seq j)) ≤ δ_op) ∧
      piFrobNorm π (V_seq r) ≤ 3 ∧ piFrobNorm π (S_seq r) ≤ 6.5 := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp [st, s0], rfl, by simp [st, s0], rfl, rfl, hyLen.1, hyLen.2, hyLen.1, hyLen.2, rfl,
        hyCap, hyCap, by simp [S_seq, V_seq, st, s0], fun _ hj => by omega,
        by simpa [V_seq, st, s0] using hY_norm.trans (by norm_num),
        by simpa [S_seq, st, s0] using hY_norm.trans (by norm_num)⟩
    | succ r ih =>
      intro hr_le
      obtain ⟨hrem, hr1, hsl, hfl, hrun_r, hlv1, hlv2, hls1, hls2, hpt, hvc, hsc, hSsum, hstep_prev, hVn, hSn⟩ :=
        ih (by omega)
      have hrlt : r < P.d_Tay := by omega
      let fr : Fin P.d_Tay := ⟨r, hrlt⟩
      have hst_succ : st (r + 1) = taylorStepFn sddRun (st r) := Function.iterate_succ_apply' _ _ _
      have hmc := matColLoop_spec a C_tS d_tS S hV prep hprep sddRun xs (r + 1) (Nat.succ_pos r)
        (slice0 + r * P.k_JL * S.t) (st r).2.1.1.1 (st r).2.1.1.2 (st r).2.1.2.1 (st r).2.1.2.2
        ⟨hlv1, hlv2⟩ ⟨hls1, hls2⟩ hvc hsc hVn hSn (fun col s => by
          have h := hSDD_tay fr col s
          dsimp only [fr, sddCallOK, colRhsOf] at h ⊢
          rw [hrun_r] at h
          have hidx_eq : slice0 + (r * P.k_JL + col.val) * S.t + s.val =
              slice0 + r * P.k_JL * S.t + col.val * S.t + s.val := by ring
          rwa [← hidx_eq])
      have hstep_rw : taylorStepFn sddRun (st r) =
          let mc := Countdown.output matColRem matColDone (matColStepFn sddRun)
            ((P.k_JL, 0, r + 1, slice0 + r * P.k_JL * S.t, 0),
             ((st r).2.1.1, (List.replicate (S.n * P.k_JL) 0, List.replicate (S.n * P.k_JL) 0),
              (st r).2.1.2), (prep, xs))
          ((P.d_Tay - (r + 1), r + 2, mc.1.2.2.2.1, mc.1.2.2.2.2), (mc.2.1.2.1, mc.2.1.2.2), mc.2.2) := by
        unfold taylorStepFn; dsimp only
        rw [hrem, hr1, hsl, hfl, hlv1, hpt, hprep.k_eq]
        have : P.d_Tay - r - 1 = P.d_Tay - (r + 1) := by omega
        rw [this]
      have hmc_pt := (matColLoop_preserves sddRun P.k_JL
        ((P.k_JL, 0, r + 1, slice0 + r * P.k_JL * S.t, 0),
         ((st r).2.1.1, (List.replicate (S.n * P.k_JL) 0, List.replicate (S.n * P.k_JL) 0),
          (st r).2.1.2), (prep, xs))).2.1
      have hstep_new : ∀ j < r + 1,
          piFrobNorm π (V_seq (j + 1) - (1 / ((j + 1 : ℕ) : ℝ)) • (X_pi * V_seq j)) ≤ δ_op := by
        intro j hj
        by_cases hjr : j < r
        · exact hstep_prev j hjr
        · have heq : j = r := by omega
          subst j
          have hV_eq : V_seq (r + 1) = fun v col =>
              (((Countdown.output matColRem matColDone (matColStepFn sddRun)
                ((P.k_JL, 0, r + 1, slice0 + r * P.k_JL * S.t, 0),
                 ((st r).2.1.1, (List.replicate (S.n * P.k_JL) 0, List.replicate (S.n * P.k_JL) 0),
                  (st r).2.1.2), (prep, xs))).2.1.2.1.1.getD (v.val * P.k_JL + col.val) 0 : ℝ) -
               ((Countdown.output matColRem matColDone (matColStepFn sddRun)
                ((P.k_JL, 0, r + 1, slice0 + r * P.k_JL * S.t, 0),
                 ((st r).2.1.1, (List.replicate (S.n * P.k_JL) 0, List.replicate (S.n * P.k_JL) 0),
                  (st r).2.1.2), (prep, xs))).2.1.2.1.2.getD (v.val * P.k_JL + col.val) 0 : ℝ)) / P.D_Y := by
            ext v col; dsimp only [V_seq]; rw [hst_succ, hstep_rw]
          rw [hV_eq]
          exact hmc.2.2.2.2.2.2.2.2.2
      have hS_next : S_seq (r + 1) = ∑ j ∈ Finset.range (r + 1 + 1), V_seq j := by
        rw [Finset.sum_range_succ, ← hSsum]
        have hSeq : S_seq (r + 1) = S_seq r + V_seq (r + 1) := by
          ext v col
          have h := congr_fun (congr_fun hmc.2.2.2.2.2.2.2.2.1 v) col
          dsimp only [S_seq, V_seq]; rw [hst_succ, hstep_rw]; exact h
        exact hSeq
      -- Deduce `piFrobNorm π (V_seq (r + 1)) ≤ 3` and `piFrobNorm π (S_seq (r + 1)) ≤ 6.5` via
      -- `iterative_taylor_approx_err` at degree `r + 1`!
      have htay_r1 := iterative_taylor_approx_err π hconj hX_psd hX_le1 (r + 1) Y_in V_seq rfl
        (by positivity) hstep_new
      have hS_norm_next : piFrobNorm π (S_seq (r + 1)) ≤ 6.5 := by
        rw [hS_next]
        have htri := (abs_le.mp (abs_frobNorm_sub_le (piSqrt π * ∑ j ∈ Finset.range (r + 1 + 1), V_seq j)
          (piSqrt π * (taylorExp (r + 1) X_pi * Y_in)))).2
        rw [← Matrix.mul_sub] at htri
        have htay_norm : piFrobNorm π (taylorExp (r + 1) X_pi * Y_in) ≤ 6 := by
          unfold taylorExp
          rw [Matrix.sum_mul]
          have htri_sum : ∀ (F : ℕ → Matrix (Fin S.n) (Fin P.k_JL) ℝ) (m : ℕ),
              piFrobNorm π (∑ j ∈ Finset.range m, F j) ≤ ∑ j ∈ Finset.range m, piFrobNorm π (F j) := by
            intro F m
            induction m with
            | zero => simp [piFrobNorm, frobNorm, frobSq]
            | succ m ihm =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ]
              have : piFrobNorm π ((∑ j ∈ Finset.range m, F j) + F m) ≤
                  piFrobNorm π (∑ j ∈ Finset.range m, F j) + piFrobNorm π (F m) := by
                unfold piFrobNorm; rw [Matrix.mul_add]; exact frobNorm_add_le _ _
              linarith
          have h1 := htri_sum (fun j => ((Nat.factorial j : ℝ)⁻¹ • X_pi ^ j) * Y_in) (r + 2)
          have h2 : ∑ j ∈ Finset.range (r + 2), piFrobNorm π (((Nat.factorial j : ℝ)⁻¹ • X_pi ^ j) * Y_in) ≤
              ∑ j ∈ Finset.range (r + 2), ((Nat.factorial j : ℝ)⁻¹) * 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Matrix.smul_mul]
            unfold piFrobNorm
            rw [Matrix.mul_smul, frobNorm_smul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hX_pow_le j) (by positivity)
          rw [← Finset.sum_mul] at h2
          linarith [sum_inv_factorial_le_three (r + 1)]
        have herr_le : 2 * (((r + 1) + 1 : ℕ) : ℝ) * δ_op ≤ 6 / 64 := by
          have hr1_le : (((r + 1) + 1 : ℕ) : ℝ) ≤ ((P.d_Tay + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : r + 2 ≤ P.d_Tay + 1)
          have : 2 * (((r + 1) + 1 : ℕ) : ℝ) * δ_op ≤ 2 * ((P.d_Tay + 1 : ℕ) : ℝ) * δ_op :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1_le (by norm_num)) (by positivity)
          linarith
        unfold piFrobNorm at htay_r1 htay_norm ⊢
        linarith
      have hV_norm_next : piFrobNorm π (V_seq (r + 1)) ≤ 3 := by
        have hstep_r := hstep_new r (Nat.lt_succ_self r)
        have htri := (abs_le.mp (abs_frobNorm_sub_le (piSqrt π * V_seq (r + 1))
          (piSqrt π * ((1 / ((r + 1 : ℕ) : ℝ)) • (X_pi * V_seq r))))).2
        rw [← Matrix.mul_sub] at htri
        have hX_op_V : piFrobNorm π ((1 / ((r + 1 : ℕ) : ℝ)) • (X_pi * V_seq r)) ≤ 3 / (r + 1 : ℝ) := by
          have h1 : piFrobNorm π (X_pi * V_seq r) ≤ 3 :=
            (piFrobNorm_conj_le_of_psd_le_one π hconj hX_psd hX_le1 (V_seq r)).trans hVn
          unfold piFrobNorm at h1 ⊢
          rw [Matrix.mul_smul, frobNorm_smul, abs_of_nonneg (by positivity)]
          have h2 : (1 / ((r + 1 : ℕ) : ℝ)) * frobNorm (piSqrt π * (X_pi * V_seq r)) ≤
              (1 / ((r + 1 : ℕ) : ℝ)) * 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
          have h2_eq : (1 / ((r : ℝ) + 1)) * 3 = 3 / ((r : ℝ) + 1) := by ring
          push_cast at h2 ⊢; linarith only [h2, h2_eq]
        have hδ_small : δ_op ≤ 1 / 10 := by
          have : (2 : ℝ) * 1 * δ_op ≤ 2 * ((P.d_Tay + 1 : ℕ) : ℝ) * δ_op := by
            have : (1 : ℝ) ≤ ((P.d_Tay + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos P.d_Tay
            nlinarith [show (0 : ℝ) ≤ δ_op by positivity]
          linarith
        cases r with
        | zero =>
          have hV0 : V_seq 0 = Y_in := rfl
          have hX0 : piFrobNorm π ((1 / ((0 + 1 : ℕ) : ℝ)) • (X_pi * V_seq 0)) ≤ 2 := by
            have : (1 / ((0 + 1 : ℕ) : ℝ)) • (X_pi * V_seq 0) = X_pi ^ 1 * Y_in := by
              rw [hV0]; simp only [Nat.zero_add, Nat.cast_one, div_one, one_smul, pow_one]
            rw [this]; exact hX_pow_le 1
          unfold piFrobNorm at hX0 hstep_r ⊢; linarith
        | succ r' =>
          have h3r : (3 : ℝ) / (((r' + 1 : ℕ) : ℝ) + 1) ≤ 3 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg r'
            push_cast; linarith
          unfold piFrobNorm at hX_op_V hstep_r ⊢
          linarith only [htri, hstep_r, hX_op_V, h3r, hδ_small]
      have hrun_succ : Countdown.run taylorDone (taylorStepFn sddRun) (r + 1) s0 = st (r + 1) := by
        have hstep_run : ∀ (k : ℕ) (a0 : TaylorState),
            (Countdown.run taylorDone (taylorStepFn sddRun) k a0).1.2.2.2 = 0 →
            Countdown.run taylorDone (taylorStepFn sddRun) (k + 1) a0 =
              taylorStepFn sddRun (Countdown.run taylorDone (taylorStepFn sddRun) k a0) := by
          intro k
          induction k with
          | zero =>
            intro a0 h0
            simp only [Countdown.run, taylorDone] at h0 ⊢
            rw [if_pos h0]
          | succ k ihk =>
            intro a0 h0
            by_cases ha0 : a0.1.2.2.2 = 0
            · have h0' : (Countdown.run taylorDone (taylorStepFn sddRun) k (taylorStepFn sddRun a0)).1.2.2.2 = 0 := by
                simpa [Countdown.run, taylorDone, ha0] using h0
              have hL : Countdown.run taylorDone (taylorStepFn sddRun) (k + 2) a0 =
                  Countdown.run taylorDone (taylorStepFn sddRun) (k + 1) (taylorStepFn sddRun a0) := by
                rw [Countdown.run]; simp only [taylorDone, if_pos ha0]
              have hR : Countdown.run taylorDone (taylorStepFn sddRun) (k + 1) a0 =
                  Countdown.run taylorDone (taylorStepFn sddRun) k (taylorStepFn sddRun a0) := by
                rw [Countdown.run]; simp only [taylorDone, if_pos ha0]
              rw [hL, hR]; exact ihk (taylorStepFn sddRun a0) h0'
            · have : a0.1.2.2.2 = 0 := by simpa [Countdown.run, taylorDone, ha0] using h0
              exact absurd this ha0
        rw [hstep_run r s0 (by rw [hrun_r]; exact hfl), hrun_r, hst_succ]
      refine ⟨by rw [hst_succ, hstep_rw], by rw [hst_succ, hstep_rw],
        by rw [hst_succ, hstep_rw]; dsimp only; rw [hmc.1]; ring,
        by rw [hst_succ, hstep_rw]; exact hmc.2.1,
        hrun_succ,
        by rw [hst_succ, hstep_rw]; exact hmc.2.2.1,
        by rw [hst_succ, hstep_rw]; exact hmc.2.2.2.1,
        by rw [hst_succ, hstep_rw]; exact hmc.2.2.2.2.1,
        by rw [hst_succ, hstep_rw]; exact hmc.2.2.2.2.2.1,
        by rw [hst_succ, hstep_rw]; exact hmc_pt,
        by rw [hst_succ, hstep_rw]; exact hmc.2.2.2.2.2.2.1,
        by rw [hst_succ, hstep_rw]; exact hmc.2.2.2.2.2.2.2.1,
        hS_next, hstep_new, hV_norm_next, hS_norm_next⟩
  have hD := hind P.d_Tay le_rfl
  have hfin_eq : fin = st P.d_Tay := hD.2.2.2.2.1
  refine ⟨by rw [hfin_eq]; exact hD.2.2.1, by rw [hfin_eq]; exact hD.2.2.2.1,
    by rw [hfin_eq]; exact hD.2.2.2.2.2.2.2.1, by rw [hfin_eq]; exact hD.2.2.2.2.2.2.2.2.1,
    by rw [hfin_eq]; exact hD.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hS_eq : S_out = ∑ j ∈ Finset.range (P.d_Tay + 1), V_seq j := by
    have : S_out = S_seq P.d_Tay := by ext v j; dsimp only [S_out, S_seq]; rw [hfin_eq]
    rw [this]; exact hD.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hS_eq]
  have hit := iterative_taylor_approx_err π hconj hX_psd hX_le1 P.d_Tay Y_in V_seq rfl
    (by positivity) hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Taylor truncation error: `piFrobNorm π (taylorExp d X_pi * Y_in - E_pi * Y_in) ≤ 2/(d+1)! * ‖Y_in‖_Π`.
  have htrunc : piFrobNorm π (taylorExp P.d_Tay X_pi * Y_in - E_pi * Y_in) ≤
      (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_in := by
    have hconj_t : piSqrt π * (taylorExp P.d_Tay X_pi * Y_in - E_pi * Y_in) =
        (taylorExp P.d_Tay X_U - NormedSpace.exp X_U) * (piSqrt π * Y_in) := by
      have h1 : piSqrt π * (taylorExp P.d_Tay X_pi * Y_in) =
          taylorExp P.d_Tay X_U * (piSqrt π * Y_in) :=
        piSqrt_mul_taylorExp_conj π hconj P.d_Tay Y_in
      have h2 : piSqrt π * (E_pi * Y_in) = NormedSpace.exp X_U * (piSqrt π * Y_in) := by
        calc piSqrt π * (E_pi * Y_in)
            = (piSqrt π * piInvSqrt π) * NormedSpace.exp X_U * (piSqrt π * Y_in) := by
              dsimp only [E_pi, X_U]; simp only [Matrix.mul_assoc]
          _ = NormedSpace.exp X_U * (piSqrt π * Y_in) := by
              rw [piSqrt_mul_piInvSqrt, Matrix.one_mul]
      rw [Matrix.mul_sub, h1, h2, ← Matrix.sub_mul]
    unfold piFrobNorm
    rw [hconj_t]
    have hte : frobNorm ((NormedSpace.exp X_U - taylorExp P.d_Tay X_U) * (piSqrt π * Y_in)) ≤
        (2 / (Nat.factorial (P.d_Tay + 1) : ℝ)) * frobNorm (piSqrt π * Y_in) := by
      have h := taylorExp_error_frobNorm (C := X_U) (R := 1) (b := 1)
        hX_psd zero_le_one zero_lt_one le_rfl (by simpa using hX_le1) P.d_Tay (piSqrt π * Y_in)
      simpa using h
    have hfac := mkSketchParams_taylor_err_le a S hV
    have hsub_neg : frobNorm ((taylorExp P.d_Tay X_U - NormedSpace.exp X_U) * (piSqrt π * Y_in)) =
        frobNorm ((NormedSpace.exp X_U - taylorExp P.d_Tay X_U) * (piSqrt π * Y_in)) := by
      have : (taylorExp P.d_Tay X_U - NormedSpace.exp X_U) * (piSqrt π * Y_in) =
          -((NormedSpace.exp X_U - taylorExp P.d_Tay X_U) * (piSqrt π * Y_in)) := by
        rw [← Matrix.neg_mul, neg_sub]
      rw [this]; unfold frobNorm frobSq; congr 1
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      simp [neg_sq]
    rw [hsub_neg]
    exact hte.trans (mul_le_mul_of_nonneg_right hfac (frobNorm_nonneg _))
  have htri := frobNorm_sub_le (piSqrt π * ∑ j ∈ Finset.range (P.d_Tay + 1), V_seq j)
    (piSqrt π * (taylorExp P.d_Tay X_pi * Y_in)) (piSqrt π * (E_pi * Y_in))
  simp only [← Matrix.mul_sub] at htri
  unfold piFrobNorm at hit htrunc ⊢
  dsimp only [δ_op] at hit
  have h6eq : 2 * ((P.d_Tay + 1 : ℕ) : ℝ) * (3 * Real.sqrt (P.k_JL : ℝ) / P.D_Y) =
      6 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y := by ring
  linarith only [hit, htrunc, htri, h6eq]

-- Helper: `piProj π * E_pi = E_pi * piProj π` (commutation of centering with segment exponential).
private theorem piProj_mul_segExp {n m t : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ η : ℝ) (xs : Fin t → Fin m → ℝ) (ds : Fin t → Fin n → ℝ) (c : ℝ)
    (hC_herm : (c • mmwuExpMatU G π σ ε₀ κ η xs ds).IsHermitian) :
    let E_pi := piInvSqrt π * NormedSpace.exp (c • mmwuExpMatU G π σ ε₀ κ η xs ds) * piSqrt π
    piProj π * E_pi = E_pi * piProj π := by
  intro E_pi
  set C := mmwuExpMatU G π σ ε₀ κ η xs ds
  have hPC : projU π * (c • C) = (c • C) * projU π := by
    rw [Matrix.mul_smul, Matrix.smul_mul, (projU_mul_mmwuExpMatU G π σ ε₀ κ η xs ds).1,
      (projU_mul_mmwuExpMatU G π σ ε₀ κ η xs ds).2]
  have hcomm : projU π * NormedSpace.exp (c • C) = NormedSpace.exp (c • C) * projU π := by
    let U : Matrix (Fin n) (Fin n) ℝ := hC_herm.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
    have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hspec : c • C = U * Matrix.diagonal hC_herm.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hC_herm.spectral_theorem
    let Pt : Matrix (Fin n) (Fin n) ℝ := star U * projU π * U
    have hPtD : Pt * Matrix.diagonal hC_herm.eigenvalues =
        Matrix.diagonal hC_herm.eigenvalues * Pt := by
      have h1 : star U * (projU π * (c • C)) * U = star U * ((c • C) * projU π) * U := by rw [hPC]
      rw [hspec] at h1
      have hL : star U * (projU π * (U * Matrix.diagonal hC_herm.eigenvalues * star U)) * U =
          Pt * Matrix.diagonal hC_herm.eigenvalues := by
        dsimp only [Pt]
        calc star U * (projU π * (U * Matrix.diagonal hC_herm.eigenvalues * star U)) * U
            = (star U * projU π * U) * Matrix.diagonal hC_herm.eigenvalues * (star U * U) := by
              simp only [Matrix.mul_assoc]
          _ = (star U * projU π * U) * Matrix.diagonal hC_herm.eigenvalues := by
              rw [hUsU, Matrix.mul_one]
      have hR : star U * (U * Matrix.diagonal hC_herm.eigenvalues * star U * projU π) * U =
          Matrix.diagonal hC_herm.eigenvalues * Pt := by
        dsimp only [Pt]
        calc star U * (U * Matrix.diagonal hC_herm.eigenvalues * star U * projU π) * U
            = (star U * U) * Matrix.diagonal hC_herm.eigenvalues * (star U * projU π * U) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal hC_herm.eigenvalues * (star U * projU π * U) := by
              rw [hUsU, Matrix.one_mul]
      rw [← hL, ← hR, h1]
    have hPtE : Pt * Matrix.diagonal (fun i => Real.exp (hC_herm.eigenvalues i)) =
        Matrix.diagonal (fun i => Real.exp (hC_herm.eigenvalues i)) * Pt := by
      ext i j
      have hij := congr_fun (congr_fun hPtD i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
      by_cases h0 : Pt i j = 0
      · simp [h0]
      · have heq : hC_herm.eigenvalues j = hC_herm.eigenvalues i :=
          mul_left_cancel₀ h0 (by linarith)
        rw [heq]; ring
    rw [exp_isHermitian_spectral hC_herm]
    change projU π * (U * Matrix.diagonal (fun i => Real.exp (hC_herm.eigenvalues i)) * star U) =
      U * Matrix.diagonal (fun i => Real.exp (hC_herm.eigenvalues i)) * star U * projU π
    have hP_eq : projU π = U * Pt * star U := by
      dsimp only [Pt]
      calc projU π = (U * star U) * projU π * (U * star U) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = U * (star U * projU π * U) * star U := by simp only [Matrix.mul_assoc]
    rw [hP_eq]
    calc U * Pt * star U * (U * Matrix.diagonal (fun i => Real.exp (hC_herm.eigenvalues i)) * star U)
        = U * (Pt * (star U * U) * Matrix.diagonal (fun i => Real.exp (hC_herm.eigenvalues i))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Pt * Matrix.diagonal (fun i => Real.exp (hC_herm.eigenvalues i))) * star U := by
          rw [hUsU, Matrix.mul_one]
      _ = U * (Matrix.diagonal (fun i => Real.exp (hC_herm.eigenvalues i)) * Pt) * star U := by
          rw [hPtE]
      _ = U * (Matrix.diagonal (fun i => Real.exp (hC_herm.eigenvalues i)) * (star U * U) * Pt) * star U := by
          rw [hUsU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => Real.exp (hC_herm.eigenvalues i)) * star U * (U * Pt * star U) := by
          simp only [Matrix.mul_assoc]
  have hP_eq : piProj π = piInvSqrt π * projU π * piSqrt π := by
    rw [← piSqrt_mul_piProj_mul_piInvSqrt π, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      piInvSqrt_mul_piSqrt, Matrix.one_mul, Matrix.mul_assoc, piInvSqrt_mul_piSqrt, Matrix.mul_one]
  calc piProj π * E_pi
      = (piInvSqrt π * projU π * piSqrt π) * (piInvSqrt π * NormedSpace.exp (c • C) * piSqrt π) := by
        rw [hP_eq]
    _ = piInvSqrt π * (projU π * (piSqrt π * piInvSqrt π) * NormedSpace.exp (c • C)) * piSqrt π := by
        simp only [Matrix.mul_assoc]
    _ = piInvSqrt π * (projU π * NormedSpace.exp (c • C)) * piSqrt π := by
        rw [piSqrt_mul_piInvSqrt, Matrix.mul_one]
    _ = piInvSqrt π * (NormedSpace.exp (c • C) * projU π) * piSqrt π := by rw [hcomm]
    _ = piInvSqrt π * (NormedSpace.exp (c • C) * (piSqrt π * piInvSqrt π) * projU π) * piSqrt π := by
        rw [piSqrt_mul_piInvSqrt, Matrix.mul_one]
    _ = (piInvSqrt π * NormedSpace.exp (c • C) * piSqrt π) * (piInvSqrt π * projU π * piSqrt π) := by
        simp only [Matrix.mul_assoc]
    _ = E_pi * piProj π := by rw [← hP_eq]

-- Helper: spectral two-sided Frobenius norm bounds for `E_pi = Π⁻¹/² exp(X_U) Π¹/²` when `0 ⪯ X_U ⪯ 1`.
private theorem segExp_piFrobNorm_bounds {n k : ℕ} (π : ProbMeasure n)
    {X_U : Matrix (Fin n) (Fin n) ℝ}
    (hX_psd : X_U.PosSemidef) (hX_le1 : ((1 : Matrix (Fin n) (Fin n) ℝ) - X_U).PosSemidef)
    (Z : Matrix (Fin n) (Fin k) ℝ) :
    let E_pi := piInvSqrt π * NormedSpace.exp X_U * piSqrt π
    piFrobNorm π Z ≤ piFrobNorm π (E_pi * Z) ∧
    piFrobNorm π (E_pi * Z) ≤ 3 * piFrobNorm π Z := by
  intro E_pi
  have hHerm := hX_psd.1
  let U : Matrix (Fin n) (Fin n) ℝ := hHerm.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU_frob : ∀ M : Matrix (Fin n) (Fin k) ℝ, frobSq (U * M) = frobSq M := by
    intro M; rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose, Matrix.transpose_mul]
    have hUt : Uᵀ = star U := rfl; rw [hUt]
    calc (U * M * (Mᵀ * star U)).trace = (U * (M * Mᵀ * star U)).trace := by simp only [Matrix.mul_assoc]
      _ = (M * Mᵀ * star U * U).trace := Matrix.trace_mul_comm _ _
      _ = (M * Mᵀ).trace := by rw [Matrix.mul_assoc (M * Mᵀ), hUsU, Matrix.mul_one]
  have hUs_frob : ∀ M : Matrix (Fin n) (Fin k) ℝ, frobSq (star U * M) = frobSq M := by
    intro M; rw [← hU_frob (star U * M), ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  set W := piSqrt π * Z
  have hEW : piSqrt π * (E_pi * Z) =
      U * (Matrix.diagonal (fun i => Real.exp (hHerm.eigenvalues i)) * (star U * W)) := by
    have h1 : piSqrt π * (E_pi * Z) = NormedSpace.exp X_U * W := by
      calc piSqrt π * (E_pi * Z)
          = (piSqrt π * piInvSqrt π) * NormedSpace.exp X_U * W := by
            dsimp only [E_pi, W]; simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp X_U * W := by rw [piSqrt_mul_piInvSqrt, Matrix.one_mul]
    rw [h1, exp_isHermitian_spectral hHerm]; simp only [U, Matrix.mul_assoc]
  have heig : ∀ i : Fin n, hHerm.eigenvalues i ≤ 1 := by
    intro i
    have hspec : X_U = U * Matrix.diagonal hHerm.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hHerm.spectral_theorem
    have h1U : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * star U := by
      simp [Matrix.diagonal_one, hUU]
    have hdiag : (U * Matrix.diagonal (fun j => 1 - hHerm.eigenvalues j) * star U).PosSemidef := by
      have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - X_U =
          U * Matrix.diagonal (fun j => 1 - hHerm.eigenvalues j) * star U := by
        rw [h1U]; conv_lhs => arg 2; rw [hspec]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
      rwa [← heq]
    have hD := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := hHerm.eigenvectorUnitary))).mp hdiag
    linarith [Matrix.posSemidef_diagonal_iff.mp hD i]
  constructor
  · apply Real.sqrt_le_sqrt
    change frobSq W ≤ frobSq (piSqrt π * (E_pi * Z))
    rw [hEW, hU_frob, ← hUs_frob W]
    unfold frobSq
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hent : (Matrix.diagonal (fun r => Real.exp (hHerm.eigenvalues r)) * (star U * W)) i j =
        Real.exp (hHerm.eigenvalues i) * (star U * W) i j := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hent, mul_pow]
    have he1 : (1 : ℝ) ≤ Real.exp (hHerm.eigenvalues i) := Real.one_le_exp (hX_psd.eigenvalues_nonneg i)
    have : (1 : ℝ) ≤ (Real.exp (hHerm.eigenvalues i)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((star U * W) i j)]
  · have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hsq : frobSq (piSqrt π * (E_pi * Z)) ≤ 9 * frobSq W := by
      rw [hEW, hU_frob, ← hUs_frob W]
      unfold frobSq; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hent : (Matrix.diagonal (fun r => Real.exp (hHerm.eigenvalues r)) * (star U * W)) i j =
          Real.exp (hHerm.eigenvalues i) * (star U * W) i j := by
        simp [Matrix.mul_apply, Matrix.diagonal_apply]
      rw [hent, mul_pow]
      have he_le : Real.exp (hHerm.eigenvalues i) ≤ 3 :=
        (Real.exp_le_exp.mpr (heig i)).trans he3
      have hsq_le : (Real.exp (hHerm.eigenvalues i)) ^ 2 ≤ 9 := by
        nlinarith [Real.exp_pos (hHerm.eigenvalues i)]
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    calc piFrobNorm π (E_pi * Z)
        = Real.sqrt (frobSq (piSqrt π * (E_pi * Z))) := rfl
      _ ≤ Real.sqrt (9 * frobSq W) := Real.sqrt_le_sqrt hsq
      _ = 3 * piFrobNorm π Z := by rw [Real.sqrt_mul (by norm_num)]; norm_num; rfl

/-- Exact one-segment accuracy of `segStepFn`. -/
theorem segStep_spec (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep)
    (sddRun : List ℕ × List ℕ → Output) (xs : List ℕ) (rem slice0 : ℕ)
    (yPos yNeg : List ℕ)
    (hyLen : yPos.length = S.n * (mkSketchParams a S).k_JL ∧ yNeg.length = S.n * (mkSketchParams a S).k_JL)
    (hyCap : ∀ i, yPos.getD i 0 ≤ (mkSketchParams a S).yCap ∧ yNeg.getD i 0 ≤ (mkSketchParams a S).yCap)
    (hY_lo : (1 / 2 : ℝ) ≤ piFrobNorm (S.probMeasure hV) (piProj (S.probMeasure hV) *
        Matrix.of (fun (v : Fin S.n) (j : Fin (mkSketchParams a S).k_JL) =>
          ((yPos.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ) -
           (yNeg.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ)) / (mkSketchParams a S).D_Y)))
    (hY_hi : piFrobNorm (S.probMeasure hV)
        (fun (v : Fin S.n) (j : Fin (mkSketchParams a S).k_JL) =>
          ((yPos.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ) -
           (yNeg.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ)) / (mkSketchParams a S).D_Y) ≤ 2)
    (h1mP : piFrobNorm (S.probMeasure hV) (((1 : Matrix (Fin S.n) (Fin S.n) ℝ) - piProj (S.probMeasure hV)) *
        Matrix.of (fun (v : Fin S.n) (j : Fin (mkSketchParams a S).k_JL) =>
          ((yPos.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ) -
           (yNeg.getD (v.val * (mkSketchParams a S).k_JL + j.val) 0 : ℝ)) / (mkSketchParams a S).D_Y)) ≤
        Real.sqrt ((mkSketchParams a S).k_JL : ℝ) / (mkSketchParams a S).D_Y)
    (hSDD_seg : ∀ (r : Fin (mkSketchParams a S).d_Tay) (col : Fin (mkSketchParams a S).k_JL) (s : Fin S.t),
      let P := mkSketchParams a S
      let st_r := Countdown.run taylorDone (taylorStepFn sddRun) r.val
        ((P.d_Tay, 1, slice0, 0), ((yPos, yNeg), (yPos, yNeg)), (prep, xs))
      let rhs := colRhsOf S P.k_JL prep.2.2.1 st_r.2.1.1.1 st_r.2.1.1.2 col
      sddCallOK a S prep sddRun xs (slice0 + (r.val * P.k_JL + col.val) * S.t + s.val) s rhs.1 rhs.2) :
    let P := mkSketchParams a S
    let π := S.probMeasure hV
    let Y_in : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((yPos.getD (v.val * P.k_JL + j.val) 0 : ℝ) - (yNeg.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    let E_pi := piInvSqrt π *
      NormedSpace.exp (((1 : ℝ) / P.b) • mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal) *
      piSqrt π
    let nxt := segStepFn sddRun ((rem + 1, slice0, 0), (yPos, yNeg), (prep, xs))
    let Y_next : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((nxt.2.1.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
       (nxt.2.1.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    nxt.1.1 = rem ∧ nxt.1.2.1 = slice0 + P.d_Tay * P.k_JL * S.t ∧ nxt.1.2.2 = 0 ∧
    nxt.2.1.1.length = S.n * P.k_JL ∧ nxt.2.1.2.length = S.n * P.k_JL ∧
    nxt.2.2 = (prep, xs) ∧
    (∀ i, nxt.2.1.1.getD i 0 ≤ P.yCap ∧ nxt.2.1.2.getD i 0 ≤ P.yCap) ∧
    (1 / 2 : ℝ) ≤ piFrobNorm π (piProj π * Y_next) ∧ piFrobNorm π Y_next ≤ 2 ∧
    piFrobNorm π (((1 : Matrix (Fin S.n) (Fin S.n) ℝ) - piProj π) * Y_next) ≤ Real.sqrt (P.k_JL : ℝ) / P.D_Y ∧
    ∃ α : ℝ, 0 < α ∧
      piFrobNorm π (α • (piProj π * Y_next) - E_pi * (piProj π * Y_in)) ≤
        (17 / (32 * (P.D_seg_inv : ℝ))) * piFrobNorm π (piProj π * Y_in) := by
  intro P π Y_in E_pi nxt Y_next
  have hDπ_pos : 0 < S.D_π := hV.D_π_pos
  have hb_pos : 0 < P.b := by dsimp [P, mkSketchParams, SketchInstance.numSegs]; omega
  have hDζ_ge4 : 4 ≤ S.D_ζ := hV.D_ζ_ge4
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have : 1 ≤ S.D_ζ ^ 2 := by nlinarith
    have : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith
  have hd_ge2 : 2 ≤ P.d_Tay := by dsimp [P, mkSketchParams]; omega
  have hDseg_pos : 0 < P.D_seg_inv := by
    dsimp [P, mkSketchParams]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) (by have := hV.n_ge2; omega)) (by omega)
  have hDY_ge : 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv ≤ P.D_Y := le_max_left _ _
  have hDY_pos : 0 < P.D_Y := by
    have : 0 < 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hk_pos) hDseg_pos
    omega
  have hDYr : (0 : ℝ) < P.D_Y := Nat.cast_pos.mpr hDY_pos
  have hDsegr : (0 : ℝ) < P.D_seg_inv := Nat.cast_pos.mpr hDseg_pos
  have htay := taylorLoop_spec a C_tS d_tS S hV prep hprep sddRun xs slice0 yPos yNeg hyLen hyCap hY_hi hSDD_seg
  set tl := Countdown.output taylorRem taylorDone (taylorStepFn sddRun)
    ((P.d_Tay, 1, slice0, 0), ((yPos, yNeg), (yPos, yNeg)), (prep, xs))
  set S_out : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
    ((tl.2.1.2.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
     (tl.2.1.2.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
  have hC_bds := mmwuExpMatU_bounds S.digraph π hV.σ_pos hV.ε₀_nonneg hV.κ_pos hV.η_nonneg
    (fun s e => S.xReal_nonneg s e) (fun s v => S.dReal_nonneg s v)
  set X_U := ((1 : ℝ) / P.b) • mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
  have hX_psd : X_U.PosSemidef := hC_bds.1.smul (by positivity)
  have hX_le1 : ((1 : Matrix (Fin S.n) (Fin S.n) ℝ) - X_U).PosSemidef := by
    have hηtb := eta_t_div_two_b_le_one a S hV
    have h1 : (1 : Matrix (Fin S.n) (Fin S.n) ℝ) - X_U =
        ((1 - S.ηReal * (S.t : ℝ) / (2 * (P.b : ℝ))) • (1 : Matrix (Fin S.n) (Fin S.n) ℝ)) +
        ((1 : ℝ) / P.b) • (((S.ηReal * (S.t : ℝ) / 2) • (1 : Matrix (Fin S.n) (Fin S.n) ℝ)) -
          mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal) := by
      rw [smul_sub, smul_smul]; ext i j; simp only [X_U, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]; split_ifs <;> ring
    rw [h1]
    exact (Matrix.PosSemidef.one.smul (by linarith)).add (hC_bds.2.smul (by positivity))
  have hcomm := piProj_mul_segExp S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
    ((1 : ℝ) / P.b) hX_psd.1
  dsimp only at hcomm
  have hS_err : piFrobNorm π (piProj π * S_out - E_pi * (piProj π * Y_in)) ≤
      (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_in +
      6 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y := by
    have heq : piProj π * S_out - E_pi * (piProj π * Y_in) = piProj π * (S_out - E_pi * Y_in) := by
      dsimp only [E_pi]; rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc]
    rw [heq]
    exact (piFrobNorm_piProj_mul_le π _).trans htay.2.2.2.2.2
  have hE_bds := segExp_piFrobNorm_bounds π hX_psd hX_le1 (piProj π * Y_in)
  have hE_lo : piFrobNorm π (piProj π * Y_in) ≤ piFrobNorm π (E_pi * (piProj π * Y_in)) := hE_bds.1
  have hE_hi : piFrobNorm π (E_pi * (piProj π * Y_in)) ≤ 6 := by
    have hZ_le2 : piFrobNorm π (piProj π * Y_in) ≤ 2 := (piFrobNorm_piProj_mul_le π Y_in).trans hY_hi
    linarith only [hE_bds.2, hZ_le2]
  -- Numeric bounds on `√k / D_Y` and `(d_Tay + 1) * √k / D_Y`.
  have hsq_k : Real.sqrt (P.k_JL : ℝ) ≤ (P.k_JL : ℝ) := by
    have hk1 : (1 : ℝ) ≤ P.k_JL := by exact_mod_cast hk_pos
    have : (P.k_JL : ℝ) ≤ (P.k_JL : ℝ) ^ 2 := by nlinarith
    simpa [Real.sqrt_sq (Nat.cast_nonneg P.k_JL)] using Real.sqrt_le_sqrt this
  have hDY_r : 64 * ((P.d_Tay + 1 : ℕ) : ℝ) * (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) ≤ (P.D_Y : ℝ) := by
    exact_mod_cast hDY_ge
  have hd3 : (3 : ℝ) ≤ ((P.d_Tay + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ P.d_Tay + 1)
  have hsk_Dseg : Real.sqrt (P.k_JL : ℝ) / (P.D_Y : ℝ) ≤ 1 / (192 * (P.D_seg_inv : ℝ)) := by
    rw [div_le_div_iff₀ hDYr (by positivity)]
    have hmul : 192 * Real.sqrt (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) ≤
        64 * ((P.d_Tay + 1 : ℕ) : ℝ) * (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) := by
      calc 192 * Real.sqrt (P.k_JL : ℝ) * (P.D_seg_inv : ℝ)
          = (64 * 3) * Real.sqrt (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) := by ring
        _ ≤ (64 * ((P.d_Tay + 1 : ℕ) : ℝ)) * (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hd3 (by norm_num)) hsq_k
                (Real.sqrt_nonneg _) (by positivity))
              (le_of_lt hDsegr)
    linarith only [hmul, hDY_r]
  have hdsk_Dseg : ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / (P.D_Y : ℝ) ≤
      1 / (64 * (P.D_seg_inv : ℝ)) := by
    rw [div_le_div_iff₀ hDYr (by positivity)]
    have hmul : 64 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) ≤
        64 * ((P.d_Tay + 1 : ℕ) : ℝ) * (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_k (by positivity)) (le_of_lt hDsegr)
    have heq : ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) * (64 * (P.D_seg_inv : ℝ)) =
        64 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) := by ring
    linarith only [hmul, hDY_r, heq]
  have hDseg_ge1 : (1 : ℝ) ≤ (P.D_seg_inv : ℝ) := by exact_mod_cast hDseg_pos
  have hS_tri := abs_frobNorm_sub_le (piSqrt π * (piProj π * S_out)) (piSqrt π * (E_pi * (piProj π * Y_in)))
  rw [← Matrix.mul_sub] at hS_tri
  have hPS_lo : (1 / 4 : ℝ) ≤ piFrobNorm π (piProj π * S_out) := by
    have h1 := (abs_le.mp hS_tri).1
    have h14 : (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_in ≤ 1 / 2000 := by
      have hDseg1000 : (1000 : ℝ) ≤ P.D_seg_inv := by
        have h1000 : 1000 ≤ P.D_seg_inv := by
          have hpos : 1 ≤ P.b * S.n * S.D_ζ :=
            Nat.mul_pos (Nat.mul_pos hb_pos (by have := hV.n_ge2; omega)) (by omega)
          calc 1000 = 1000 * 1 := by ring
            _ ≤ 1000 * (P.b * S.n * S.D_ζ) := Nat.mul_le_mul_left 1000 hpos
            _ = P.D_seg_inv := by dsimp [P, mkSketchParams]; ring
        exact_mod_cast h1000
      have : 1 / (4 * (P.D_seg_inv : ℝ)) ≤ 1 / 4000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have : (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_in ≤ (1 / 4000) * 2 :=
        mul_le_mul this hY_hi (frobNorm_nonneg _) (by norm_num)
      linarith
    have h6d : 6 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y ≤ 6 / 64 := by
      have h6eq : 6 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y =
          6 * (((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y) := by ring
      have h164 : 1 / (64 * (P.D_seg_inv : ℝ)) ≤ 1 / 64 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith only [h6eq, hdsk_Dseg, h164]
    have hY_lo' : (1 / 2 : ℝ) ≤ piFrobNorm π (piProj π * Y_in) := hY_lo
    unfold piFrobNorm at hS_err hE_lo hY_lo' h14 ⊢
    linarith only [h1, hS_err, hE_lo, hY_lo', h14, h6d]
  have hPS_hi : piFrobNorm π (piProj π * S_out) ≤ 8 := by
    have h1 := (abs_le.mp hS_tri).2
    have h14 : (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_in ≤ 1 / 2 := by
      have : 1 / (4 * (P.D_seg_inv : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have : (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_in ≤ (1 / 4) * 2 :=
        mul_le_mul this hY_hi (frobNorm_nonneg _) (by norm_num)
      linarith
    have h6d : 6 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y ≤ 6 / 64 := by
      have h6eq : 6 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y =
          6 * (((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y) := by ring
      have h164 : 1 / (64 * (P.D_seg_inv : ℝ)) ≤ 1 / 64 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith only [h6eq, hdsk_Dseg, h164]
    unfold piFrobNorm at hS_err hE_hi h14 ⊢
    linarith only [h1, hS_err, hE_hi, h14, h6d]
  have hsqrtk : 8 * Real.sqrt (P.k_JL : ℝ) ≤ (P.D_Y : ℝ) := by
    have h1 : 8 * Real.sqrt (P.k_JL : ℝ) ≤ 64 * ((P.d_Tay + 1 : ℕ) : ℝ) * (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) := by
      calc 8 * Real.sqrt (P.k_JL : ℝ)
          = (8 * 1) * Real.sqrt (P.k_JL : ℝ) * 1 := by ring
        _ ≤ (64 * ((P.d_Tay + 1 : ℕ) : ℝ)) * (P.k_JL : ℝ) * (P.D_seg_inv : ℝ) :=
            mul_le_mul
              (mul_le_mul (by linarith only [hd3]) hsq_k (Real.sqrt_nonneg _) (by positivity))
              hDseg_ge1 (by norm_num) (by positivity)
    linarith only [h1, hDY_r]
  have hbig : (4 : ℝ) ≤ piFrobNorm π (piProj π * S_out) * (P.D_Y : ℝ) := by
    have h64 : (64 : ℝ) ≤ P.D_Y := by
      have : 64 ≤ P.D_Y := by
        have : 1 ≤ (P.d_Tay + 1) * P.k_JL * P.D_seg_inv :=
          Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hk_pos) hDseg_pos
        calc 64 ≤ 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv := by nlinarith
          _ ≤ P.D_Y := hDY_ge
      exact_mod_cast this
    nlinarith
  have hnm := sketchNormKeep_spec (yCap := P.yCap) hk_pos hDπ_pos hDY_pos
    (show 10 * S.D_π * P.D_Y ≤ P.yCap by dsimp only [P, mkSketchParams]; exact Nat.le_add_right _ 2)
    prep.2.2.1 tl.2.1.2.1 tl.2.1.2.2 π (fun v => by rw [hprep.piL_get v]; rfl)
    (fun v => by rw [hprep.piL_get v]; exact hV.piNum_pos v) htay.2.2.1 hsqrtk
  dsimp only at hnm
  have hnm_g := hnm.2.2.2 hbig
  set nm := sketchNormKeepFn ((S.n, P.k_JL, S.D_π, P.D_Y, P.yCap), (prep.2.2.1, tl.2.1.2.1, tl.2.1.2.2))
  have hnm_pos : 0 < nm.1.1 := by have := hnm_g.1; omega
  have hnxt_eq : nxt = ((rem, slice0 + P.d_Tay * P.k_JL * S.t, 0), nm.1.2, (prep, xs)) := by
    dsimp only [nxt, segStepFn]
    rw [hprep.n_eq, hprep.Dπ_eq, hprep.k_eq, hprep.dTay_eq, hprep.DY_eq, hprep.yCap_eq]
    have htl_pt : tl.2.2 = (prep, xs) := htay.2.2.2.2.1
    have htl_fl : tl.1.2.2.2 = 0 := htay.2.1
    have htl_sl : tl.1.2.2.1 = slice0 + P.d_Tay * P.k_JL * S.t := htay.1
    change ((rem + 1 - 1, tl.1.2.2.1, if tl.1.2.2.2 = 0 ∧ 0 < (sketchNormKeepFn
        ((S.n, P.k_JL, S.D_π, P.D_Y, P.yCap), (tl.2.2.1.2.2.1, tl.2.1.2.1, tl.2.1.2.2))).1.1 then 0 else 1),
      (sketchNormKeepFn ((S.n, P.k_JL, S.D_π, P.D_Y, P.yCap), (tl.2.2.1.2.2.1, tl.2.1.2.1, tl.2.1.2.2))).1.2,
      ((tl.2.2.1.1, (tl.2.2.1.2.1, (sketchNormKeepFn ((S.n, P.k_JL, S.D_π, P.D_Y, P.yCap),
        (tl.2.2.1.2.2.1, tl.2.1.2.1, tl.2.1.2.2))).2, tl.2.2.1.2.2.2)), tl.2.2.2)) = _
    simp only [htl_pt, htl_fl, htl_sl, Nat.add_sub_cancel, true_and]
    change ((rem, slice0 + P.d_Tay * P.k_JL * S.t, if 0 < nm.1.1 then 0 else 1),
      nm.1.2, ((prep.1, (prep.2.1, nm.2, prep.2.2.2)), xs)) = _
    rw [if_pos hnm_pos, hnm.1]
  have hcap_nxt : ∀ i, nm.1.2.1.getD i 0 ≤ P.yCap ∧ nm.1.2.2.getD i 0 ≤ P.yCap := by
    intro i
    dsimp only [nm, sketchNormKeepFn]
    constructor
    · by_cases hi : i < tl.2.1.2.1.length
      · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
        unfold cenRescalePosWord; dsimp only; split_ifs <;> omega
      · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
    · by_cases hi : i < tl.2.1.2.1.length
      · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
        unfold cenRescaleNegWord; dsimp only; split_ifs <;> omega
      · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
  have hYn_eq : Y_next = fun v j =>
      ((nm.1.2.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
       (nm.1.2.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y := by
    ext v j; dsimp only [Y_next]; rw [hnxt_eq]
  refine ⟨by rw [hnxt_eq], by rw [hnxt_eq], by rw [hnxt_eq],
    by rw [hnxt_eq]; exact hnm.2.1, by rw [hnxt_eq]; exact hnm.2.2.1,
    by rw [hnxt_eq], by rw [hnxt_eq]; exact hcap_nxt,
    by rw [hYn_eq]; exact hnm_g.2.2.2.2.2.2.2.1,
    by rw [hYn_eq]; exact hnm_g.2.2.2.2.2.2.1,
    by rw [hYn_eq]; exact hnm_g.2.2.2.2.1,
    (nm.1.1 : ℝ) / P.D_Y, div_pos (Nat.cast_pos.mpr hnm_pos) hDYr, ?_⟩
  rw [hYn_eq]
  set Y_nm : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
    ((nm.1.2.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
     (nm.1.2.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
  set α : ℝ := (nm.1.1 : ℝ) / P.D_Y
  have h1 : piFrobNorm π (α • (piProj π * Y_nm) - piProj π * S_out) ≤
      (Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π (piProj π * S_out) := by
    have heq : α • (piProj π * Y_nm) - piProj π * S_out = piProj π * (α • Y_nm - piProj π * S_out) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, piProj_mul_self]
    rw [heq]
    exact (piFrobNorm_piProj_mul_le π _).trans hnm_g.2.2.2.1
  have hY_split : piFrobNorm π Y_in ≤ piFrobNorm π (piProj π * Y_in) + Real.sqrt (P.k_JL : ℝ) / P.D_Y := by
    have hs : Y_in = piProj π * Y_in + ((1 : Matrix (Fin S.n) (Fin S.n) ℝ) - piProj π) * Y_in := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    have ht : piFrobNorm π Y_in ≤ piFrobNorm π (piProj π * Y_in) +
        piFrobNorm π (((1 : Matrix (Fin S.n) (Fin S.n) ℝ) - piProj π) * Y_in) := by
      unfold piFrobNorm
      conv_lhs => rw [hs]
      rw [Matrix.mul_add]
      exact frobNorm_add_le _ _
    have h1mP' : piFrobNorm π (((1 : Matrix (Fin S.n) (Fin S.n) ℝ) - piProj π) * Y_in) ≤
        Real.sqrt (P.k_JL : ℝ) / P.D_Y := h1mP
    linarith only [ht, h1mP']
  have htri := frobNorm_sub_le (piSqrt π * (α • (piProj π * Y_nm)))
    (piSqrt π * (piProj π * S_out)) (piSqrt π * (E_pi * (piProj π * Y_in)))
  simp only [← Matrix.mul_sub] at htri
  have hpart1 : (Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π (piProj π * S_out) ≤
      8 / (192 * (P.D_seg_inv : ℝ)) := by
    have hm := mul_le_mul hsk_Dseg hPS_hi (frobNorm_nonneg _) (by positivity)
    have heq : (1 / (192 * (P.D_seg_inv : ℝ))) * 8 = 8 / (192 * (P.D_seg_inv : ℝ)) := by ring
    linarith only [hm, heq]
  have hpart2 : (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π Y_in ≤
      (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π (piProj π * Y_in) + 1 / (192 * (P.D_seg_inv : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hY_split (by positivity : (0 : ℝ) ≤ 1 / (4 * (P.D_seg_inv : ℝ)))
    have hq : (1 / (4 * (P.D_seg_inv : ℝ))) * (Real.sqrt (P.k_JL : ℝ) / P.D_Y) ≤ 1 / (192 * (P.D_seg_inv : ℝ)) := by
      have h14 : (1 / (4 * (P.D_seg_inv : ℝ))) * (Real.sqrt (P.k_JL : ℝ) / P.D_Y) ≤
          (1 / 4) * (1 / (192 * (P.D_seg_inv : ℝ))) := by
        apply mul_le_mul _ hsk_Dseg (by positivity) (by norm_num)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hnn : (0 : ℝ) ≤ 1 / (192 * (P.D_seg_inv : ℝ)) := by positivity
      linarith only [h14, hnn]
    linarith only [hmul, hq]
  have hpart3 : 6 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y ≤
      18 / (192 * (P.D_seg_inv : ℝ)) := by
    have h6eq : 6 * ((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y =
        6 * (((P.d_Tay + 1 : ℕ) : ℝ) * Real.sqrt (P.k_JL : ℝ) / P.D_Y) := by ring
    have heq : 6 * (1 / (64 * (P.D_seg_inv : ℝ))) = 18 / (192 * (P.D_seg_inv : ℝ)) := by ring
    linarith only [h6eq, hdsk_Dseg, heq]
  have hconst_le : 27 / (192 * (P.D_seg_inv : ℝ)) ≤
      (9 / (32 * (P.D_seg_inv : ℝ))) * piFrobNorm π (piProj π * Y_in) := by
    have hY_lo' : (1 / 2 : ℝ) ≤ piFrobNorm π (piProj π * Y_in) := hY_lo
    have : 27 / (192 * (P.D_seg_inv : ℝ)) = (9 / (32 * (P.D_seg_inv : ℝ))) * (1 / 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hY_lo' (by positivity)
  have h27 : 8 / (192 * (P.D_seg_inv : ℝ)) + 1 / (192 * (P.D_seg_inv : ℝ)) +
      18 / (192 * (P.D_seg_inv : ℝ)) = 27 / (192 * (P.D_seg_inv : ℝ)) := by ring
  have h17 : (1 / (4 * (P.D_seg_inv : ℝ))) * piFrobNorm π (piProj π * Y_in) +
      (9 / (32 * (P.D_seg_inv : ℝ))) * piFrobNorm π (piProj π * Y_in) =
      (17 / (32 * (P.D_seg_inv : ℝ))) * piFrobNorm π (piProj π * Y_in) := by ring
  unfold piFrobNorm at h1 hS_err hpart1 hpart2 hpart3 hconst_le h17 ⊢
  linarith only [htri, h1, hS_err, hpart1, hpart2, hpart3, hconst_le, h27, h17]

/-! ### 8.2b Tape-Prefix Determinism for Adaptive SDD Conditioning -/

private theorem sliceBitOffset_eq_of_take_eq {off len M : ℕ} {xs1 xs2 : List ℕ}
    (hle : off + len ≤ M) (htk : xs1.take M = xs2.take M) :
    sliceBitOffset ((off, len), xs1) = sliceBitOffset ((off, len), xs2) := by
  unfold sliceBitOffset
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  dsimp only
  have hlt : off + i < M := by omega
  have hget : ∀ (l : List ℕ), l.getD (off + i) 0 = (l.take M).getD (off + i) 0 := by
    intro l
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
  rw [hget xs1, hget xs2, htk]


private theorem sddColLoop_tape_prefix (sddRun : List ℕ × List ℕ → Output)
    (prep : SketchPreproc) {M : ℕ} {xs1 xs2 : List ℕ} (htk : xs1.take M = xs2.take M) :
    ∀ (k rem s_idx sl fl : ℕ) (acc rhs : List ℕ × List ℕ),
      prep.1.2.1.1.1 * prep.1.1.1.1 + (sl + k) * prep.1.2.2.2.2.1 ≤ M →
      let r1 := Countdown.run sddColDone (sddColStepFn sddRun) k ((rem, s_idx, sl, fl), acc, rhs, (prep, xs1))
      let r2 := Countdown.run sddColDone (sddColStepFn sddRun) k ((rem, s_idx, sl, fl), acc, rhs, (prep, xs2))
      r1.1 = r2.1 ∧ r1.2.1 = r2.2.1 := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro rem s_idx sl fl acc rhs hle
    simp only [Countdown.run, sddColDone]
    split_ifs with h0
    · have hstep_le : prep.1.2.1.1.1 * prep.1.1.1.1 + sl * prep.1.2.2.2.2.1 + prep.1.2.2.2.2.1 ≤ M := by
        have : (sl + 1) * prep.1.2.2.2.2.1 ≤ (sl + (k + 1)) * prep.1.2.2.2.2.1 :=
          Nat.mul_le_mul_right _ (by omega)
        have : sl * prep.1.2.2.2.2.1 + prep.1.2.2.2.2.1 = (sl + 1) * prep.1.2.2.2.2.1 := by ring
        omega
      have hsl_eq := sliceBitOffset_eq_of_take_eq hstep_le htk
      have hst_eq : (sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs1))).1 =
            (sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs2))).1 ∧
          (sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs1))).2.1 =
            (sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs2))).2.1 := by
        unfold sddColStepFn; dsimp only; rw [hsl_eq]; exact ⟨rfl, rfl⟩
      have hnext_le : prep.1.2.1.1.1 * prep.1.1.1.1 + (sl + 1 + k) * prep.1.2.2.2.2.1 ≤ M := by
        have : sl + 1 + k = sl + (k + 1) := by omega
        rwa [this]
      have h1 := sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs1))
      have hstep1 : sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs1)) =
          ((rem - 1, s_idx + 1, sl + 1, (sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs1))).1.2.2.2),
           (sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs1))).2.1, rhs, (prep, xs1)) := rfl
      have hstep2 : sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs2)) =
          ((rem - 1, s_idx + 1, sl + 1, (sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs1))).1.2.2.2),
           (sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs1))).2.1, rhs, (prep, xs2)) := by
        have hfl_eq : (sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs1))).1.2.2.2 =
            (sddColStepFn sddRun ((rem, s_idx, sl, fl), acc, rhs, (prep, xs2))).1.2.2.2 :=
          congrArg (fun x => x.2.2.2) hst_eq.1
        rw [hfl_eq, hst_eq.2]; rfl
      rw [hstep1, hstep2]
      exact ih (rem - 1) (s_idx + 1) (sl + 1) _ _ rhs hnext_le
    · exact ⟨rfl, rfl⟩

private theorem matColLoop_tape_prefix (sddRun : List ℕ × List ℕ → Output)
    (prep : SketchPreproc) {M : ℕ} {xs1 xs2 : List ℕ} (htk : xs1.take M = xs2.take M) :
    ∀ (k rem col r1 sl fl : ℕ) (mats : (List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ)),
      prep.1.2.1.1.1 * prep.1.1.1.1 + (sl + k * prep.1.1.1.2.2) * prep.1.2.2.2.2.1 ≤ M →
      let r_1 := Countdown.run matColDone (matColStepFn sddRun) k ((rem, col, r1, sl, fl), mats, (prep, xs1))
      let r_2 := Countdown.run matColDone (matColStepFn sddRun) k ((rem, col, r1, sl, fl), mats, (prep, xs2))
      r_1.1 = r_2.1 ∧ r_1.2.1 = r_2.2.1 := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro rem col r1 sl fl mats hle
    simp only [Countdown.run, matColDone]
    split_ifs with h0
    · have ht_le : prep.1.2.1.1.1 * prep.1.1.1.1 + (sl + prep.1.1.1.2.2) * prep.1.2.2.2.2.1 ≤ M := by
        have : sl + prep.1.1.1.2.2 ≤ sl + (k + 1) * prep.1.1.1.2.2 := by
          have : prep.1.1.1.2.2 ≤ (k + 1) * prep.1.1.1.2.2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
          omega
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _).trans hle
      set cm := Countdown.output colMeanRem colMeanDone colMeanStep
        ((prep.1.1.1.1, 0, prep.1.2.1.1.1, col, 0, 0), (prep.2.2.1, mats.1.1, mats.1.2))
      set rIn : RhsIn := ((prep.1.1.1.1, prep.1.2.1.1.1, col, prep.1.1.2.1,
        cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (prep.2.2.1, mats.1.1, mats.1.2))
      set rhs : List ℕ × List ℕ :=
        ((List.range prep.1.1.1.1).map (rhsPosWord rIn),
         (List.range prep.1.1.1.1).map (rhsNegWord rIn))
      have hsd := sddColLoop_tape_prefix sddRun prep htk prep.1.1.1.2.2 prep.1.1.1.2.2 0 sl fl
        (List.replicate prep.1.1.1.1 0, List.replicate prep.1.1.1.1 0) rhs ht_le
      have hsd_p := sddColLoop_preserves sddRun prep.1.1.1.2.2
        ((prep.1.1.1.2.2, 0, sl, fl), (List.replicate prep.1.1.1.1 0, List.replicate prep.1.1.1.1 0),
         rhs, (prep, xs1))
      have hstep_eq : (matColStepFn sddRun ((rem, col, r1, sl, fl), mats, (prep, xs1))).1 =
            (matColStepFn sddRun ((rem, col, r1, sl, fl), mats, (prep, xs2))).1 ∧
          (matColStepFn sddRun ((rem, col, r1, sl, fl), mats, (prep, xs1))).2.1 =
            (matColStepFn sddRun ((rem, col, r1, sl, fl), mats, (prep, xs2))).2.1 := by
        unfold matColStepFn; dsimp only
        set sr1 := Countdown.output sddColRem sddColDone (sddColStepFn sddRun)
          ((prep.1.1.1.2.2, 0, sl, fl), (List.replicate prep.1.1.1.1 0, List.replicate prep.1.1.1.1 0),
           rhs, (prep, xs1))
        set sr2 := Countdown.output sddColRem sddColDone (sddColStepFn sddRun)
          ((prep.1.1.1.2.2, 0, sl, fl), (List.replicate prep.1.1.1.1 0, List.replicate prep.1.1.1.1 0),
           rhs, (prep, xs2))
        have hsd1 : sr1.1 = sr2.1 := hsd.1
        have hsd2 : sr1.2.1 = sr2.2.1 := hsd.2
        exact ⟨by simp only [hsd1], by simp only [hsd1, hsd2]⟩
      set s' := matColStepFn sddRun ((rem, col, r1, sl, fl), mats, (prep, xs1))
      have h1 : s' = (s'.1, s'.2.1, (prep, xs1)) := rfl
      have h2 : matColStepFn sddRun ((rem, col, r1, sl, fl), mats, (prep, xs2)) =
          (s'.1, s'.2.1, (prep, xs2)) := by
        rw [hstep_eq.1, hstep_eq.2]; rfl
      rw [h1, h2]
      have hsl_le : s'.1.2.2.2.1 ≤ sl + prep.1.1.1.2.2 := hsd_p.2.2.1
      have hnext_le : prep.1.2.1.1.1 * prep.1.1.1.1 + (s'.1.2.2.2.1 + k * prep.1.1.1.2.2) * prep.1.2.2.2.2.1 ≤ M := by
        have hadd : s'.1.2.2.2.1 + k * prep.1.1.1.2.2 ≤ sl + (k + 1) * prep.1.1.1.2.2 := by
          have : (k + 1) * prep.1.1.1.2.2 = prep.1.1.1.2.2 + k * prep.1.1.1.2.2 := by ring
          omega
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hadd) _).trans hle
      exact ih s'.1.1 s'.1.2.1 s'.1.2.2.1 s'.1.2.2.2.1 s'.1.2.2.2.2 s'.2.1 hnext_le
    · exact ⟨rfl, rfl⟩

theorem taylorLoop_tape_prefix (sddRun : List ℕ × List ℕ → Output)
    (prep : SketchPreproc) {M : ℕ} {xs1 xs2 : List ℕ} (htk : xs1.take M = xs2.take M) :
    ∀ (k rem r1 sl fl : ℕ) (mats : (List ℕ × List ℕ) × (List ℕ × List ℕ)),
      prep.1.2.1.1.1 * prep.1.1.1.1 + (sl + k * (prep.1.2.1.1.1 * prep.1.1.1.2.2)) * prep.1.2.2.2.2.1 ≤ M →
      let r_1 := Countdown.run taylorDone (taylorStepFn sddRun) k ((rem, r1, sl, fl), mats, (prep, xs1))
      let r_2 := Countdown.run taylorDone (taylorStepFn sddRun) k ((rem, r1, sl, fl), mats, (prep, xs2))
      r_1.1 = r_2.1 ∧ r_1.2.1 = r_2.2.1 := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro rem r1 sl fl mats hle
    simp only [Countdown.run, taylorDone]
    split_ifs with h0
    · have hkt_le : prep.1.2.1.1.1 * prep.1.1.1.1 +
          (sl + prep.1.2.1.1.1 * prep.1.1.1.2.2) * prep.1.2.2.2.2.1 ≤ M := by
        have : sl + prep.1.2.1.1.1 * prep.1.1.1.2.2 ≤ sl + (k + 1) * (prep.1.2.1.1.1 * prep.1.1.1.2.2) := by
          have := Nat.le_mul_of_pos_left (prep.1.2.1.1.1 * prep.1.1.1.2.2) (show 0 < k + 1 by omega); omega
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _).trans hle
      have hmc := matColLoop_tape_prefix sddRun prep htk prep.1.2.1.1.1 prep.1.2.1.1.1 0 r1 sl fl
        (mats.1, (List.replicate mats.1.1.length 0, List.replicate mats.1.1.length 0), mats.2) hkt_le
      have hmc_p := matColLoop_preserves sddRun prep.1.2.1.1.1
        ((prep.1.2.1.1.1, 0, r1, sl, fl),
         (mats.1, (List.replicate mats.1.1.length 0, List.replicate mats.1.1.length 0), mats.2), (prep, xs1))
      have hstep_eq : (taylorStepFn sddRun ((rem, r1, sl, fl), mats, (prep, xs1))).1 =
            (taylorStepFn sddRun ((rem, r1, sl, fl), mats, (prep, xs2))).1 ∧
          (taylorStepFn sddRun ((rem, r1, sl, fl), mats, (prep, xs1))).2.1 =
            (taylorStepFn sddRun ((rem, r1, sl, fl), mats, (prep, xs2))).2.1 := by
        unfold taylorStepFn; dsimp only [Countdown.output, matColRem]
        rw [hmc.1, hmc.2]; exact ⟨rfl, rfl⟩
      set s' := taylorStepFn sddRun ((rem, r1, sl, fl), mats, (prep, xs1))
      have h1 : s' = (s'.1, s'.2.1, (prep, xs1)) :=
        Prod.ext rfl (Prod.ext rfl hmc_p.2.1)
      have h2 : taylorStepFn sddRun ((rem, r1, sl, fl), mats, (prep, xs2)) =
          (s'.1, s'.2.1, (prep, xs2)) := by
        have hmc_p2 := matColLoop_preserves sddRun prep.1.2.1.1.1
          ((prep.1.2.1.1.1, 0, r1, sl, fl),
           (mats.1, (List.replicate mats.1.1.length 0, List.replicate mats.1.1.length 0), mats.2), (prep, xs2))
        exact Prod.ext hstep_eq.1.symm (Prod.ext hstep_eq.2.symm hmc_p2.2.1)
      rw [h1, h2]
      have hsl_le : s'.1.2.2.1 ≤ sl + prep.1.2.1.1.1 * prep.1.1.1.2.2 := hmc_p.2.2.1
      have hnext_le : prep.1.2.1.1.1 * prep.1.1.1.1 +
          (s'.1.2.2.1 + k * (prep.1.2.1.1.1 * prep.1.1.1.2.2)) * prep.1.2.2.2.2.1 ≤ M := by
        have hadd : s'.1.2.2.1 + k * (prep.1.2.1.1.1 * prep.1.1.1.2.2) ≤
            sl + (k + 1) * (prep.1.2.1.1.1 * prep.1.1.1.2.2) := by
          have : (k + 1) * (prep.1.2.1.1.1 * prep.1.1.1.2.2) =
              prep.1.2.1.1.1 * prep.1.1.1.2.2 + k * (prep.1.2.1.1.1 * prep.1.1.1.2.2) := by ring
          omega
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hadd) _).trans hle
      exact ih s'.1.1 s'.1.2.1 s'.1.2.2.1 s'.1.2.2.2 s'.2.1 hnext_le
    · exact ⟨rfl, rfl⟩

theorem segLoop_tape_prefix (sddRun : List ℕ × List ℕ → Output)
    (prep : SketchPreproc) {M : ℕ} {xs1 xs2 : List ℕ} (htk : xs1.take M = xs2.take M) :
    ∀ (k rem sl fl : ℕ) (ym : List ℕ × List ℕ),
      prep.1.2.1.1.1 * prep.1.1.1.1 +
        (sl + k * (prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2))) * prep.1.2.2.2.2.1 ≤ M →
      let r_1 := Countdown.run segDone (segStepFn sddRun) k ((rem, sl, fl), ym, (prep, xs1))
      let r_2 := Countdown.run segDone (segStepFn sddRun) k ((rem, sl, fl), ym, (prep, xs2))
      r_1.1 = r_2.1 ∧ r_1.2.1 = r_2.2.1 := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro rem sl fl ym hle
    simp only [Countdown.run, segDone]
    split_ifs with h0
    · have hdkt_le : prep.1.2.1.1.1 * prep.1.1.1.1 +
          (sl + prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2)) * prep.1.2.2.2.2.1 ≤ M := by
        have : sl + prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2) ≤
            sl + (k + 1) * (prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2)) := by
          have := Nat.le_mul_of_pos_left (prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2))
            (show 0 < k + 1 by omega)
          omega
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _).trans hle
      have htl := taylorLoop_tape_prefix sddRun prep htk prep.1.2.1.1.2.1 prep.1.2.1.1.2.1 1 sl fl
        (ym, ym) hdkt_le
      have htl_p := taylorLoop_preserves sddRun prep.1.2.1.1.2.1
        ((prep.1.2.1.1.2.1, 1, sl, fl), (ym, ym), (prep, xs1))
      have htl_p2 := taylorLoop_preserves sddRun prep.1.2.1.1.2.1
        ((prep.1.2.1.1.2.1, 1, sl, fl), (ym, ym), (prep, xs2))
      have hstep_eq : (segStepFn sddRun ((rem, sl, fl), ym, (prep, xs1))).1 =
            (segStepFn sddRun ((rem, sl, fl), ym, (prep, xs2))).1 ∧
          (segStepFn sddRun ((rem, sl, fl), ym, (prep, xs1))).2.1 =
            (segStepFn sddRun ((rem, sl, fl), ym, (prep, xs2))).2.1 := by
        unfold segStepFn; dsimp only [Countdown.output, taylorRem]
        simp only [htl_p.1, htl_p2.1, htl.1, htl.2]; exact ⟨trivial, trivial⟩
      have hseg_pt : ∀ xs' : List ℕ,
          (segStepFn sddRun ((rem, sl, fl), ym, (prep, xs'))).2.2 = (prep, xs') := by
        intro xs'
        have hp' := (taylorLoop_preserves sddRun prep.1.2.1.1.2.1
          ((prep.1.2.1.1.2.1, 1, sl, fl), (ym, ym), (prep, xs'))).1
        unfold segStepFn; dsimp only [Countdown.output, taylorRem]
        rw [hp']; unfold sketchNormKeepFn; dsimp only
      set s' := segStepFn sddRun ((rem, sl, fl), ym, (prep, xs1))
      have h1 : s' = (s'.1, s'.2.1, (prep, xs1)) :=
        Prod.ext rfl (Prod.ext rfl (hseg_pt xs1))
      have h2 : segStepFn sddRun ((rem, sl, fl), ym, (prep, xs2)) = (s'.1, s'.2.1, (prep, xs2)) :=
        Prod.ext hstep_eq.1.symm (Prod.ext hstep_eq.2.symm (hseg_pt xs2))
      rw [h1, h2]
      have hsl_le : s'.1.2.1 ≤ sl + prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2) := htl_p.2.1
      have hnext_le : prep.1.2.1.1.1 * prep.1.1.1.1 +
          (s'.1.2.1 + k * (prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2))) * prep.1.2.2.2.2.1 ≤ M := by
        have hadd : s'.1.2.1 + k * (prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2)) ≤
            sl + (k + 1) * (prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2)) := by
          have : (k + 1) * (prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2)) =
              prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2) +
              k * (prep.1.2.1.1.2.1 * (prep.1.2.1.1.1 * prep.1.1.1.2.2)) := by ring
          omega
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hadd) _).trans hle
      exact ih s'.1.1 s'.1.2.1 s'.1.2.2 s'.2.1 hnext_le
    · exact ⟨rfl, rfl⟩


private theorem colWrite_yCap_inv :
    ∀ (k : ℕ) (st : ColWriteState),
      (∀ w ∈ st.2.2.1.1, w ≤ st.1.2.2.2.2.2.2) → (∀ w ∈ st.2.2.1.2, w ≤ st.1.2.2.2.2.2.2) →
      (∀ w ∈ st.2.2.2.1, w ≤ st.1.2.2.2.2.2.2) → (∀ w ∈ st.2.2.2.2, w ≤ st.1.2.2.2.2.2.2) →
      let fin := Countdown.run colWriteDone colWriteStep k st
      (∀ w ∈ fin.2.2.1.1, w ≤ st.1.2.2.2.2.2.2) ∧ (∀ w ∈ fin.2.2.1.2, w ≤ st.1.2.2.2.2.2.2) ∧
      (∀ w ∈ fin.2.2.2.1, w ≤ st.1.2.2.2.2.2.2) ∧ (∀ w ∈ fin.2.2.2.2, w ≤ st.1.2.2.2.2.2.2) := by
  intro k
  induction k with
  | zero => intro st h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  | succ k ih =>
    intro st h1 h2 h3 h4
    simp only [Countdown.run, colWriteDone, ↓reduceIte]
    apply ih (colWriteStep st)
    · exact list_mem_set_le h1 (by unfold colWriteStep; dsimp only; split_ifs <;> omega)
    · exact list_mem_set_le h2 (by unfold colWriteStep; dsimp only; split_ifs <;> omega)
    · exact list_mem_set_le h3 (by unfold colWriteStep; dsimp only; split_ifs <;> omega)
    · exact list_mem_set_le h4 (by unfold colWriteStep; dsimp only; split_ifs <;> omega)

private theorem matCol_yCap_inv (sddRun : List ℕ × List ℕ → Output) :
    ∀ (k : ℕ) (st : MatColState),
      (∀ w ∈ st.2.1.2.1.1, w ≤ st.2.2.1.1.2.1.2.2.1) →
      (∀ w ∈ st.2.1.2.1.2, w ≤ st.2.2.1.1.2.1.2.2.1) →
      (∀ w ∈ st.2.1.2.2.1, w ≤ st.2.2.1.1.2.1.2.2.1) →
      (∀ w ∈ st.2.1.2.2.2, w ≤ st.2.2.1.1.2.1.2.2.1) →
      let fin := Countdown.run matColDone (matColStepFn sddRun) k st
      (∀ w ∈ fin.2.1.2.1.1, w ≤ st.2.2.1.1.2.1.2.2.1) ∧
      (∀ w ∈ fin.2.1.2.1.2, w ≤ st.2.2.1.1.2.1.2.2.1) ∧
      (∀ w ∈ fin.2.1.2.2.1, w ≤ st.2.2.1.1.2.1.2.2.1) ∧
      (∀ w ∈ fin.2.1.2.2.2, w ≤ st.2.2.1.1.2.1.2.2.1) := by
  intro k
  induction k with
  | zero => intro st h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  | succ k ih =>
    intro st h1 h2 h3 h4
    simp only [Countdown.run, matColDone]
    split_ifs with h0
    · set cm := Countdown.output colMeanRem colMeanDone colMeanStep
        ((st.2.2.1.1.1.1.1, 0, st.2.2.1.1.2.1.1.1, st.1.2.1, 0, 0),
         (st.2.2.1.2.2.1, st.2.1.1.1, st.2.1.1.2))
      set rIn : RhsIn := ((st.2.2.1.1.1.1.1, st.2.2.1.1.2.1.1.1, st.1.2.1, st.2.2.1.1.1.2.1,
        cm.1.2.2.2.2.1, cm.1.2.2.2.2.2), (st.2.2.1.2.2.1, st.2.1.1.1, st.2.1.1.2))
      set sddRes := Countdown.output sddColRem sddColDone (sddColStepFn sddRun)
        ((st.2.2.1.1.1.1.2.2, 0, st.1.2.2.2.1, st.1.2.2.2.2),
         (List.replicate st.2.2.1.1.1.1.1 0, List.replicate st.2.2.1.1.1.1.1 0),
         ((List.range st.2.2.1.1.1.1.1).map (rhsPosWord rIn),
          (List.range st.2.2.1.1.1.1.1).map (rhsNegWord rIn)), st.2.2)
      set am := Countdown.output accMeanRem accMeanDone accMeanStep
        ((st.2.2.1.1.1.1.1, 0, 0, 0), (st.2.2.1.2.2.1, sddRes.2.1.1, sddRes.2.1.2))
      set den := 2 * st.2.2.1.1.1.2.2.2 * st.1.2.2.1 * st.2.2.1.1.2.2.1.1.2.1 * st.2.2.1.1.1.2.1
      set remW := if sddRes.1.2.2.2 = 0 then st.2.2.1.1.1.1.1 else 0
      set cwIn : ColWriteState :=
        (((remW, 0, st.2.2.1.1.2.1.1.1, st.1.2.1),
          (st.2.2.1.1.1.2.1, am.1.2.2.1, am.1.2.2.2, st.2.2.1.1.2.2.1.1.1, den, st.2.2.1.1.2.1.2.2.1)),
         ((sddRes.2.1.1, sddRes.2.1.2), (st.2.1.2.1.1, st.2.1.2.1.2), (st.2.1.2.2.1, st.2.1.2.2.2)))
      have hcw := colWrite_yCap_inv remW cwIn h1 h2 h3 h4
      exact ih (matColStepFn sddRun st) hcw.1 hcw.2.1 hcw.2.2.1 hcw.2.2.2
    · exact ⟨h1, h2, h3, h4⟩

theorem taylor_yCap_inv (sddRun : List ℕ × List ℕ → Output) :
    ∀ (k : ℕ) (st : TaylorState),
      st.2.1.1.1.length = st.2.1.1.2.length →
      (∀ w ∈ st.2.1.1.1, w ≤ st.2.2.1.1.2.1.2.2.1) →
      (∀ w ∈ st.2.1.1.2, w ≤ st.2.2.1.1.2.1.2.2.1) →
      (∀ w ∈ st.2.1.2.1, w ≤ st.2.2.1.1.2.1.2.2.1) →
      (∀ w ∈ st.2.1.2.2, w ≤ st.2.2.1.1.2.1.2.2.1) →
      let fin := Countdown.run taylorDone (taylorStepFn sddRun) k st
      (∀ w ∈ fin.2.1.1.1, w ≤ st.2.2.1.1.2.1.2.2.1) ∧
      (∀ w ∈ fin.2.1.1.2, w ≤ st.2.2.1.1.2.1.2.2.1) ∧
      (∀ w ∈ fin.2.1.2.1, w ≤ st.2.2.1.1.2.1.2.2.1) ∧
      (∀ w ∈ fin.2.1.2.2, w ≤ st.2.2.1.1.2.1.2.2.1) ∧
      fin.2.1.1.1.length = st.2.1.1.1.length ∧ fin.2.1.1.2.length = st.2.1.1.2.length ∧
      fin.2.1.2.1.length = st.2.1.2.1.length ∧ fin.2.1.2.2.length = st.2.1.2.2.length := by
  intro k
  induction k with
  | zero => intro st _ h1 h2 h3 h4; exact ⟨h1, h2, h3, h4, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro st hleq h1 h2 h3 h4
    simp only [Countdown.run, taylorDone]
    split_ifs with h0
    · have hz : ∀ w ∈ List.replicate st.2.1.1.1.length 0, w ≤ st.2.2.1.1.2.1.2.2.1 :=
        fun w hw => by simp [List.mem_replicate] at hw; omega
      have hmc := matCol_yCap_inv sddRun st.2.2.1.1.2.1.1.1
        ((st.2.2.1.1.2.1.1.1, 0, st.1.2.1, st.1.2.2.1, st.1.2.2.2),
         (st.2.1.1, (List.replicate st.2.1.1.1.length 0, List.replicate st.2.1.1.1.length 0), st.2.1.2), st.2.2)
        hz hz h3 h4
      have hmp := matColLoop_preserves sddRun st.2.2.1.1.2.1.1.1
        ((st.2.2.1.1.2.1.1.1, 0, st.1.2.1, st.1.2.2.1, st.1.2.2.2),
         (st.2.1.1, (List.replicate st.2.1.1.1.length 0, List.replicate st.2.1.1.1.length 0), st.2.1.2), st.2.2)
      have hml := matColLoop_preserves_len sddRun st.2.2.1.1.2.1.1.1
        ((st.2.2.1.1.2.1.1.1, 0, st.1.2.1, st.1.2.2.1, st.1.2.2.2),
         (st.2.1.1, (List.replicate st.2.1.1.1.length 0, List.replicate st.2.1.1.1.length 0), st.2.1.2), st.2.2)
      have hleq' : (taylorStepFn sddRun st).2.1.1.1.length = (taylorStepFn sddRun st).2.1.1.2.length := by
        dsimp only [taylorStepFn, Countdown.output, matColRem]; rw [hml.1, hml.2.1]
      have hyc_eq : (taylorStepFn sddRun st).2.2.1.1.2.1.2.2.1 = st.2.2.1.1.2.1.2.2.1 := by
        dsimp only [taylorStepFn, Countdown.output, matColRem]; rw [hmp.2.1]
      have hih := ih (taylorStepFn sddRun st) hleq'
        (by rw [hyc_eq]; exact hmc.1)
        (by rw [hyc_eq]; exact hmc.2.1)
        (by rw [hyc_eq]; exact hmc.2.2.1)
        (by rw [hyc_eq]; exact hmc.2.2.2)
      rw [hyc_eq] at hih
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · exact hih.2.2.2.2.1.trans (by dsimp only [taylorStepFn, Countdown.output, matColRem]; exact hml.1.trans (by simp))
      · exact hih.2.2.2.2.2.1.trans (by dsimp only [taylorStepFn, Countdown.output, matColRem]; exact hml.2.1.trans (by simp [hleq]))
      · exact hih.2.2.2.2.2.2.1.trans (by dsimp only [taylorStepFn, Countdown.output, matColRem]; exact hml.2.2.1)
      · exact hih.2.2.2.2.2.2.2.trans (by dsimp only [taylorStepFn, Countdown.output, matColRem]; exact hml.2.2.2)
    · exact ⟨h1, h2, h3, h4, rfl, rfl, rfl, rfl⟩

theorem seg_yCap_inv (sddRun : List ℕ × List ℕ → Output) :
    ∀ (k : ℕ) (st : SegState),
      st.2.1.1.length = st.2.1.2.length →
      (∀ w ∈ st.2.1.1, w ≤ st.2.2.1.1.2.1.2.2.1) →
      (∀ w ∈ st.2.1.2, w ≤ st.2.2.1.1.2.1.2.2.1) →
      let fin := Countdown.run segDone (segStepFn sddRun) k st
      fin.2.2 = st.2.2 ∧
      fin.2.1.1.length = st.2.1.1.length ∧ fin.2.1.2.length = st.2.1.2.length ∧
      (∀ w ∈ fin.2.1.1, w ≤ st.2.2.1.1.2.1.2.2.1) ∧
      (∀ w ∈ fin.2.1.2, w ≤ st.2.2.1.1.2.1.2.2.1) := by
  intro k
  induction k with
  | zero => intro st _ h1 h2; exact ⟨rfl, rfl, rfl, h1, h2⟩
  | succ k ih =>
    intro st hleq h1 h2
    simp only [Countdown.run, segDone]
    split_ifs with h0
    · have htl_p := taylorLoop_preserves sddRun st.2.2.1.1.2.1.1.2.1
        ((st.2.2.1.1.2.1.1.2.1, 1, st.1.2.1, st.1.2.2), (st.2.1, st.2.1), st.2.2)
      have htl_l := taylorLoop_preserves_len sddRun st.2.2.1.1.2.1.1.2.1
        ((st.2.2.1.1.2.1.1.2.1, 1, st.1.2.1, st.1.2.2), (st.2.1, st.2.1), st.2.2)
      have hst_pt : (segStepFn sddRun st).2.2 = st.2.2 := by
        unfold segStepFn; dsimp only [Countdown.output, taylorRem]
        rw [htl_p.1]; unfold sketchNormKeepFn; dsimp only
      have hlen1 : (segStepFn sddRun st).2.1.1.length = st.2.1.1.length := by
        unfold segStepFn sketchNormKeepFn; dsimp only [Countdown.output, taylorRem]
        simp [htl_l.1]
      have hlen2 : (segStepFn sddRun st).2.1.2.length = st.2.1.2.length := by
        unfold segStepFn sketchNormKeepFn; dsimp only [Countdown.output, taylorRem]
        simp [htl_l.1, hleq]
      have hcap1 : ∀ w ∈ (segStepFn sddRun st).2.1.1, w ≤ st.2.2.1.1.2.1.2.2.1 := by
        intro w hw; unfold segStepFn sketchNormKeepFn at hw
        simp only [List.mem_map, List.mem_range] at hw
        obtain ⟨idx, _, rfl⟩ := hw; unfold cenRescalePosWord; dsimp only; split_ifs <;> omega
      have hcap2 : ∀ w ∈ (segStepFn sddRun st).2.1.2, w ≤ st.2.2.1.1.2.1.2.2.1 := by
        intro w hw; unfold segStepFn sketchNormKeepFn at hw
        simp only [List.mem_map, List.mem_range] at hw
        obtain ⟨idx, _, rfl⟩ := hw; unfold cenRescaleNegWord; dsimp only; split_ifs <;> omega
      have hih := ih (segStepFn sddRun st) (by rw [hlen1, hlen2, hleq])
        (by rw [hst_pt]; exact hcap1) (by rw [hst_pt]; exact hcap2)
      rw [hst_pt] at hih
      exact ⟨hih.1, hih.2.1.trans hlen1, hih.2.2.1.trans hlen2, hih.2.2.2.1, hih.2.2.2.2⟩
    · exact ⟨rfl, rfl, rfl, h1, h2⟩

-- Helper: Level-1 (`sddColStepRegion`) per-step cost bound.
private theorem sddColStep_cost_le (a C_tS d_tS C_cS d_cS : ℕ)
    (sddRun : List ℕ × List ℕ → Output) (R_sdd : VerifiedRegion sddRun)
    (hSDD_cost : ∀ (I : SDDInput) (sl : List ℕ),
      R_sdd.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), sl) ≤
        C_cS * (PublicInput.size I + sl.length + 1) * (logScale I) ^ d_cS)
    (x : SketchInput) (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS x.1 prep) :
    let S := x.1; let L := logScale x; let P := mkSketchParams a S
    let C_logS : ℕ := 12000000000 * (a + 12) + 2100
    let C_it : ℕ := 4000000000 * (a + 12) + 500
    let C_sl : ℕ := C_tS * (C_it + 1) * C_logS ^ d_tS
    let C_sddSt : ℕ := C_cS * (C_it + 1 + C_sl + 1) * C_logS ^ d_cS + 6 * C_sl + 200
    ∀ st : SDDColState,
      st.2.2.2.1 = prep ∧ st.1.2.1 < S.t ∧
      (∀ v : Fin S.n, st.2.2.1.1.getD v.val 0 ≤ 2 * S.D_π * S.D_π * P.yCap ∧
        st.2.2.1.2.getD v.val 0 ≤ 2 * S.D_π * S.D_π * P.yCap) →
      (sddColStepRegion sddRun R_sdd).plan.cost st ≤
        C_sddSt * (S.n + S.m + 1) * L ^ (d_tS + d_cS + 2) := by
  intro S L P C_logS C_it C_sl C_sddSt st ⟨hp_eq, hs_lt, hrhs_b⟩
  change SketchPreprocSpec a C_tS d_tS S prep at hprep
  have hV : S.Valid := x.2
  have hL1 : 1 ≤ L := by change 1 ≤ Nat.clog 2 S.R + 1; omega
  have hpb := sketchParams_poly_bounds a C_tS d_tS x
  dsimp only at hpb
  have hIt_raw : 2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2 ≤
      C_it * L := hpb.2.2.2.2.2.2.2.1
  have hIt1 : (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2) + 1 ≤
      (C_it + 1) * L := by
    have hdist : (C_it + 1) * L = C_it * L + L := by ring
    omega
  have hLog_raw : Nat.clog 2 (sketchSDDRBound S.n S.m S.D_π S.sddDM
      (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
      (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
      (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d) S.xMaxNum S.dMaxNum P.D_Y P.yCap
      (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2)) + 1 ≤
      C_logS * L := hpb.2.2.2.2.2.2.2.2.2
  have hsl_le : prep.1.2.2.2.2.1 ≤ C_sl * (S.n + S.m + 1) * L ^ (d_tS + 1) := by
    rw [hprep.sddSliceLen_eq]
    have h2 : (Nat.clog 2 (sketchSDDRBound S.n S.m S.D_π S.sddDM
        (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
        (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
        (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d) S.xMaxNum S.dMaxNum P.D_Y P.yCap
        (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2)) + 1) ^ d_tS ≤
        C_logS ^ d_tS * L ^ d_tS := by
      calc _ ≤ (C_logS * L) ^ d_tS := Nat.pow_le_pow_left hLog_raw d_tS
        _ = C_logS ^ d_tS * L ^ d_tS := mul_pow _ _ _
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left C_tS (Nat.mul_le_mul_left (S.n + S.m + 1) hIt1)) h2
    calc _ ≤ C_tS * ((S.n + S.m + 1) * ((C_it + 1) * L)) * (C_logS ^ d_tS * L ^ d_tS) := h3
      _ = C_sl * (S.n + S.m + 1) * L ^ (d_tS + 1) := by dsimp [C_sl]; rw [pow_succ']; ring
  let fs : Fin S.t := ⟨st.1.2.1, hs_lt⟩
  let rP : Fin S.n → ℕ := fun v => st.2.2.1.1.getD v.val 0
  let rN : Fin S.n → ℕ := fun v => st.2.2.1.2.getD v.val 0
  have hIv := sketchSDDInstance_uncond_valid a C_tS d_tS S hV fs rP rN hrhs_b
  dsimp only at hIv
  let I_sdd := sketchSDDInstance S fs P.D_Y P.D_Y prep.1.2.2.2.1 rP rN
  have hI_val : I_sdd.Valid := by dsimp [I_sdd]; rw [hprep.sddIters_eq]; exact hIv.1
  have hI_Rle : I_sdd.R ≤ sketchSDDRBound S.n S.m S.D_π S.sddDM
      (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
      (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
      (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d) S.xMaxNum S.dMaxNum P.D_Y P.yCap
      (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2) := by
    dsimp [I_sdd]; rw [hprep.sddIters_eq]; exact hIv.2.1
  have hemit := sketchSDDEmit_eq S fs P.D_Y P.D_Y prep.1.2.2.2.1 rP rN
    st.2.2.1.1 st.2.2.1.2 (fun _ => rfl) (fun _ => rfl)
  set sl := sliceBitOffset ((prep.1.2.1.1.1 * prep.1.1.1.1 + st.1.2.2.1 * prep.1.2.2.2.2.1,
    prep.1.2.2.2.2.1), st.2.2.2.2)
  have hsl_len : sl.length = prep.1.2.2.2.2.1 := sliceBitOffset_length _ _ _
  have hR_c := hSDD_cost ⟨I_sdd, hI_val⟩ sl
  have hlogI : logScale (⟨I_sdd, hI_val⟩ : SDDInput) ≤ C_logS * L := by
    change Nat.clog 2 I_sdd.R + 1 ≤ _
    exact (Nat.add_le_add_right (Nat.clog_mono_right 2 hI_Rle) 1).trans hLog_raw
  have hpowI : (logScale (⟨I_sdd, hI_val⟩ : SDDInput)) ^ d_cS ≤ C_logS ^ d_cS * L ^ d_cS := by
    calc _ ≤ (C_logS * L) ^ d_cS := Nat.pow_le_pow_left hlogI d_cS
      _ = C_logS ^ d_cS * L ^ d_cS := mul_pow _ _ _
  have hszI : PublicInput.size (⟨I_sdd, hI_val⟩ : SDDInput) ≤ (C_it + 1) * (S.n + S.m + 1) * L ^ (d_tS + 1) := by
    change (S.n + S.m + 1) * (prep.1.2.2.2.1 + 1) ≤ _
    have hit1 : prep.1.2.2.2.1 + 1 ≤ (C_it + 1) * L := by rw [hprep.sddIters_eq]; exact hIt1
    have hLpow : L ≤ L ^ (d_tS + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hL1 (Nat.succ_pos d_tS)
    calc (S.n + S.m + 1) * (prep.1.2.2.2.1 + 1)
        ≤ (S.n + S.m + 1) * ((C_it + 1) * L) := Nat.mul_le_mul_left _ hit1
      _ = (C_it + 1) * (S.n + S.m + 1) * L := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hLpow
  have hsum_sz : PublicInput.size (⟨I_sdd, hI_val⟩ : SDDInput) + sl.length + 1 ≤
      (C_it + 1 + C_sl + 1) * (S.n + S.m + 1) * L ^ (d_tS + 1) := by
    rw [hsl_len]
    have h1 : 1 ≤ (S.n + S.m + 1) * L ^ (d_tS + 1) := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hL1)
    have : (C_it + 1 + C_sl + 1) * (S.n + S.m + 1) * L ^ (d_tS + 1) =
        (C_it + 1) * (S.n + S.m + 1) * L ^ (d_tS + 1) +
        C_sl * (S.n + S.m + 1) * L ^ (d_tS + 1) + (S.n + S.m + 1) * L ^ (d_tS + 1) := by ring
    omega
  have hRsdd_b : R_sdd.plan.cost (Formalgo.Code.encode (Value := ℕ) I_sdd.sections, sl) ≤
      (C_cS * (C_it + 1 + C_sl + 1) * C_logS ^ d_cS) * (S.n + S.m + 1) * L ^ (d_tS + d_cS + 2) := by
    have hLp : L ^ (d_tS + 1 + d_cS) ≤ L ^ (d_tS + d_cS + 2) :=
      Nat.pow_le_pow_right hL1 (by omega)
    calc R_sdd.plan.cost _
        ≤ C_cS * (PublicInput.size (⟨I_sdd, hI_val⟩ : SDDInput) + sl.length + 1) *
            (logScale (⟨I_sdd, hI_val⟩ : SDDInput)) ^ d_cS := hR_c
      _ ≤ C_cS * ((C_it + 1 + C_sl + 1) * (S.n + S.m + 1) * L ^ (d_tS + 1)) *
            (C_logS ^ d_cS * L ^ d_cS) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hsum_sz) hpowI
      _ = (C_cS * (C_it + 1 + C_sl + 1) * C_logS ^ d_cS) * (S.n + S.m + 1) * L ^ (d_tS + 1 + d_cS) := by
          rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hLp
  set eIn : SEmitIn :=
    (((prep.1.1.1.1, prep.1.1.1.2.1, prep.1.2.2.1.1.2.2,
       prep.1.1.2.1 * prep.1.1.2.1 * prep.1.2.1.2.1, prep.1.2.1.2.1, prep.1.2.2.2.1, st.1.2.1),
      (prep.1.2.2.1.2.1, prep.1.2.2.1.2.2.1, prep.1.2.2.1.2.2.2)),
     (prep.2.1, st.2.2.1.1, st.2.2.1.2))
  have hem_c := sketchSDDEmitKeepRegion_cost eIn
  have hsl_c := skSliceOffTabReg_cost
    ((prep.1.2.1.1.1 * prep.1.1.1.1 + st.1.2.2.1 * prep.1.2.2.2.2.1, prep.1.2.2.2.2.1), st.2.2.2.2)
  have hadd_c : ∀ (remAdd : ℕ) (stA : AccAddState), remAdd ≤ S.n →
      Countdown.charge accAddDone accAddStep (fun _ => 1) remAdd stA ≤ 3 * S.n + 1 := by
    intro remAdd stA hr
    have := countdown_charge_le_const_one' accAddDone accAddStep remAdd stA; omega
  have hemit' : (List.range (sEmitLen eIn)).map (sEmitWord eIn) =
      Formalgo.Code.encode (Value := ℕ) I_sdd.sections := by
    dsimp only [eIn, sEmitLen, sEmitWord, I_sdd]
    rw [hprep.n_eq, hprep.m_eq, hprep.sddDM_eq, hprep.Dπ_eq, hprep.DY_eq,
      hprep.gScaleP_eq, hprep.gScaleD_eq, hprep.wScale_eq, hprep.raw_eq]
    exact hemit
  have hsl_eq : (List.range prep.1.2.2.2.2.1).map
      (skSliceOffWord ((prep.1.2.1.1.1 * prep.1.1.1.1 + st.1.2.2.1 * prep.1.2.2.2.2.1,
        prep.1.2.2.2.2.1), st.2.2.2.2)) = sl := by
    dsimp only [sl]; unfold sliceBitOffset skSliceOffWord; rfl
  dsimp only [sddColStepRegion, VerifiedRegion.congr, VerifiedRegion.thenDo, VerifiedRegion.first,
    VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo, Algorithm.first, Algorithm.act,
    accAddLoopReg, VerifiedRegion.countdown, Countdown.metered, accAddRem, skSliceOffLen]
  rw [hp_eq]
  dsimp only [eIn] at hemit' hem_c
  rw [hemit', hsl_eq, hem_c, hsl_c]
  dsimp only
  rw [hprep.n_eq, hprep.m_eq]
  have hacc_cost : accAddStepReg.plan.cost = fun _ => 1 := rfl
  rw [hacc_cost]
  have hLp1 : L ^ (d_tS + 1) ≤ L ^ (d_tS + d_cS + 2) := Nat.pow_le_pow_right hL1 (by omega)
  have hLp0 : 1 ≤ L ^ (d_tS + d_cS + 2) := Nat.one_le_pow _ _ hL1
  set yS := sddRun (Formalgo.Code.encode (Value := ℕ) I_sdd.sections, sl)
  set remA := if yS.1 = 1 then (if 0 < yS.2.1 then S.n else 0) else 0
  set stA : AccAddState :=
    ((remA, 0, yS.2.1, prep.1.2.1.2.1, prep.1.2.1.2.2.2), st.2.1, yS.2.2.2)
  have hadd_ok : Countdown.charge accAddDone accAddStep (fun _ => 1) remA stA ≤ 3 * S.n + 1 :=
    hadd_c remA stA (by dsimp only [remA]; split_ifs <;> omega)
  have h6sl : 6 * prep.1.2.2.2.2.1 ≤ (6 * C_sl) * (S.n + S.m + 1) * L ^ (d_tS + d_cS + 2) := by
    calc 6 * prep.1.2.2.2.2.1 ≤ 6 * (C_sl * (S.n + S.m + 1) * L ^ (d_tS + 1)) := Nat.mul_le_mul_left 6 hsl_le
      _ = (6 * C_sl) * (S.n + S.m + 1) * L ^ (d_tS + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hLp1
  have h200 : 6 * (11 + 4 * S.n + 4 * S.m) + 4 + 4 + (3 * S.n + 1) + 20 ≤
      200 * (S.n + S.m + 1) * L ^ (d_tS + d_cS + 2) := by
    have : 6 * (11 + 4 * S.n + 4 * S.m) + 4 + 4 + (3 * S.n + 1) + 20 ≤ 200 * (S.n + S.m + 1) := by omega
    exact this.trans (Nat.le_mul_of_pos_right _ hLp0)
  have hdist : C_sddSt * (S.n + S.m + 1) * L ^ (d_tS + d_cS + 2) =
      (C_cS * (C_it + 1 + C_sl + 1) * C_logS ^ d_cS) * (S.n + S.m + 1) * L ^ (d_tS + d_cS + 2) +
      (6 * C_sl) * (S.n + S.m + 1) * L ^ (d_tS + d_cS + 2) +
      200 * (S.n + S.m + 1) * L ^ (d_tS + d_cS + 2) := by dsimp [C_sddSt]; ring
  omega

-- Helper: Level-2 (`matColStepRegion`) per-step cost bound.
private theorem matColStep_cost_le (a C_tS d_tS C_cS d_cS : ℕ)
    (sddRun : List ℕ × List ℕ → Output) (R_sdd : VerifiedRegion sddRun)
    (hSDD_cost : ∀ (I : SDDInput) (sl : List ℕ),
      R_sdd.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), sl) ≤
        C_cS * (PublicInput.size I + sl.length + 1) * (logScale I) ^ d_cS)
    (x : SketchInput) (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS x.1 prep) :
    let S := x.1; let L := logScale x; let P := mkSketchParams a S
    let C_logS : ℕ := 12000000000 * (a + 12) + 2100
    let C_it : ℕ := 4000000000 * (a + 12) + 500
    let C_sl : ℕ := C_tS * (C_it + 1) * C_logS ^ d_tS
    let C_sddSt : ℕ := C_cS * (C_it + 1 + C_sl + 1) * C_logS ^ d_cS + 6 * C_sl + 200
    let C_mCol : ℕ := C_sddSt + 100
    ∀ st : MatColState,
      st.2.2.1 = prep ∧ st.1.2.1 < P.k_JL ∧
      (∀ i, st.2.1.1.1.getD i 0 ≤ P.yCap ∧ st.2.1.1.2.getD i 0 ≤ P.yCap) →
      (matColStepRegion sddRun R_sdd).plan.cost st ≤
        C_mCol * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2) := by
  intro S L P C_logS C_it C_sl C_sddSt C_mCol st ⟨hp_eq, hcol_lt, hvCap⟩
  change SketchPreprocSpec a C_tS d_tS S prep at hprep
  have hV : S.Valid := x.2
  have hL1 : 1 ≤ L := by change 1 ≤ Nat.clog 2 S.R + 1; omega
  have hpi_sum : ∑ v : Fin S.n, prep.2.2.1.getD v.val 0 = S.D_π := by
    rw [← hV.piNum_sum]; apply Finset.sum_congr rfl; intro v _; exact hprep.piL_get v
  set B_sddSt : ℕ := C_sddSt * (S.n + S.m + 1) * L ^ (d_tS + d_cS + 2)
  have hsddStep_c := sddColStep_cost_le a C_tS d_tS C_cS d_cS sddRun R_sdd hSDD_cost x prep hprep
  have hcm_c : ∀ stC : ColMeanState,
      Countdown.charge colMeanDone colMeanStep (fun _ => 1) S.n stC ≤ 3 * S.n + 1 :=
    fun stC => countdown_charge_le_const_one' colMeanDone colMeanStep S.n stC
  have hrp_c : ∀ p, rhsPosTabReg.plan.cost p = 6 * rhsLen p + 4 :=
    ownedTabulate_action_cost rhsLen rhsPosWord rhsPosKeepReg.plan (fun _ => rfl)
  have hrn_c : ∀ p, rhsNegTabReg.plan.cost p = 6 * rhsLen p + 4 :=
    ownedTabulate_action_cost rhsLen rhsNegWord rhsNegKeepReg.plan (fun _ => rfl)
  have hz_c := zeroNatListRegion_cost S.n
  have ham_c : ∀ stAM : AccMeanState,
      Countdown.charge accMeanDone accMeanStep (fun _ => 1) S.n stAM ≤ 3 * S.n + 1 :=
    fun stAM => countdown_charge_le_const_one' accMeanDone accMeanStep S.n stAM
  have hcw_c : ∀ (remW : ℕ) (stW : ColWriteState), remW ≤ S.n →
      Countdown.charge colWriteDone colWriteStep (fun _ => 1) remW stW ≤ 3 * S.n + 1 := by
    intro remW stW hr
    have := countdown_charge_le_const_one' colWriteDone colWriteStep remW stW; omega
  have hDY_pos : 0 < P.D_Y := by
    have hge : 2 * P.N_sdd + S.R + 2 ≤ P.D_Y := le_max_right _ _
    omega
  have hrhs_b := (rhsTab_spec hV.D_π_pos hDY_pos
    ⟨st.1.2.1, hcol_lt⟩ prep.2.2.1 st.2.1.1.1 st.2.1.1.2 (S.probMeasure hV)
    (fun v => by rw [hprep.piL_get v]; rfl) hpi_sum hvCap).1
  have hsddLoop_c : ∀ s0 : SDDColState,
      s0.2.2.2.1 = prep ∧ s0.1.1 = S.t ∧ s0.1.2.1 = 0 ∧
      (∀ v : Fin S.n, s0.2.2.1.1.getD v.val 0 ≤ 2 * S.D_π * S.D_π * P.yCap ∧
        s0.2.2.1.2.getD v.val 0 ≤ 2 * S.D_π * S.D_π * P.yCap) →
      Countdown.charge sddColDone (sddColStepFn sddRun) (sddColStepRegion sddRun R_sdd).plan.cost S.t s0 ≤
        S.t * (B_sddSt + 2) + 1 := by
    intro s0 hs0
    exact countdown_charge_le_of_bound_rem sddColDone (sddColStepFn sddRun)
      (sddColStepRegion sddRun R_sdd).plan.cost B_sddSt
      (fun k s => s.1.1 = k ∧ s.2.2.2.1 = prep ∧ s.1.1 + s.1.2.1 = S.t ∧
        (∀ v : Fin S.n, s.2.2.1.1.getD v.val 0 ≤ 2 * S.D_π * S.D_π * P.yCap ∧
          s.2.2.1.2.getD v.val 0 ≤ 2 * S.D_π * S.D_π * P.yCap))
      (fun k s ⟨hk_eq, hp, hsum, hb⟩ _ =>
        ⟨by unfold sddColStepFn; dsimp only; omega, hp, by unfold sddColStepFn; dsimp only; omega, hb⟩)
      (fun k s ⟨hk_eq, hp, hsum, hb⟩ hk_pos => hsddStep_c s ⟨hp, by change s.1.2.1 < S.t; omega, hb⟩)
      S.t s0 ⟨hs0.2.1, hs0.1, by omega, hs0.2.2.2⟩
  dsimp only [matColStepRegion, matColStage1Reg, matColStage2Reg, matColStage3Reg,
    VerifiedRegion.congr, VerifiedRegion.thenDo, VerifiedRegion.first,
    VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo, Algorithm.first, Algorithm.act,
    colMeanLoopReg, sddColLoopReg, accMeanLoopReg, colWriteLoopReg,
    VerifiedRegion.countdown, Countdown.metered, Countdown.output,
    colMeanRem, sddColRem, accMeanRem, colWriteRem]
  have hk_eq : prep.1.2.1.1.1 = P.k_JL := hprep.k_eq
  rw [hp_eq, hprep.n_eq, hprep.t_eq, hk_eq, hprep.Dπ_eq]
  have hcm_eq : colMeanStepReg.plan.cost = fun _ => 1 := rfl
  have ham_eq : accMeanStepReg.plan.cost = fun _ => 1 := rfl
  have hcw_eq : colWriteStepReg.plan.cost = fun _ => 1 := rfl
  rw [hcm_eq, ham_eq, hcw_eq]
  set cmSt : ColMeanState := ((S.n, 0, P.k_JL, st.1.2.1, 0, 0), (prep.2.2.1, st.2.1.1.1, st.2.1.1.2))
  have hcm_p := colMeanStep_preserves_env S.n cmSt
  set cm := Countdown.run colMeanDone colMeanStep S.n cmSt
  rw [hcm_p]
  rw [show (prep.1, (prep.2.1, prep.2.2.1, prep.2.2.2)) = prep from rfl]
  set rIn : RhsIn := ((S.n, P.k_JL, st.1.2.1, S.D_π, cm.1.2.2.2.2.1, cm.1.2.2.2.2.2),
    (prep.2.2.1, st.2.1.1.1, st.2.1.1.2))
  rw [show rhsLen rIn = S.n from rfl]
  set sdIn : SDDColState := ((S.t, 0, st.1.2.2.2.1, st.1.2.2.2.2),
    (List.replicate S.n 0, List.replicate S.n 0),
    ((List.range S.n).map (rhsPosWord rIn), (List.range S.n).map (rhsNegWord rIn)), (prep, st.2.2.2))
  have hsd_p := sddColLoop_preserves sddRun S.t sdIn
  set sr := Countdown.run sddColDone (sddColStepFn sddRun) S.t sdIn
  rw [hsd_p.2.1]
  rw [hprep.n_eq, hk_eq, hprep.Dπ_eq]
  have hcm_b := hcm_c cmSt
  have hsdd_b := hsddLoop_c sdIn
    ⟨rfl, rfl, rfl, fun v => by
      dsimp only [sdIn]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      exact hrhs_b v⟩
  have hrp' : rhsPosTabReg.plan.cost rIn = 6 * S.n + 4 := hrp_c rIn
  have hrn' : rhsNegTabReg.plan.cost rIn = 6 * S.n + 4 := hrn_c rIn
  rw [hrp', hrn']
  set amSt : AccMeanState := ((S.n, 0, 0, 0), (prep.2.2.1, sr.2.1.1, sr.2.1.2))
  have ham_p := accMeanStep_preserves_env S.n amSt
  have ham_b := ham_c amSt
  set am := Countdown.run accMeanDone accMeanStep S.n amSt
  rw [ham_p]
  set remW := if sr.1.2.2.2 = 0 then S.n else 0
  set den := 2 * prep.1.1.2.2.2 * st.1.2.2.1 * prep.1.2.2.1.1.2.1 * S.D_π
  set cwSt : ColWriteState := (((remW, 0, P.k_JL, st.1.2.1),
    (S.D_π, am.1.2.2.1, am.1.2.2.2, prep.1.2.2.1.1.1, den, prep.1.2.1.2.2.1)),
    ((sr.2.1.1, sr.2.1.2), st.2.1.2.1, st.2.1.2.2))
  have hcw' := hcw_c remW cwSt (by dsimp only [remW]; split_ifs <;> omega)
  rw [hz_c]
  have hLp0 : 1 ≤ L ^ (d_tS + d_cS + 2) := Nat.one_le_pow _ _ hL1
  have htB : S.t * B_sddSt ≤ C_sddSt * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2) := by
    dsimp only [B_sddSt]
    calc S.t * (C_sddSt * (S.n + S.m + 1) * L ^ (d_tS + d_cS + 2))
        ≤ (S.t + 1) * (C_sddSt * (S.n + S.m + 1) * L ^ (d_tS + d_cS + 2)) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = C_sddSt * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2) := by ring
  have hrest : 2 * S.t + 50 * S.n + 50 ≤ 100 * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2) := by
    have hexp : (S.n + S.m + 1) * (S.t + 1) = S.n * S.t + S.n + S.m * S.t + S.m + S.t + 1 := by ring
    have : 2 * S.t + 50 * S.n + 50 ≤ 100 * (S.n + S.m + 1) * (S.t + 1) := by
      rw [Nat.mul_assoc, hexp]; omega
    exact this.trans (Nat.le_mul_of_pos_right _ hLp0)
  have hdist : C_mCol * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2) =
      C_sddSt * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2) +
      100 * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2) := by dsimp [C_mCol]; ring
  have hsplit : S.t * (B_sddSt + 2) = S.t * B_sddSt + 2 * S.t := by ring
  omega

-- Helper: Level-3 (`taylorStepRegion`) per-step cost bound.
private theorem taylorStep_cost_le (a C_tS d_tS C_cS d_cS : ℕ)
    (sddRun : List ℕ × List ℕ → Output) (R_sdd : VerifiedRegion sddRun)
    (hSDD_cost : ∀ (I : SDDInput) (sl : List ℕ),
      R_sdd.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), sl) ≤
        C_cS * (PublicInput.size I + sl.length + 1) * (logScale I) ^ d_cS)
    (x : SketchInput) (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS x.1 prep) :
    let S := x.1; let L := logScale x; let P := mkSketchParams a S
    let C_logS : ℕ := 12000000000 * (a + 12) + 2100
    let C_it : ℕ := 4000000000 * (a + 12) + 500
    let C_sl : ℕ := C_tS * (C_it + 1) * C_logS ^ d_tS
    let C_sddSt : ℕ := C_cS * (C_it + 1 + C_sl + 1) * C_logS ^ d_cS + 6 * C_sl + 200
    let C_mCol : ℕ := C_sddSt + 100
    let C_tay : ℕ := (100 * (a + 12)) * (C_mCol + 20) + 10
    ∀ st : TaylorState,
      st.2.2.1 = prep ∧ st.2.1.1.1.length = S.n * P.k_JL ∧
      (∀ w ∈ st.2.1.1.1, w ≤ P.yCap) ∧ (∀ w ∈ st.2.1.1.2, w ≤ P.yCap) →
      (taylorStepRegion sddRun R_sdd).plan.cost st ≤
        C_tay * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3) := by
  intro S L P C_logS C_it C_sl C_sddSt C_mCol C_tay st ⟨hp_eq, hlen, hvc1, hvc2⟩
  change SketchPreprocSpec a C_tS d_tS S prep at hprep
  have hV : S.Valid := x.2
  have hL1 : 1 ≤ L := by change 1 ≤ Nat.clog 2 S.R + 1; omega
  have hpb := sketchParams_poly_bounds a C_tS d_tS x
  dsimp only at hpb
  have hk_le : P.k_JL ≤ (100 * (a + 12)) * S.D_ζ ^ 2 * L := hpb.2.1
  set B_mCol : ℕ := C_mCol * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2)
  have hmColStep_c := matColStep_cost_le a C_tS d_tS C_cS d_cS sddRun R_sdd hSDD_cost x prep hprep
  have hvCap : ∀ i, st.2.1.1.1.getD i 0 ≤ P.yCap ∧ st.2.1.1.2.getD i 0 ≤ P.yCap := by
    intro i; constructor
    · by_cases h : i < st.2.1.1.1.length
      · rw [List.getD_eq_getElem _ _ h]; exact hvc1 _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    · by_cases h : i < st.2.1.1.2.length
      · rw [List.getD_eq_getElem _ _ h]; exact hvc2 _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have hz_c := zeroNatListRegion_cost (S.n * P.k_JL)
  have hmColLoop_c := countdown_charge_le_of_bound_rem matColDone (matColStepFn sddRun)
    (matColStepRegion sddRun R_sdd).plan.cost B_mCol
    (fun k s => s.1.1 = k ∧ s.2.2.1 = prep ∧ s.1.1 + s.1.2.1 = P.k_JL ∧
      (∀ i, s.2.1.1.1.getD i 0 ≤ P.yCap ∧ s.2.1.1.2.getD i 0 ≤ P.yCap))
    (fun k s ⟨hk_eq, hp, hsum, hc⟩ _ =>
      ⟨by unfold matColStepFn; dsimp only; omega, hp, by unfold matColStepFn; dsimp only; omega, hc⟩)
    (fun k s ⟨hk_eq, hp, hsum, hc⟩ hk_pos => hmColStep_c s ⟨hp, by change s.1.2.1 < P.k_JL; omega, hc⟩)
    P.k_JL ((P.k_JL, 0, st.1.2.1, st.1.2.2.1, st.1.2.2.2),
      (st.2.1.1, (List.replicate (S.n * P.k_JL) 0, List.replicate (S.n * P.k_JL) 0), st.2.1.2), st.2.2)
    ⟨rfl, hp_eq, by dsimp only; omega, hvCap⟩
  dsimp only [taylorStepRegion, VerifiedRegion.congr, VerifiedRegion.thenDo, VerifiedRegion.first,
    VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo, Algorithm.first, Algorithm.act,
    matColLoopReg, VerifiedRegion.countdown, Countdown.metered, matColRem]
  have hk_eq : prep.1.2.1.1.1 = P.k_JL := hprep.k_eq
  rw [hlen, hp_eq, hk_eq]
  have hLp : L ^ (d_tS + d_cS + 2) * L = L ^ (d_tS + d_cS + 3) := by rw [← pow_succ]
  have hLp0 : 1 ≤ L ^ (d_tS + d_cS + 3) := Nat.one_le_pow _ _ hL1
  have hDζ1 : 1 ≤ S.D_ζ ^ 2 := Nat.pow_pos (by have := hV.D_ζ_ge4; omega)
  have hkB : P.k_JL * (B_mCol + 2 + 12 * S.n) ≤
      ((100 * (a + 12)) * (C_mCol + 20)) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3) := by
    have hB2 : B_mCol + 2 + 12 * S.n ≤ (C_mCol + 20) * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2) := by
      have : 2 + 12 * S.n ≤ 20 * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2) := by
        have h1 : 1 ≤ L ^ (d_tS + d_cS + 2) := Nat.one_le_pow _ _ hL1
        have h2 : 2 + 12 * S.n ≤ 20 * (S.n + S.m + 1) * (S.t + 1) := by nlinarith
        exact h2.trans (Nat.le_mul_of_pos_right _ h1)
      have hdist : (C_mCol + 20) * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2) =
          B_mCol + 20 * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2) := by dsimp [B_mCol]; ring
      omega
    calc P.k_JL * (B_mCol + 2 + 12 * S.n)
        ≤ ((100 * (a + 12)) * S.D_ζ ^ 2 * L) * ((C_mCol + 20) * (S.n + S.m + 1) * (S.t + 1) * L ^ (d_tS + d_cS + 2)) :=
          Nat.mul_le_mul hk_le hB2
      _ = ((100 * (a + 12)) * (C_mCol + 20)) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * (L ^ (d_tS + d_cS + 2) * L) := by ring
      _ = _ := by rw [hLp]
  have h10 : 20 ≤ 10 * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3) := by
    have h1 : 2 ≤ S.n + S.m + 1 := by have := hV.n_ge2; omega
    have h2 : 1 ≤ S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3) :=
      Nat.mul_pos (Nat.mul_pos hDζ1 (Nat.succ_pos _)) hLp0
    calc 20 = 10 * 2 * 1 := by ring
      _ ≤ 10 * (S.n + S.m + 1) * (S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 10 h1) h2
      _ = _ := by ring
  have hdist : C_tay * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3) =
      ((100 * (a + 12)) * (C_mCol + 20)) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3) +
      10 * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3) := by dsimp [C_tay]; ring
  have hexp : P.k_JL * (B_mCol + 2) + 12 * (S.n * P.k_JL) = P.k_JL * (B_mCol + 2 + 12 * S.n) := by ring
  omega

-- Helper: Level-4 (`segStepRegion`) per-step cost bound.
private theorem segStep_cost_le (a C_tS d_tS C_cS d_cS : ℕ)
    (sddRun : List ℕ × List ℕ → Output) (R_sdd : VerifiedRegion sddRun)
    (hSDD_cost : ∀ (I : SDDInput) (sl : List ℕ),
      R_sdd.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), sl) ≤
        C_cS * (PublicInput.size I + sl.length + 1) * (logScale I) ^ d_cS)
    (x : SketchInput) (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS x.1 prep) :
    let S := x.1; let L := logScale x; let P := mkSketchParams a S
    let C_logS : ℕ := 12000000000 * (a + 12) + 2100
    let C_it : ℕ := 4000000000 * (a + 12) + 500
    let C_sl : ℕ := C_tS * (C_it + 1) * C_logS ^ d_tS
    let C_sddSt : ℕ := C_cS * (C_it + 1 + C_sl + 1) * C_logS ^ d_cS + 6 * C_sl + 200
    let C_mCol : ℕ := C_sddSt + 100
    let C_tay : ℕ := (100 * (a + 12)) * (C_mCol + 20) + 10
    let C_seg : ℕ := 30 * (C_tay + 5) + (6000 * (a + 12) + 5000) + 200
    let d_cost : ℕ := d_tS + d_cS + 4
    ∀ st : SegState,
      st.2.2.1 = prep ∧ st.2.1.1.length = S.n * P.k_JL ∧ st.2.1.2.length = S.n * P.k_JL ∧
      (∀ w ∈ st.2.1.1, w ≤ P.yCap) ∧ (∀ w ∈ st.2.1.2, w ≤ P.yCap) →
      (segStepRegion sddRun R_sdd).plan.cost st ≤
        C_seg * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ d_cost := by
  intro S L P C_logS C_it C_sl C_sddSt C_mCol C_tay C_seg d_cost st ⟨hp_eq, hl1, hl2, hc1, hc2⟩
  change SketchPreprocSpec a C_tS d_tS S prep at hprep
  have hV : S.Valid := x.2
  have hL_def : L = Nat.clog 2 S.R + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hpb := sketchParams_poly_bounds a C_tS d_tS x
  dsimp only at hpb
  have hk_le : P.k_JL ≤ (100 * (a + 12)) * S.D_ζ ^ 2 * L := hpb.2.1
  have hd_le : P.d_Tay ≤ 30 * L := hpb.2.2.1
  have hyC_le : P.yCap ≤ 5000000000 * (a + 12) * (S.R + 2) ^ 9 := hpb.2.2.2.2.2.2.1
  have hpiB : ∀ w ∈ prep.2.2.1, w ≤ S.D_π := by
    intro w hw; obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hw
    have hvlt : v < S.n := by rw [← hprep.piL_len]; exact hv
    rw [← List.getD_eq_getElem _ 0 hv, hprep.piL_get ⟨v, hvlt⟩, ← hV.piNum_sum]
    exact Finset.single_le_sum (f := fun u : Fin S.n => S.piNum u)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨v, hvlt⟩ : Fin S.n))
  set B_tay : ℕ := C_tay * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3)
  have htayStep_c := taylorStep_cost_le a C_tS d_tS C_cS d_cS sddRun R_sdd hSDD_cost x prep hprep
  have hcp1 : copyListKeepRegion.plan.cost st.2.1.1 = 6 * st.2.1.1.length + 4 :=
    ownedTabulate_action_cost List.length copyWord copyKeepReg.plan (fun _ => rfl) st.2.1.1
  have hcp2 : copyListKeepRegion.plan.cost st.2.1.2 = 6 * st.2.1.2.length + 4 :=
    ownedTabulate_action_cost List.length copyWord copyKeepReg.plan (fun _ => rfl) st.2.1.2
  have htayLoop_c := countdown_charge_le_of_bound' taylorDone (taylorStepFn sddRun)
    (taylorStepRegion sddRun R_sdd).plan.cost B_tay
    (fun s => s.2.2.1 = prep ∧ s.2.1.1.1.length = S.n * P.k_JL ∧ s.2.1.1.2.length = S.n * P.k_JL ∧
      (∀ w ∈ s.2.1.1.1, w ≤ P.yCap) ∧ (∀ w ∈ s.2.1.1.2, w ≤ P.yCap) ∧
      (∀ w ∈ s.2.1.2.1, w ≤ P.yCap) ∧ (∀ w ∈ s.2.1.2.2, w ≤ P.yCap))
    (fun s ⟨hp, h1, h2, h3, h4, h5, h6⟩ hfl0 => by
      have hinv := taylor_yCap_inv sddRun 1 s (by omega)
        (by rw [hp, hprep.yCap_eq]; exact h3) (by rw [hp, hprep.yCap_eq]; exact h4)
        (by rw [hp, hprep.yCap_eq]; exact h5) (by rw [hp, hprep.yCap_eq]; exact h6)
      have htp := taylorLoop_preserves sddRun 1 s
      dsimp only [taylorDone] at hfl0
      simp only [Countdown.run, taylorDone, if_pos hfl0] at hinv htp
      refine ⟨by rw [htp.1, hp], hinv.2.2.2.2.1.trans h1, hinv.2.2.2.2.2.1.trans h2, ?_, ?_, ?_, ?_⟩
      · rw [hp, hprep.yCap_eq] at hinv; exact hinv.1
      · rw [hp, hprep.yCap_eq] at hinv; exact hinv.2.1
      · rw [hp, hprep.yCap_eq] at hinv; exact hinv.2.2.1
      · rw [hp, hprep.yCap_eq] at hinv; exact hinv.2.2.2.1)
    (fun s ⟨hp, h1, _, h3, h4, _, _⟩ _ => htayStep_c s ⟨hp, h1, h3, h4⟩)
    P.d_Tay ((P.d_Tay, 1, st.1.2.1, st.1.2.2), (st.2.1, st.2.1), st.2.2)
    ⟨hp_eq, hl1, hl2, hc1, hc2, hc1, hc2⟩
  have htl_inv := taylor_yCap_inv sddRun P.d_Tay
    ((P.d_Tay, 1, st.1.2.1, st.1.2.2), (st.2.1, st.2.1), st.2.2) (by dsimp only; omega)
    (by rw [hp_eq, hprep.yCap_eq]; exact hc1) (by rw [hp_eq, hprep.yCap_eq]; exact hc2)
    (by rw [hp_eq, hprep.yCap_eq]; exact hc1) (by rw [hp_eq, hprep.yCap_eq]; exact hc2)
  have htl_p := taylorLoop_preserves sddRun P.d_Tay
    ((P.d_Tay, 1, st.1.2.1, st.1.2.2), (st.2.1, st.2.1), st.2.2)
  rw [hp_eq, hprep.yCap_eq] at htl_inv
  set tl := Countdown.run taylorDone (taylorStepFn sddRun) P.d_Tay
    ((P.d_Tay, 1, st.1.2.1, st.1.2.2), (st.2.1, st.2.1), st.2.2)
  have hnm_c := sketchNormKeepRegion_cost ((S.n, P.k_JL, S.D_π, P.D_Y, P.yCap),
    (prep.2.2.1, tl.2.1.2.1, tl.2.1.2.2)) P.yCap htl_inv.2.2.1 htl_inv.2.2.2.1 hpiB
    (htl_inv.2.2.2.2.2.2.1.trans hl1)
  have hcl_nm_seg : Nat.clog 2 ((S.n * P.k_JL) * S.D_π * ((S.n * P.k_JL + 1) * S.D_π * P.yCap) ^ 2 + 2) ≤
      (20 * (a + 12) + 200) * L := by
    have hR2 : 2 ≤ S.R := hV.R_ge_two
    have hL_le_R : L ≤ S.R + 2 := by have := nat_clog_two_le_self S.R; omega
    have hRle : S.R + 2 ≤ 2 ^ L := by
      rw [hL_def, pow_succ']; have := Nat.le_pow_clog (by decide : 1 < 2) S.R; omega
    have hpow_R : ∀ e : ℕ, (S.R + 2) ^ e ≤ 2 ^ (e * L) := fun e => by
      calc (S.R + 2) ^ e ≤ (2 ^ L) ^ e := Nat.pow_le_pow_left hRle e
        _ = 2 ^ (L * e) := (pow_mul 2 L e).symm
        _ = 2 ^ (e * L) := congrArg (2 ^ ·) (Nat.mul_comm L e)
    have hmul_pow : ∀ {u v p q : ℕ}, u ≤ 2 ^ p → v ≤ 2 ^ q → u * v ≤ 2 ^ (p + q) :=
      fun hu hv => (Nat.mul_le_mul hu hv).trans (by rw [pow_add])
    have hkR : P.k_JL ≤ (100 * (a + 12)) * (S.R + 2) ^ 3 := by
      have h1 : S.D_ζ ^ 2 ≤ (S.R + 2) ^ 2 := Nat.pow_le_pow_left (by unfold SketchInstance.R; omega) 2
      calc P.k_JL ≤ (100 * (a + 12)) * S.D_ζ ^ 2 * L := hk_le
        _ ≤ (100 * (a + 12)) * (S.R + 2) ^ 2 * (S.R + 2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hL_le_R
        _ = (100 * (a + 12)) * (S.R + 2) ^ 3 := by ring
    have h100 : 100 * (a + 12) ≤ 2 ^ (7 + (a + 12)) :=
      hmul_pow (by decide : 100 ≤ 2 ^ 7) (Nat.le_of_lt Nat.lt_two_pow_self)
    have h500 : 5000000000 * (a + 12) ≤ 2 ^ (33 + (a + 12)) := by
      have h500c : 5000000000 ≤ 2 ^ 33 := by norm_num
      exact hmul_pow h500c (Nat.le_of_lt Nat.lt_two_pow_self)
    have hn2 : S.n ≤ 2 ^ L := (show S.n ≤ S.R + 2 by unfold SketchInstance.R; omega).trans hRle
    have hDπ2 : S.D_π ≤ 2 ^ L := (show S.D_π ≤ S.R + 2 by unfold SketchInstance.R; omega).trans hRle
    have hk2 : P.k_JL ≤ 2 ^ (7 + (a + 12) + 3 * L) := hkR.trans (hmul_pow h100 (hpow_R 3))
    have hnk2 : S.n * P.k_JL ≤ 2 ^ (L + (7 + (a + 12) + 3 * L)) := hmul_pow hn2 hk2
    have hnk1_2 : S.n * P.k_JL + 1 ≤ 2 ^ (1 + (L + (7 + (a + 12) + 3 * L))) := by
      have h1 : 1 ≤ 2 ^ (L + (7 + (a + 12) + 3 * L)) := Nat.one_le_pow _ _ (by decide)
      rw [pow_add, pow_one]; omega
    have hyC2 : P.yCap ≤ 2 ^ (33 + (a + 12) + 9 * L) :=
      hyC_le.trans (hmul_pow h500 (hpow_R 9))
    set E := (1 + (L + (7 + (a + 12) + 3 * L)) + L) + (33 + (a + 12) + 9 * L)
    have hbase2 : (S.n * P.k_JL + 1) * S.D_π * P.yCap ≤ 2 ^ E :=
      hmul_pow (hmul_pow hnk1_2 hDπ2) hyC2
    have hsq2 : ((S.n * P.k_JL + 1) * S.D_π * P.yCap) ^ 2 ≤ 2 ^ (E * 2) :=
      (Nat.pow_le_pow_left hbase2 2).trans (by rw [← pow_mul])
    have hmain : (S.n * P.k_JL) * S.D_π * ((S.n * P.k_JL + 1) * S.D_π * P.yCap) ^ 2 ≤
        2 ^ ((L + (7 + (a + 12) + 3 * L) + L) + E * 2) :=
      hmul_pow (hmul_pow hnk2 hDπ2) hsq2
    have htot2 : (S.n * P.k_JL) * S.D_π * ((S.n * P.k_JL + 1) * S.D_π * P.yCap) ^ 2 + 2 ≤
        2 ^ (1 + ((L + (7 + (a + 12) + 3 * L) + L) + E * 2)) := by
      have h2 : 2 ≤ 2 ^ ((L + (7 + (a + 12) + 3 * L) + L) + E * 2) :=
        (show 2 = 2 ^ 1 from rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pow_add, pow_one]; omega
    have hcl := (Nat.clog_mono_right 2 htot2).trans (by rw [Nat.clog_pow _ _ (by decide)])
    have hE_eq : 1 + ((L + (7 + (a + 12) + 3 * L) + L) + E * 2) = 90 + 5 * (a + 12) + 33 * L := by
      dsimp only [E]; omega
    rw [hE_eq] at hcl
    have haL : a + 12 ≤ (a + 12) * L := Nat.le_mul_of_pos_right _ hL1
    have hfac : (20 * (a + 12) + 200) * L = 20 * ((a + 12) * L) + 200 * L := by ring
    rw [hfac]; omega
  dsimp only [segStepRegion, VerifiedRegion.congr, VerifiedRegion.thenDo, VerifiedRegion.first,
    VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo, Algorithm.first, Algorithm.act,
    taylorLoopReg, VerifiedRegion.countdown, Countdown.metered, Countdown.output, taylorRem]
  have hd_eq : prep.1.2.1.1.2.1 = P.d_Tay := hprep.dTay_eq
  have hk_eq : prep.1.2.1.1.1 = P.k_JL := hprep.k_eq
  have hDY_eq : prep.1.2.1.2.1 = P.D_Y := hprep.DY_eq
  have hyC_eq : prep.1.2.1.2.2.1 = P.yCap := hprep.yCap_eq
  rw [hp_eq, hd_eq]
  rw [show (st.2.1.1, st.2.1.2) = st.2.1 from rfl]
  have htl_pt' : tl.2.2 = (prep, st.2.2.2) := by rw [htl_p.1]; exact Prod.ext hp_eq rfl
  rw [htl_pt']
  dsimp only
  rw [hprep.n_eq, hk_eq, hprep.Dπ_eq, hDY_eq, hyC_eq]
  rw [hl1] at hcp1; rw [hl2] at hcp2
  rw [hcp1, hcp2]
  dsimp only [tl] at hnm_c
  have hLp : L ^ (d_tS + d_cS + 3) * L = L ^ d_cost := by dsimp only [d_cost]; rw [← pow_succ]
  have hLp0 : 1 ≤ L ^ d_cost := Nat.one_le_pow _ _ hL1
  have hDζ1 : 1 ≤ S.D_ζ ^ 2 := Nat.pow_pos (by have := hV.D_ζ_ge4; omega)
  have hdB : P.d_Tay * (B_tay + 2) ≤
      (30 * (C_tay + 5)) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ d_cost := by
    have hB2 : B_tay + 2 ≤ (C_tay + 5) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3) := by
      have h1 : 1 ≤ (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hDζ1) (Nat.succ_pos _)) (Nat.one_le_pow _ _ hL1)
      have hdist : (C_tay + 5) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3) =
          B_tay + 5 * ((S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3)) := by
        dsimp [B_tay]; ring
      omega
    calc P.d_Tay * (B_tay + 2)
        ≤ (30 * L) * ((C_tay + 5) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 3)) :=
          Nat.mul_le_mul hd_le hB2
      _ = (30 * (C_tay + 5)) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * (L ^ (d_tS + d_cS + 3) * L) := by ring
      _ = _ := by rw [hLp]
  have hnk_b : 32 * (S.n * P.k_JL) + 12 * P.k_JL + 12 * ((20 * (a + 12) + 200) * L) + 120 ≤
      ((6000 * (a + 12) + 5000) + 200) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ d_cost := by
    have hL_le : L ≤ L ^ d_cost := by
      simpa only [pow_one] using Nat.pow_le_pow_right hL1 (show 1 ≤ d_cost by dsimp only [d_cost]; omega)
    set M := (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ d_cost
    have hnk : S.n * P.k_JL ≤ (100 * (a + 12)) * M := by
      have h1 : S.n ≤ S.n + S.m + 1 := by omega
      have h2 : 1 ≤ S.t + 1 := by omega
      calc S.n * P.k_JL ≤ (S.n + S.m + 1) * ((100 * (a + 12)) * S.D_ζ ^ 2 * L) := Nat.mul_le_mul h1 hk_le
        _ = ((100 * (a + 12)) * (S.n + S.m + 1) * S.D_ζ ^ 2) * (1 * L) := by ring
        _ ≤ ((100 * (a + 12)) * (S.n + S.m + 1) * S.D_ζ ^ 2) * ((S.t + 1) * L ^ d_cost) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 hL_le)
        _ = (100 * (a + 12)) * M := by dsimp [M]; ring
    have hk' : P.k_JL ≤ (100 * (a + 12)) * M :=
      (Nat.le_mul_of_pos_left _ (by have := hV.n_ge2; omega)).trans hnk
    have hLt : L ≤ M := by
      have h1 : 1 ≤ (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) :=
        Nat.mul_pos (Nat.mul_pos (by omega) hDζ1) (Nat.succ_pos _)
      calc L ≤ L ^ d_cost := hL_le
        _ ≤ ((S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1)) * L ^ d_cost := Nat.le_mul_of_pos_left _ h1
    have h1t : 1 ≤ M := hL1.trans hLt
    have h12L : 12 * ((20 * (a + 12) + 200) * L) ≤ (240 * (a + 12) + 2400) * M := by
      calc 12 * ((20 * (a + 12) + 200) * L) = (240 * (a + 12) + 2400) * L := by ring
        _ ≤ (240 * (a + 12) + 2400) * M := Nat.mul_le_mul_left _ hLt
    have hdist : ((6000 * (a + 12) + 5000) + 200) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ d_cost =
        (6000 * (a + 12) + 5200) * M := by dsimp [M]; ring
    rw [hdist]
    have h4400 : 32 * ((100 * (a + 12)) * M) + 12 * ((100 * (a + 12)) * M) +
        (240 * (a + 12) + 2400) * M + 120 * M ≤ (6000 * (a + 12) + 5200) * M := by
      have : 32 * ((100 * (a + 12)) * M) + 12 * ((100 * (a + 12)) * M) +
          (240 * (a + 12) + 2400) * M + 120 * M = (4640 * (a + 12) + 2520) * M := by ring
      rw [this]; exact Nat.mul_le_mul_right M (by omega)
    omega
  have hdist : C_seg * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ d_cost =
      (30 * (C_tay + 5)) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ d_cost +
      ((6000 * (a + 12) + 5000) + 200) * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ d_cost := by
    dsimp [C_seg]; ring
  omega

-- Shared constant for segment-step cost (prevents duplicating 7 nested `let`s across theorems).
private def sketchCSeg (a C_tS d_tS C_cS d_cS : ℕ) : ℕ :=
  let C_logS : ℕ := 12000000000 * (a + 12) + 2100
  let C_it : ℕ := 4000000000 * (a + 12) + 500
  let C_sl : ℕ := C_tS * (C_it + 1) * C_logS ^ d_tS
  let C_sddSt : ℕ := C_cS * (C_it + 1 + C_sl + 1) * C_logS ^ d_cS + 6 * C_sl + 200
  let C_mCol : ℕ := C_sddSt + 100
  let C_tay : ℕ := (100 * (a + 12)) * (C_mCol + 20) + 10
  30 * (C_tay + 5) + (6000 * (a + 12) + 5000) + 200

-- Helper: algebraic expansion of `(sketchFullRegion ...).plan.cost` (avoids kernel `whnf`).
private theorem sketchFullRegion_cost_eq (a C_tS d_tS : ℕ)
    (sddRun : List ℕ × List ℕ → Output) (R_sdd : VerifiedRegion sddRun)
    (raw xs : List ℕ)
    (prep : SketchPreproc) (hprep : sketchPreprocess a C_tS d_tS raw = prep)
    (init : (ℕ × List ℕ × List ℕ) × SketchPreproc × List ℕ)
    (hinit : sketchInitYFn (prep, xs) = init)
    (b : ℕ) (hb : init.2.1.1.1.2.2.2 = b) :
    (sketchFullRegion a C_tS d_tS sddRun R_sdd).plan.cost (raw, xs) =
      (sketchPreprocessRegion a C_tS d_tS).plan.cost raw +
      sketchInitYRegion.plan.cost (prep, xs) + 1 +
      Countdown.charge segDone (segStepFn sddRun) (segStepRegion sddRun R_sdd).plan.cost
        b ((b, 0, init.1.1), init.1.2, init.2) +
      sketchPackRegion.plan.cost
        (Countdown.run segDone (segStepFn sddRun) b ((b, 0, init.1.1), init.1.2, init.2)) := by
  subst hprep; subst hinit; subst hb
  dsimp only [sketchFullRegion, VerifiedRegion.congr, VerifiedRegion.thenDo, VerifiedRegion.first,
    VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo, Algorithm.first, Algorithm.act,
    segLoopReg, VerifiedRegion.countdown, Countdown.metered, Countdown.output, segRem]

-- Helper: length and `yCap` invariants on `sketchInitYFn (prep, xs)`.
private theorem sketchInitY_cost_meta (a C_tS d_tS : ℕ) (S : SketchInstance)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep) (xs : List ℕ) :
    let P := mkSketchParams a S
    let init := sketchInitYFn (prep, xs)
    init.2 = (prep, xs) ∧ init.1.2.1.length = S.n * P.k_JL ∧
    init.1.2.2.length = S.n * P.k_JL ∧
    (∀ w ∈ init.1.2.1, w ≤ P.yCap) ∧ (∀ w ∈ init.1.2.2, w ≤ P.yCap) := by
  intro P init
  dsimp only [init, sketchInitYFn]
  rw [hprep.n_eq, hprep.Dπ_eq, hprep.k_eq, hprep.Dq_eq, hprep.DY_eq, hprep.yCap_eq]
  refine ⟨rfl, by simp [sketchNormKeepFn, P], by simp [sketchNormKeepFn, P], ?_, ?_⟩
  · intro w hw; simp only [sketchNormKeepFn, List.mem_map, List.mem_range] at hw
    obtain ⟨i, _, rfl⟩ := hw; unfold cenRescalePosWord; dsimp only [P]; split_ifs <;> omega
  · intro w hw; simp only [sketchNormKeepFn, List.mem_map, List.mem_range] at hw
    obtain ⟨i, _, rfl⟩ := hw; unfold cenRescaleNegWord; dsimp only [P]; split_ifs <;> omega

-- Helper: segment-loop total charge bound.
private theorem segLoop_cost_le (a C_tS d_tS C_cS d_cS : ℕ)
    (sddRun : List ℕ × List ℕ → Output) (R_sdd : VerifiedRegion sddRun)
    (hSDD_cost : ∀ (I : SDDInput) (sl : List ℕ),
      R_sdd.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), sl) ≤
        C_cS * (PublicInput.size I + sl.length + 1) * (logScale I) ^ d_cS)
    (x : SketchInput) (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS x.1 prep)
    (xs : List ℕ) (init : (ℕ × List ℕ × List ℕ) × SketchPreproc × List ℕ)
    (hinit : sketchInitYFn (prep, xs) = init) :
    Countdown.charge segDone (segStepFn sddRun) (segStepRegion sddRun R_sdd).plan.cost
      (mkSketchParams a x.1).b (((mkSketchParams a x.1).b, 0, init.1.1), init.1.2, init.2) ≤
      (mkSketchParams a x.1).b *
        (sketchCSeg a C_tS d_tS C_cS d_cS * (x.1.n + x.1.m + 1) * x.1.D_ζ ^ 2 *
          (x.1.t + 1) * (logScale x) ^ (d_tS + d_cS + 4) + 2) + 1 := by
  subst hinit
  set S := x.1; set L := logScale x; set P := mkSketchParams a S
  have hsegStep_c := segStep_cost_le a C_tS d_tS C_cS d_cS sddRun R_sdd hSDD_cost x prep hprep
  have hinit_meta := sketchInitY_cost_meta a C_tS d_tS S prep hprep xs
  dsimp only at hinit_meta
  exact countdown_charge_le_of_bound' segDone (segStepFn sddRun)
    (segStepRegion sddRun R_sdd).plan.cost
    (sketchCSeg a C_tS d_tS C_cS d_cS * (S.n + S.m + 1) * S.D_ζ ^ 2 * (S.t + 1) * L ^ (d_tS + d_cS + 4))
    (fun s => s.2.2.1 = prep ∧ s.2.1.1.length = S.n * P.k_JL ∧ s.2.1.2.length = S.n * P.k_JL ∧
      (∀ w ∈ s.2.1.1, w ≤ P.yCap) ∧ (∀ w ∈ s.2.1.2, w ≤ P.yCap))
    (fun s ⟨hp, hl1, hl2, hc1, hc2⟩ hfl0 => by
      have h1 := seg_yCap_inv sddRun 1 s (hl1.trans hl2.symm)
        (by rw [hp, hprep.yCap_eq]; exact hc1) (by rw [hp, hprep.yCap_eq]; exact hc2)
      dsimp only [segDone] at hfl0
      simp only [Countdown.run, segDone, if_pos hfl0] at h1
      refine ⟨by rw [h1.1, hp], h1.2.1.trans hl1, h1.2.2.1.trans hl2, ?_, ?_⟩
      · rw [hp, hprep.yCap_eq] at h1; exact h1.2.2.2.1
      · rw [hp, hprep.yCap_eq] at h1; exact h1.2.2.2.2)
    (fun s hs _ => hsegStep_c s hs)
    P.b ((P.b, 0, (sketchInitYFn (prep, xs)).1.1), (sketchInitYFn (prep, xs)).1.2,
      (sketchInitYFn (prep, xs)).2)
    ⟨by rw [hinit_meta.1], hinit_meta.2.1, hinit_meta.2.2.1, hinit_meta.2.2.2.1, hinit_meta.2.2.2.2⟩

-- Helper: pure arithmetic combination for `sketchRegion_cost_bound`.
private theorem sketchCost_arith_combine (a C_tS d_tS C_seg d_cost n m D_ζ b t k_JL L xsLen : ℕ)
    (c_pre c_ini c_seg c_pk : ℕ)
    (hn : 2 ≤ n) (hDζ : 4 ≤ D_ζ) (hL1 : 1 ≤ L) (hd2 : 2 ≤ d_cost)
    (hk_le : k_JL ≤ (100 * (a + 12)) * D_ζ ^ 2 * L)
    (hpre : c_pre ≤ (500 * (a + 12) + 20 * d_tS + C_tS + 1000) * (n + m + 1) * (t + 1) * L ^ 2)
    (hini : c_ini ≤ (6000 * (a + 12) + 5000) * (n + 1) * D_ζ ^ 2 * L ^ 2)
    (hseg : c_seg ≤ b * (C_seg * (n + m + 1) * D_ζ ^ 2 * (t + 1) * L ^ d_cost + 2) + 1)
    (hpk : c_pk ≤ 30 * (n * k_JL) + 15 * k_JL + 100) :
    c_pre + c_ini + 1 + c_seg + c_pk ≤
      (C_seg + (500 * (a + 12) + 20 * d_tS + C_tS + 1000) +
        (6000 * (a + 12) + 5000) + 5000 * (a + 12) + 500) *
      ((n + m + 1) * D_ζ ^ 2 * (b + 1) * (t + 1) + xsLen + 1) * L ^ d_cost := by
  set sz : ℕ := (n + m + 1) * D_ζ ^ 2 * (b + 1) * (t + 1)
  set C_cost : ℕ := C_seg + (500 * (a + 12) + 20 * d_tS + C_tS + 1000) +
    (6000 * (a + 12) + 5000) + 5000 * (a + 12) + 500
  set B_seg : ℕ := C_seg * (n + m + 1) * D_ζ ^ 2 * (t + 1) * L ^ d_cost
  have hsz_le : sz ≤ sz + xsLen + 1 := by omega
  have hLp2 : L ^ 2 ≤ L ^ d_cost := Nat.pow_le_pow_right hL1 hd2
  have hLp1 : L ≤ L ^ d_cost := by
    simpa only [pow_one] using Nat.pow_le_pow_right hL1 (by omega : 1 ≤ d_cost)
  have hLp0 : 1 ≤ L ^ d_cost := Nat.one_le_pow _ _ hL1
  have hDζ1 : 1 ≤ D_ζ ^ 2 := Nat.pow_pos (by omega)
  have h1x : 1 ≤ sz * L ^ d_cost := by
    dsimp only [sz]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hDζ1)
      (Nat.succ_pos _)) (Nat.succ_pos _)) hLp0
  have h1 : b * (B_seg + 2) + 1 ≤ (C_seg + 5) * sz * L ^ d_cost := by
    have hB2 : B_seg + 2 ≤ (C_seg + 2) * (n + m + 1) * D_ζ ^ 2 * (t + 1) * L ^ d_cost := by
      have hpos : 1 ≤ (n + m + 1) * D_ζ ^ 2 * (t + 1) * L ^ d_cost :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hDζ1) (Nat.succ_pos _)) hLp0
      have hdist : (C_seg + 2) * (n + m + 1) * D_ζ ^ 2 * (t + 1) * L ^ d_cost =
          B_seg + 2 * ((n + m + 1) * D_ζ ^ 2 * (t + 1) * L ^ d_cost) := by dsimp [B_seg]; ring
      omega
    have hmul := Nat.mul_le_mul (show b ≤ b + 1 by omega) hB2
    have hring : (b + 1) * ((C_seg + 2) * (n + m + 1) * D_ζ ^ 2 * (t + 1) * L ^ d_cost) =
        (C_seg + 2) * sz * L ^ d_cost := by dsimp [sz]; ring
    have hdist : (C_seg + 5) * sz * L ^ d_cost =
        (C_seg + 2) * sz * L ^ d_cost + 3 * (sz * L ^ d_cost) := by ring
    omega
  have h2 : (500 * (a + 12) + 20 * d_tS + C_tS + 1000) * (n + m + 1) * (t + 1) * L ^ 2 ≤
      (500 * (a + 12) + 20 * d_tS + C_tS + 1000) * sz * L ^ d_cost := by
    have hsub : (n + m + 1) * (t + 1) ≤ sz := by
      dsimp only [sz]
      have : 1 ≤ D_ζ ^ 2 * (b + 1) := Nat.mul_pos hDζ1 (Nat.succ_pos _)
      calc (n + m + 1) * (t + 1) = (n + m + 1) * (t + 1) * 1 := by ring
        _ ≤ (n + m + 1) * (t + 1) * (D_ζ ^ 2 * (b + 1)) := Nat.mul_le_mul_left _ this
        _ = (n + m + 1) * D_ζ ^ 2 * (b + 1) * (t + 1) := by ring
    calc _ = (500 * (a + 12) + 20 * d_tS + C_tS + 1000) * ((n + m + 1) * (t + 1)) * L ^ 2 := by ring
      _ ≤ (500 * (a + 12) + 20 * d_tS + C_tS + 1000) * sz * L ^ d_cost :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hsub) hLp2
  have hsub_nD : (n + 1) * D_ζ ^ 2 ≤ sz := by
    dsimp only [sz]
    have hnm : n + 1 ≤ n + m + 1 := by omega
    have hbt : 1 ≤ (b + 1) * (t + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    calc (n + 1) * D_ζ ^ 2 ≤ (n + m + 1) * D_ζ ^ 2 := Nat.mul_le_mul_right _ hnm
      _ ≤ ((n + m + 1) * D_ζ ^ 2) * ((b + 1) * (t + 1)) := Nat.le_mul_of_pos_right _ hbt
      _ = (n + m + 1) * D_ζ ^ 2 * (b + 1) * (t + 1) := by ring
  have h3 : (6000 * (a + 12) + 5000) * (n + 1) * D_ζ ^ 2 * L ^ 2 ≤
      (6000 * (a + 12) + 5000) * sz * L ^ d_cost := by
    calc _ = (6000 * (a + 12) + 5000) * ((n + 1) * D_ζ ^ 2) * L ^ 2 := by ring
      _ ≤ (6000 * (a + 12) + 5000) * sz * L ^ d_cost :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hsub_nD) hLp2
  have h4 : 30 * (n * k_JL) + 15 * k_JL + 110 ≤
      (5000 * (a + 12) + 200) * sz * L ^ d_cost := by
    have hnk : n * k_JL ≤ (100 * (a + 12)) * sz * L ^ d_cost := by
      calc n * k_JL ≤ (n + 1) * ((100 * (a + 12)) * D_ζ ^ 2 * L) := Nat.mul_le_mul (by omega) hk_le
        _ = (100 * (a + 12)) * ((n + 1) * D_ζ ^ 2) * L := by ring
        _ ≤ (100 * (a + 12)) * sz * L ^ d_cost :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hsub_nD) hLp1
    have hk' : k_JL ≤ (100 * (a + 12)) * sz * L ^ d_cost :=
      (Nat.le_mul_of_pos_left _ (by omega)).trans hnk
    have h4500 : 30 * ((100 * (a + 12)) * sz * L ^ d_cost) +
        15 * ((100 * (a + 12)) * sz * L ^ d_cost) + 110 * (sz * L ^ d_cost) ≤
        (5000 * (a + 12) + 200) * sz * L ^ d_cost := by
      have : 30 * ((100 * (a + 12)) * sz * L ^ d_cost) +
          15 * ((100 * (a + 12)) * sz * L ^ d_cost) + 110 * (sz * L ^ d_cost) =
          (4500 * (a + 12) + 110) * (sz * L ^ d_cost) := by ring
      have hR : (5000 * (a + 12) + 200) * sz * L ^ d_cost =
          (5000 * (a + 12) + 200) * (sz * L ^ d_cost) := by ring
      rw [this, hR]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have h5 : C_cost * sz * L ^ d_cost ≤ C_cost * (sz + xsLen + 1) * L ^ d_cost :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsz_le)
  have hdist : C_cost * sz * L ^ d_cost =
      (C_seg + 5) * sz * L ^ d_cost +
      (500 * (a + 12) + 20 * d_tS + C_tS + 1000) * sz * L ^ d_cost +
      (6000 * (a + 12) + 5000) * sz * L ^ d_cost +
      (5000 * (a + 12) + 200) * sz * L ^ d_cost +
      295 * sz * L ^ d_cost := by dsimp [C_cost]; ring
  omega

-- Cost bound of `sketchFullRegion`.

theorem sketchRegion_cost_bound (a C_tS d_tS C_cS d_cS : ℕ)
    (sddRun : List ℕ × List ℕ → Output) (R_sdd : VerifiedRegion sddRun)
    (hSDD_cost : ∀ (I : SDDInput) (sl : List ℕ),
      R_sdd.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode I), sl) ≤
        C_cS * (PublicInput.size I + sl.length + 1) * (logScale I) ^ d_cS)
    (x : SketchInput) (xs : List ℕ) :
    let S := x.1; let L := logScale x
    let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    let C_logS : ℕ := 12000000000 * (a + 12) + 2100
    let C_it : ℕ := 4000000000 * (a + 12) + 500
    let C_sl : ℕ := C_tS * (C_it + 1) * C_logS ^ d_tS
    let C_sddSt : ℕ := C_cS * (C_it + 1 + C_sl + 1) * C_logS ^ d_cS + 6 * C_sl + 200
    let C_mCol : ℕ := C_sddSt + 100
    let C_tay : ℕ := (100 * (a + 12)) * (C_mCol + 20) + 10
    let C_seg : ℕ := 30 * (C_tay + 5) + (6000 * (a + 12) + 5000) + 200
    let C_cost : ℕ := C_seg + (500 * (a + 12) + 20 * d_tS + C_tS + 1000) +
      (6000 * (a + 12) + 5000) + 5000 * (a + 12) + 500
    let d_cost : ℕ := d_tS + d_cS + 4
    (sketchFullRegion a C_tS d_tS sddRun R_sdd).plan.cost (raw, xs) ≤
      C_cost * (PublicInput.size x + xs.length + 1) * L ^ d_cost := by
  intro S L raw C_logS C_it C_sl C_sddSt C_mCol C_tay C_seg C_cost d_cost
  have hV : S.Valid := x.2
  have hL1 : 1 ≤ L := by change 1 ≤ Nat.clog 2 S.R + 1; omega
  set P := mkSketchParams a S
  obtain ⟨prep, hprep_eq⟩ : ∃ p, sketchPreprocess a C_tS d_tS raw = p := ⟨_, rfl⟩
  have hprep : SketchPreprocSpec a C_tS d_tS S prep := by
    rw [← hprep_eq]; exact sketchPreprocess_spec a C_tS d_tS S hV
  have hpb := sketchParams_poly_bounds a C_tS d_tS x
  dsimp only at hpb
  have hk_le : P.k_JL ≤ (100 * (a + 12)) * S.D_ζ ^ 2 * L := hpb.2.1
  obtain ⟨init, hinit_eq⟩ : ∃ z, sketchInitYFn (prep, xs) = z := ⟨_, rfl⟩
  have hinit_meta := sketchInitY_cost_meta a C_tS d_tS S prep hprep xs
  dsimp only at hinit_meta
  rw [hinit_eq] at hinit_meta
  have hsegLoop_c := segLoop_cost_le a C_tS d_tS C_cS d_cS sddRun R_sdd hSDD_cost x prep hprep xs init hinit_eq
  have hpre_c : (sketchPreprocessRegion a C_tS d_tS).plan.cost raw ≤
      (500 * (a + 12) + 20 * d_tS + C_tS + 1000) * (S.n + S.m + 1) * (S.t + 1) * L ^ 2 :=
    sketchPreprocessRegion_cost a C_tS d_tS x
  have hini_c : sketchInitYRegion.plan.cost (prep, xs) ≤
      (6000 * (a + 12) + 5000) * (S.n + 1) * S.D_ζ ^ 2 * L ^ 2 :=
    sketchInitYRegion_cost a C_tS d_tS x prep hprep xs
  have hseg_inv := seg_yCap_inv sddRun P.b ((P.b, 0, init.1.1), init.1.2, init.2)
    (hinit_meta.2.1.trans hinit_meta.2.2.1.symm)
    (by rw [hinit_meta.1, hprep.yCap_eq]; exact hinit_meta.2.2.2.1)
    (by rw [hinit_meta.1, hprep.yCap_eq]; exact hinit_meta.2.2.2.2)
  have hpk_c : sketchPackRegion.plan.cost
        (Countdown.run segDone (segStepFn sddRun) P.b ((P.b, 0, init.1.1), init.1.2, init.2)) ≤
      30 * (S.n * P.k_JL) + 15 * P.k_JL + 100 := by
    have h := sketchPackRegion_cost
      (Countdown.run segDone (segStepFn sddRun) P.b ((P.b, 0, init.1.1), init.1.2, init.2))
    rw [hseg_inv.1, hinit_meta.1, hprep.n_eq, hprep.k_eq] at h
    dsimp only at h
    rw [← hinit_meta.1] at h
    exact h
  have hb_init : init.2.1.1.1.2.2.2 = P.b := by rw [hinit_meta.1]; exact hprep.b_eq
  have hCseg_eq : C_seg = sketchCSeg a C_tS d_tS C_cS d_cS := rfl
  have hsz_x : PublicInput.size x = (S.n + S.m + 1) * S.D_ζ ^ 2 * (P.b + 1) * (S.t + 1) := rfl
  dsimp only [C_cost, d_cost]
  rw [sketchFullRegion_cost_eq a C_tS d_tS sddRun R_sdd raw xs prep hprep_eq init hinit_eq P.b hb_init,
    hsz_x, hCseg_eq]
  exact sketchCost_arith_combine a C_tS d_tS (sketchCSeg a C_tS d_tS C_cS d_cS) (d_tS + d_cS + 4)
    S.n S.m S.D_ζ P.b S.t P.k_JL L xs.length
    ((sketchPreprocessRegion a C_tS d_tS).plan.cost raw)
    (sketchInitYRegion.plan.cost (prep, xs))
    (Countdown.charge segDone (segStepFn sddRun) (segStepRegion sddRun R_sdd).plan.cost
      P.b ((P.b, 0, init.1.1), init.1.2, init.2))
    (sketchPackRegion.plan.cost
      (Countdown.run segDone (segStepFn sddRun) P.b ((P.b, 0, init.1.1), init.1.2, init.2)))
    hV.n_ge2 hV.D_ζ_ge4 hL1 (by omega) hk_le
    hpre_c hini_c hsegLoop_c hpk_c

-- Helper: adaptive tape risk `≤ 1 / S.R^a` and exact `y.1 = 1 ∧ x.accepts y` off the bad event.

end BlockFlow.Word.DirectedSpectral
