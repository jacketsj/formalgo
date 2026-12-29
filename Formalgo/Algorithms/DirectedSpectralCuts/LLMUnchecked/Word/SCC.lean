import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SCCTopo

set_option linter.all false

/-!
# Linear-Time SCC Tree-Sum Strictly-Interior Circulation (`DirectedSpectral/SCC.lean`)

Re-exports `BlockFlow.Word.DirectedSpectral.SCCTopo` (`sccTopo`, `sccTopoRegion`, `sccTopo_spec`,
`scc_topological_order`, `scc_mutually_reachable_iff`) and builds the compiled `O(n + m + 1)`
small-word `VerifiedRegion` constructing a strictly-interior integer circulation `h` supported on
`E_in`:
- `∀ e ∈ E_in, 1 ≤ h[e] ≤ 2 * m + 1`, and `∀ e ∉ E_in, h[e] = 0`,
- Exact circulation: `∀ v, G.inflow h v = 0`,
- `O(n + m + 1)` compiled `VerifiedRegion` cost (`sccInteriorCircFromTopoRegion`,
  `sccInteriorCircRegion`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open BlockFlow
open BlockFlow.Word.Applications.Multi

/-! ## 1. Pick One Root per SCC (`pickRoots`, `pickRootsRegion`) -/

/-- Pick one canonical root per SCC: `((rem, v), (comp, hasRoot, roots, isRoot))`. -/
private abbrev PickRootState := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)

private def pickRootRem (s : PickRootState) : ℕ := s.1.1
private def pickRootFlag (_ : PickRootState) : ℕ := 0

private def pickRootStep (s : PickRootState) : PickRootState :=
  let rem := s.1.1
  let v := s.1.2
  let comp := s.2.1
  let hasRoot := s.2.2.1
  let roots := s.2.2.2.1
  let isRoot := s.2.2.2.2
  let c := comp.getD v 0
  if hasRoot.getD c 0 = 0 then
    ((rem - 1, v + 1), (comp, hasRoot.set c 1, roots.set c v, isRoot.set v 1))
  else
    ((rem - 1, v + 1), (comp, hasRoot, roots, isRoot))

private noncomputable def pickRootStepRegion : VerifiedRegion pickRootStep :=
  verified_action(pickRootStep)

private noncomputable def pickRootProbe : CheckedProbe (Countdown.more pickRootRem pickRootFlag) :=
  compile_checked_probe(Countdown.more pickRootRem pickRootFlag)

private def pickRootBound :
    IterationBound (Kernel.call pickRootStep pickRootStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21,
      h221.widen (by omega), h2221.widen (by omega), h2222.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hcmp, hhr, hrt, hir⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    unfold pickRootStep; dsimp only
    split_ifs <;> dsimp only
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hcmp,
        SizeOK.rowSet (hhr.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hrt.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hir.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hcmp,
        hhr.widen (by omega), hrt.widen (by omega), hir.widen (by omega)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hv, hcmp, hhr, hrt, hir⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), hv.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨hcmp.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hhr.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hrt.widen (by omega), hir.widen (by omega)⟩⟩⟩⟩

private instance : Growth pickRootRem := by unfold pickRootRem; infer_instance

private noncomputable def pickRootLoopRegion :
    VerifiedRegion (Countdown.output pickRootRem pickRootFlag pickRootStep) :=
  VerifiedRegion.countdown pickRootRem pickRootFlag pickRootStep pickRootStepRegion pickRootProbe
    (fun s _ => by unfold pickRootRem pickRootStep; dsimp only; split_ifs <;> rfl) pickRootBound

private theorem pickRootLoopRegion_cost (s : PickRootState) :
    pickRootLoopRegion.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one pickRootFlag pickRootStep s.1.1 s

/-- Pick one root per SCC: `((n, numComps), comp) ↦ (roots, isRoot)`. -/
def pickRoots (x : (ℕ × ℕ) × List ℕ) : List ℕ × List ℕ :=
  let n := x.1.1
  let nc := x.1.2
  let res := Countdown.output pickRootRem pickRootFlag pickRootStep
    ((n, 0), (x.2, List.replicate nc 0, List.replicate nc 0, List.replicate n 0))
  (res.2.2.2.1, res.2.2.2.2)

private noncomputable def pickRootsRegion : VerifiedRegion pickRoots :=
  (verified_moving_action (fun x : (ℕ × ℕ) × List ℕ => (x.1.2, x)))
    |>.thenDo (zerosRegion.first ((ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × ((ℕ × ℕ) × List ℕ) => (z.2.1.2, (z.1, z.2))))
    |>.thenDo (zerosRegion.first (List ℕ × ((ℕ × ℕ) × List ℕ)))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × ((ℕ × ℕ) × List ℕ)) =>
      (z.2.2.1.1, (z.1, z.2))))
    |>.thenDo (zerosRegion.first (List ℕ × (List ℕ × ((ℕ × ℕ) × List ℕ))))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × (List ℕ × ((ℕ × ℕ) × List ℕ))) =>
      (((z.2.2.2.1.1, 0), (z.2.2.2.2, z.2.2.1, z.2.1, z.1)) : PickRootState)))
    |>.thenDo pickRootLoopRegion
    |>.thenDo (verified_moving_action (fun s : PickRootState => (s.2.2.2.1, s.2.2.2.2)))
    |>.congr (fun _ => rfl)

private theorem pickRootsRegion_cost (x : (ℕ × ℕ) × List ℕ) :
    pickRootsRegion.plan.cost x ≤ 10 * x.1.1 + 13 * x.1.2 + 30 := by
  dsimp only [pickRootsRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have h1 := pickRootLoopRegion_cost
    ((x.1.1, 0), (x.2, List.replicate x.1.2 0, List.replicate x.1.2 0, List.replicate x.1.1 0))
  dsimp only at h1 ⊢
  omega

private theorem pickRoots_lens (x : (ℕ × ℕ) × List ℕ) :
    (pickRoots x).1.length = x.1.2 ∧ (pickRoots x).2.length = x.1.1 := by
  have hlen : ∀ (k : ℕ) (s : PickRootState),
      (Countdown.run pickRootFlag pickRootStep k s).2.2.2.1.length = s.2.2.2.1.length ∧
      (Countdown.run pickRootFlag pickRootStep k s).2.2.2.2.length = s.2.2.2.2.length := by
    intro k; induction k with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro s; simp only [Countdown.run, pickRootFlag, if_true]
      have hstep : (pickRootStep s).2.2.2.1.length = s.2.2.2.1.length ∧
          (pickRootStep s).2.2.2.2.length = s.2.2.2.2.length := by
        unfold pickRootStep; dsimp only; split_ifs <;> simp
      exact ⟨(ih (pickRootStep s)).1.trans hstep.1, (ih (pickRootStep s)).2.trans hstep.2⟩
  unfold pickRoots; dsimp only [Countdown.output, pickRootRem]
  have h := hlen x.1.1
    ((x.1.1, 0), (x.2, List.replicate x.1.2 0, List.replicate x.1.2 0, List.replicate x.1.1 0))
  simpa using h

/-! ## 2. Initialize Intra-SCC Arcs & Reverse-Order Tree Summation -/

/-- Initialize `h[e] = intraMask[e]`, `outAcc[tails[e]] += intraMask[e]`,
`inAcc[heads[e]] += intraMask[e]`. -/
private abbrev InitIntraState :=
  (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def initIntraRem (s : InitIntraState) : ℕ := s.1.1
private def initIntraFlag (_ : InitIntraState) : ℕ := 0

private def initIntraStep (s : InitIntraState) : InitIntraState :=
  let rem := s.1.1
  let e := s.1.2
  let tails := s.2.1
  let heads := s.2.2.1
  let intra := s.2.2.2.1
  let h := s.2.2.2.2.1
  let oa := s.2.2.2.2.2.1
  let ia := s.2.2.2.2.2.2
  if intra.getD e 0 = 1 then
    let u := tails.getD e 0
    let v := heads.getD e 0
    ((rem - 1, e + 1),
     (tails, heads, intra, h.set e 1, oa.set u (oa.getD u 0 + 1), ia.set v (ia.getD v 0 + 1)))
  else
    ((rem - 1, e + 1), (tails, heads, intra, h, oa, ia))

private noncomputable def initIntraStepRegion : VerifiedRegion initIntraStep :=
  verified_action(initIntraStep)

private noncomputable def initIntraProbe :
    CheckedProbe (Countdown.more initIntraRem initIntraFlag) :=
  compile_checked_probe(Countdown.more initIntraRem initIntraFlag)

private def initIntraBound :
    IterationBound (Kernel.call initIntraStep initIntraStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    obtain ⟨h222221, h222222⟩ := SizeOK.pair_iff.mp h22222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21, h221, h2221,
      h22221.widen (by omega), h222221.widen (by omega), h222222.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, he, htl, hhd, hint, hh, hoa, hia⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem
    have hev := SizeOK.nat_iff.mp he
    unfold initIntraStep; dsimp only
    split_ifs <;> dsimp only
    · have hoav := sizeOK_getD_lt hoa (by omega) (s.2.1.getD s.1.2 0)
      have hiav := sizeOK_getD_lt hia (by omega) (s.2.2.1.getD s.1.2 0)
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), htl, hhd, hint,
        SizeOK.rowSet (hh.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hoa.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hia.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), htl, hhd, hint,
        hh.widen (by omega), hoa.widen (by omega), hia.widen (by omega)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, he, htl, hhd, hint, hh, hoa, hia⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), he.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨htl.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hhd.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hint.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hh.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hoa.widen (by omega), hia.widen (by omega)⟩⟩⟩⟩⟩⟩

private instance : Growth initIntraRem := by unfold initIntraRem; infer_instance

private noncomputable def initIntraLoopRegion :
    VerifiedRegion (Countdown.output initIntraRem initIntraFlag initIntraStep) :=
  VerifiedRegion.countdown initIntraRem initIntraFlag initIntraStep
    initIntraStepRegion initIntraProbe
    (fun s _ => by unfold initIntraRem initIntraStep; dsimp only; split_ifs <;> rfl) initIntraBound

private theorem initIntraLoopRegion_cost (s : InitIntraState) :
    initIntraLoopRegion.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one initIntraFlag initIntraStep s.1.1 s

/-- Reverse-BFS-order subtree summation (with `cap` clamp for polynomial `IterationBound`):
`((rem, cap), (q, isRoot, par, nearEnd, h, acc))`. -/
private abbrev TreeSumState :=
  (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def treeSumRem (s : TreeSumState) : ℕ := s.1.1
private def treeSumFlag (_ : TreeSumState) : ℕ := 0

private def treeSumStep (s : TreeSumState) : TreeSumState :=
  let rem := s.1.1
  let cap := s.1.2
  let q := s.2.1
  let isRoot := s.2.2.1
  let par := s.2.2.2.1
  let nearEnd := s.2.2.2.2.1
  let h := s.2.2.2.2.2.1
  let acc := s.2.2.2.2.2.2
  let j := rem - 1
  let v := q.getD j 0
  if isRoot.getD v 0 = 0 then
    let e := par.getD v 0
    let d := min cap (acc.getD v 0)
    let p := nearEnd.getD e 0
    ((j, cap), (q, isRoot, par, nearEnd, h.set e (h.getD e 0 + d), acc.set p (acc.getD p 0 + d)))
  else
    ((j, cap), (q, isRoot, par, nearEnd, h, acc))

private noncomputable def treeSumStepRegion : VerifiedRegion treeSumStep :=
  verified_action(treeSumStep)

private noncomputable def treeSumProbe : CheckedProbe (Countdown.more treeSumRem treeSumFlag) :=
  compile_checked_probe(Countdown.more treeSumRem treeSumFlag)

private theorem ts_le_mk1 (m k : ℕ) : m ≤ m * (k + 1) + m :=
  Nat.le_add_left m (m * (k + 1))

private theorem ts_step_eq (m k : ℕ) :
    m * (k + 1) + m + m = m * (k + 1 + 1) + m := by
  ring

private theorem ts_le_step (m k : ℕ) :
    m * (k + 1) + m ≤ m * (k + 1 + 1) + m := by
  rw [← ts_step_eq]; exact Nat.le_add_right _ _

private theorem ts_mk_le_fit (m k : ℕ) : m + k ≤ m * (k + 1) + m + k := by
  have := Nat.le_add_left m (m * (k + 1)); omega

private theorem ts_m_le_fit (m k : ℕ) : m ≤ m * (k + 1) + m + k := by
  have := Nat.le_add_left m (m * (k + 1)); omega

private def treeSumBound :
    IterationBound (Kernel.call treeSumStep treeSumStepRegion.plan.cost) where
  cap := bilinearEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK m s.1.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2.1 ∧
      SizeOK (m * (k + 1) + m) s.2.2.2.2.2.1 ∧ SizeOK (m * (k + 1) + m) s.2.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    obtain ⟨h222221, h222222⟩ := SizeOK.pair_iff.mp h22222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12, h21, h221, h2221, h22221,
      h222221.widen (ts_le_mk1 m 0), h222222.widen (ts_le_mk1 m 0)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hcap, hq, hir, hpar, hne, hh, hacc⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem
    have hcapv := SizeOK.nat_iff.mp hcap
    have hpos : 0 < m * (k + 1) + m := Nat.lt_of_lt_of_le hm (ts_le_mk1 m k)
    have hw : m * (k + 1) + m ≤ m * (k + 1 + 1) + m := ts_le_step m k
    have heq : m * (k + 1) + m + m = m * (k + 1 + 1) + m := ts_step_eq m k
    unfold treeSumStep; dsimp only
    split_ifs <;> dsimp only
    · have hd_le : min s.1.2 (s.2.2.2.2.2.2.getD (s.2.1.getD (s.1.1 - 1) 0) 0) < m :=
        lt_of_le_of_lt (Nat.min_le_left _ _) hcapv
      have hh_lt := sizeOK_getD_lt hh hpos (s.2.2.2.1.getD (s.2.1.getD (s.1.1 - 1) 0) 0)
      have hacc_lt := sizeOK_getD_lt hacc hpos
        (s.2.2.2.2.1.getD (s.2.2.2.1.getD (s.2.1.getD (s.1.1 - 1) 0) 0) 0)
      have h1 : s.2.2.2.2.2.1.getD (s.2.2.2.1.getD (s.2.1.getD (s.1.1 - 1) 0) 0) 0 +
          min s.1.2 (s.2.2.2.2.2.2.getD (s.2.1.getD (s.1.1 - 1) 0) 0) <
          m * (k + 1 + 1) + m := by
        rw [← heq]; exact Nat.add_lt_add hh_lt hd_le
      have h2 : s.2.2.2.2.2.2.getD
          (s.2.2.2.2.1.getD (s.2.2.2.1.getD (s.2.1.getD (s.1.1 - 1) 0) 0) 0) 0 +
          min s.1.2 (s.2.2.2.2.2.2.getD (s.2.1.getD (s.1.1 - 1) 0) 0) <
          m * (k + 1 + 1) + m := by
        rw [← heq]; exact Nat.add_lt_add hacc_lt hd_le
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hcap, hq, hir, hpar, hne,
        SizeOK.rowSet (hh.widen hw) (SizeOK.nat_iff.mpr h1),
        SizeOK.rowSet (hacc.widen hw) (SizeOK.nat_iff.mpr h2)⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hcap, hq, hir, hpar, hne,
        hh.widen hw, hacc.widen hw⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hcap, hq, hir, hpar, hne, hh, hacc⟩ := hst
    change SizeOK (m * (k + 1) + m + k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (ts_mk_le_fit m k), hcap.widen (ts_m_le_fit m k)⟩,
       SizeOK.pair_iff.mpr ⟨hq.widen (ts_m_le_fit m k),
        SizeOK.pair_iff.mpr ⟨hir.widen (ts_m_le_fit m k),
         SizeOK.pair_iff.mpr ⟨hpar.widen (ts_m_le_fit m k),
          SizeOK.pair_iff.mpr ⟨hne.widen (ts_m_le_fit m k),
           SizeOK.pair_iff.mpr ⟨hh.widen (by omega), hacc.widen (by omega)⟩⟩⟩⟩⟩⟩

private instance : Growth treeSumRem := by unfold treeSumRem; infer_instance

private noncomputable def treeSumLoopRegion :
    VerifiedRegion (Countdown.output treeSumRem treeSumFlag treeSumStep) :=
  VerifiedRegion.countdown treeSumRem treeSumFlag treeSumStep treeSumStepRegion treeSumProbe
    (fun s _ => by unfold treeSumRem treeSumStep; dsimp only; split_ifs <;> rfl) treeSumBound

private theorem treeSumLoopRegion_cost (s : TreeSumState) :
    treeSumLoopRegion.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one treeSumFlag treeSumStep s.1.1 s

/-! ## 3. Staged Compilation of `sccInteriorCircFromTopo` and `sccInteriorCirc` -/

/-- Strictly-interior integer circulation `h` on `E_in`, given `(g, topo)`. -/
def sccInteriorCircFromTopo (x : FlatGraph × SccTopoOut) : List ℕ :=
  let g := x.1
  let topo := x.2
  let n := g.1.1
  let m := g.1.2
  let tails := g.2.1
  let heads := g.2.2
  let nc := topo.1
  let comp := topo.2.1
  let intra := topo.2.2
  let fwd := buildFlatCSR ((n, m), tails)
  let bwd := buildFlatCSR ((n, m), heads)
  let pr := pickRoots ((n, nc), comp)
  let roots := pr.1
  let isRoot := pr.2
  let bfsF := multiIntraBFS ((n, m, nc), (fwd.1, fwd.2, heads, intra, roots))
  let bfsB := multiIntraBFS ((n, m, nc), (bwd.1, bwd.2, tails, intra, roots))
  let init := Countdown.output initIntraRem initIntraFlag initIntraStep
    ((m, 0), (tails, heads, intra, List.replicate m 0, List.replicate n 0, List.replicate n 0))
  let h0 := init.2.2.2.2.1
  let oa0 := init.2.2.2.2.2.1
  let ia0 := init.2.2.2.2.2.2
  let h1 := (Countdown.output treeSumRem treeSumFlag treeSumStep
    ((n, m), (bfsF.2.2.1, isRoot, bfsF.2.2.2, tails, h0, oa0))).2.2.2.2.2.1
  (Countdown.output treeSumRem treeSumFlag treeSumStep
    ((n, m), (bfsB.2.2.1, isRoot, bfsB.2.2.2, heads, h1, ia0))).2.2.2.2.2.1

/-- Standalone strictly-interior integer circulation on `E_in` from `FlatGraph`. -/
def sccInteriorCirc (g : FlatGraph) : List ℕ :=
  sccInteriorCircFromTopo (g, sccTopo g)

private noncomputable def clone4NatRegion :
    VerifiedRegion (fun xs : List ℕ => ((xs, xs), (xs, xs))) :=
  (((copyNatListRegion.thenDo (copyNatListRegion.first (List ℕ))).thenDo
    (verified_moving_action (fun z : (List ℕ × List ℕ) × List ℕ => (z.2, z.1)))).thenDo
    (copyNatListRegion.first (List ℕ × List ℕ))).congr (fun _ => rfl)

private theorem clone4NatRegion_cost (xs : List ℕ) :
    clone4NatRegion.plan.cost xs = 21 * xs.length + 13 := by
  dsimp only [clone4NatRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  omega

private noncomputable def clone3NatRegion :
    VerifiedRegion (fun xs : List ℕ => (xs, (xs, xs))) :=
  ((copyNatListRegion.thenDo (copyNatListRegion.first (List ℕ))).thenDo
    (verified_moving_action (fun z : (List ℕ × List ℕ) × List ℕ => (z.1.1, (z.1.2, z.2))))).congr
    (fun _ => rfl)

private theorem clone3NatRegion_cost (xs : List ℕ) :
    clone3NatRegion.plan.cost xs = 14 * xs.length + 9 := by
  dsimp only [clone3NatRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  omega

-- Stage 0: clone `(tails, heads, intra)` for downstream passes.
private abbrev CircPrepOut :=
  ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)) ×
    ((List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ))

private def circPrepFn (x : FlatGraph × SccTopoOut) : CircPrepOut :=
  let g := x.1; let t := x.2
  (((g.1.1, g.1.2, t.1), (g.2.1, g.2.1, g.2.1, g.2.1)),
   ((g.2.2, g.2.2, g.2.2, g.2.2), (t.2.1, t.2.2, t.2.2, t.2.2)))

private noncomputable def circPrepRegion : VerifiedRegion circPrepFn :=
  (verified_moving_action (fun x : FlatGraph × SccTopoOut =>
        (x.1.2.1, ((x.1.1.1, x.1.1.2, x.2.1), (x.1.2.2, x.2.2.1, x.2.2.2)))))
    |>.thenDo (clone4NatRegion.first ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
          ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) =>
        (z.2.2.1, (z.2.1, z.1, z.2.2.2))))
    |>.thenDo (clone4NatRegion.first
      ((ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
          ((ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) =>
        (z.2.2.2.2, (z.2.1, z.2.2.1, z.1, z.2.2.2.1))))
    |>.thenDo (clone3NatRegion.first
      ((ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
        ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × (List ℕ × List ℕ)) ×
          ((ℕ × ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) ×
            ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ) =>
        (((z.2.1, (z.2.2.1.1.1, z.2.2.1.1.2, z.2.2.1.2.1, z.2.2.1.2.2)),
          ((z.2.2.2.1.1.1, z.2.2.2.1.1.2, z.2.2.2.1.2.1, z.2.2.2.1.2.2),
           (z.2.2.2.2, z.1.1, z.1.2.1, z.1.2.2))) : CircPrepOut)))
    |>.congr (fun _ => rfl)

private theorem circPrepRegion_cost (x : FlatGraph × SccTopoOut) :
    circPrepRegion.plan.cost x =
      21 * x.1.2.1.length + 21 * x.1.2.2.length + 14 * x.2.2.2.length + 39 := by
  dsimp only [circPrepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, clone4NatRegion_cost, clone3NatRegion_cost]
  omega

-- Stage A1: build forward and backward CSRs.
private abbrev CircStageA1Mid :=
  ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) ×
    ((List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ))

private abbrev CircStageA1Carry :=
  ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) ×
    (List ℕ × List ℕ × List ℕ × (List ℕ × List ℕ × List ℕ × List ℕ))

private abbrev CircStageA1Out := (List ℕ × List ℕ) × CircStageA1Carry

private def circStageA1Fn (z : CircPrepOut) : CircStageA1Out :=
  let fwd := buildFlatCSR ((z.1.1.1, z.1.1.2.1), z.1.2.1)
  let bwd := buildFlatCSR ((z.1.1.1, z.1.1.2.1), z.2.1.1)
  (bwd,
   ((z.1.1, (fwd.1, fwd.2, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2)),
    (z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2, z.2.2)))

private noncomputable def circStageA1Region : VerifiedRegion circStageA1Fn :=
  ((verified_moving_action (fun z : CircPrepOut =>
      (((z.1.1.1, z.1.1.2.1), z.1.2.1),
       (((z.1.1, (z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2)), z.2) : CircStageA1Mid))))
    |>.thenDo (buildFlatCSRRegion.first CircStageA1Mid)
    |>.thenDo (verified_moving_action (fun z : (List ℕ × List ℕ) × CircStageA1Mid =>
      (((z.2.1.1.1, z.2.1.1.2.1), z.2.2.1.1),
       (((z.2.1.1, (z.1.1, z.1.2, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2)),
         (z.2.2.1.2.1, z.2.2.1.2.2.1, z.2.2.1.2.2.2, z.2.2.2)) : CircStageA1Carry))))
    |>.thenDo (buildFlatCSRRegion.first CircStageA1Carry))
    |>.congr (fun _ => rfl)

private theorem circStageA1Region_cost (z : CircPrepOut) :
    circStageA1Region.plan.cost z =
      1 + buildFlatCSRRegion.plan.cost ((z.1.1.1, z.1.1.2.1), z.1.2.1) +
        1 + buildFlatCSRRegion.plan.cost ((z.1.1.1, z.1.1.2.1), z.2.1.1) := by
  dsimp only [circStageA1Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]

-- Stage A2: pickRoots + clone `roots` and `isRoot` (2x each).
private abbrev CircStageACarry :=
  ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)) ×
    ((List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ))

private abbrev CircStageA2Out :=
  (List ℕ × List ℕ) × ((List ℕ × List ℕ) × CircStageACarry)

private def circStageA2Fn (z : CircStageA1Out) : CircStageA2Out :=
  let pr := pickRoots ((z.2.1.1.1, z.2.1.1.2.2), z.2.2.2.2.2.1)
  ((pr.2, pr.2),
   ((pr.1, pr.1),
    ((z.2.1.1, (z.2.1.2.1, z.2.1.2.2.1, z.1.1, z.1.2)),
     ((z.2.1.2.2.2.1, z.2.1.2.2.2.2.1, z.2.1.2.2.2.2.2),
      (z.2.2.1, z.2.2.2.1, z.2.2.2.2.1),
      (z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2)))))

private noncomputable def circStageA2Region : VerifiedRegion circStageA2Fn :=
  ((verified_moving_action (fun z : CircStageA1Out =>
      (((z.2.1.1.1, z.2.1.1.2.2), z.2.2.2.2.2.1),
       (((z.2.1.1, (z.2.1.2.1, z.2.1.2.2.1, z.1.1, z.1.2)),
         ((z.2.1.2.2.2.1, z.2.1.2.2.2.2.1, z.2.1.2.2.2.2.2),
          (z.2.2.1, z.2.2.2.1, z.2.2.2.2.1),
          (z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2))) : CircStageACarry))))
    |>.thenDo (pickRootsRegion.first CircStageACarry)
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × CircStageACarry => (z.1.1, (z.1.2, z.2))))
    |>.thenDo (copyNatListRegion.first (List ℕ × CircStageACarry))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × (List ℕ × CircStageACarry) => (z.2.1, (z.1, z.2.2))))
    |>.thenDo (copyNatListRegion.first ((List ℕ × List ℕ) × CircStageACarry)))
    |>.congr (fun _ => rfl)

private theorem circStageA2Region_cost (z : CircStageA1Out) :
    circStageA2Region.plan.cost z ≤
      17 * z.2.1.1.1 + 20 * z.2.1.1.2.2 + 45 := by
  dsimp only [circStageA2Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  have hp := pickRootsRegion_cost ((z.2.1.1.1, z.2.1.1.2.2), z.2.2.2.2.2.1)
  have hlen := pickRoots_lens ((z.2.1.1.1, z.2.1.1.2.2), z.2.2.2.2.2.1)
  dsimp only at hp hlen ⊢
  rw [hlen.1, hlen.2]
  omega

-- Stage B: forward & backward `multiIntraBFS`.
private abbrev CircStageBCarry :=
  (ℕ × ℕ) × ((List ℕ × List ℕ) ×
    ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × List ℕ))

private abbrev CircStageBOut := MultiBfsOut × CircStageBCarry

private def circStageBFn (z : CircStageA2Out) : CircStageBOut :=
  let dims := z.2.2.1.1
  let csrs := z.2.2.1.2
  let tls := z.2.2.2.1
  let hds := z.2.2.2.2.1
  let ints := z.2.2.2.2.2
  let bfsF := multiIntraBFS (dims, (csrs.1, csrs.2.1, hds.1, ints.1, z.2.1.1))
  let bfsB := multiIntraBFS (dims, (csrs.2.2.1, csrs.2.2.2, tls.1, ints.2.1, z.2.1.2))
  (bfsB,
   ((dims.1, dims.2.1),
    ((bfsF.2.2.1, bfsF.2.2.2),
     ((z.1.1, z.1.2), (tls.2.1, tls.2.2), (hds.2.1, hds.2.2), ints.2.2))))

private noncomputable def circStageBRegion : VerifiedRegion circStageBFn :=
  ((verified_moving_action
      (fun z : CircStageA2Out =>
        let dims := z.2.2.1.1
        let csrs := z.2.2.1.2
        let tls := z.2.2.2.1
        let hds := z.2.2.2.2.1
        let ints := z.2.2.2.2.2
        (((dims, (csrs.1, csrs.2.1, hds.1, ints.1, z.2.1.1)) : MultiBfsIn),
         ((dims, (csrs.2.2.1, csrs.2.2.2, tls.1, ints.2.1, z.2.1.2)),
          ((z.1.1, z.1.2), (tls.2.1, tls.2.2), (hds.2.1, hds.2.2), ints.2.2)))))
    |>.thenDo (multiIntraBFSRegion.first
      (MultiBfsIn × ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : MultiBfsOut ×
          (MultiBfsIn × ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × List ℕ)) =>
        (z.2.1, (((z.2.1.1.1, z.2.1.1.2.1), ((z.1.2.2.1, z.1.2.2.2), z.2.2)) : CircStageBCarry))))
    |>.thenDo (multiIntraBFSRegion.first CircStageBCarry))
    |>.congr (fun _ => rfl)

private theorem circStageBRegion_cost (z : CircStageA2Out) :
    circStageBRegion.plan.cost z ≤
      55 * z.2.2.1.1.1 + 12 * z.2.2.1.1.2.1 + 12 * z.2.2.1.1.2.2 + 80 := by
  dsimp only [circStageBRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hbf := multiIntraBFSRegion_cost
    (z.2.2.1.1, (z.2.2.1.2.1, z.2.2.1.2.2.1, z.2.2.2.2.1.1, z.2.2.2.2.2.1, z.2.1.1))
  have hbb := multiIntraBFSRegion_cost
    (z.2.2.1.1, (z.2.2.1.2.2.2.1, z.2.2.1.2.2.2.2, z.2.2.2.1.1, z.2.2.2.2.2.2.1, z.2.1.2))
  dsimp only at hbf hbb ⊢
  omega

-- Stage C: allocate zero arrays + run `initIntraLoopRegion`.
private abbrev CircStageCCarry :=
  (ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ) ×
    ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × List ℕ))

private abbrev CircStageCOut :=
  InitIntraState × ((ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ) ×
    (List ℕ × List ℕ) × (List ℕ × List ℕ)))

private def circStageCFn (z : CircStageBOut) : CircStageCOut :=
  let n := z.2.1.1
  let m := z.2.1.2
  let bfsF := z.2.2.1
  let bfsB := (z.1.2.2.1, z.1.2.2.2)
  let rest := z.2.2.2
  let init := Countdown.output initIntraRem initIntraFlag initIntraStep
    ((m, 0), (rest.2.1.1, rest.2.2.1.1, rest.2.2.2,
      List.replicate m 0, List.replicate n 0, List.replicate n 0))
  (init, ((n, m), (bfsF, bfsB, rest.1, (rest.2.1.2, rest.2.2.1.2))))

private noncomputable def circStageCRegion : VerifiedRegion circStageCFn :=
  ((verified_moving_action (fun z : CircStageBOut =>
      (z.2.1.2, ((z.2.1, (z.2.2.1, (z.1.2.2.1, z.1.2.2.2), z.2.2.2)) : CircStageCCarry))))
    |>.thenDo (zerosRegion.first CircStageCCarry)
    |>.thenDo (verified_moving_action (fun z : List ℕ × CircStageCCarry => (z.2.1.1, z)))
    |>.thenDo (zerosRegion.first (List ℕ × CircStageCCarry))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × CircStageCCarry) => (z.2.2.1.1, z)))
    |>.thenDo (zerosRegion.first (List ℕ × (List ℕ × CircStageCCarry)))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × (List ℕ × CircStageCCarry)) =>
        let n := z.2.2.2.1.1
        let m := z.2.2.2.1.2
        let bfsF := z.2.2.2.2.1
        let bfsB := z.2.2.2.2.2.1
        let rest := z.2.2.2.2.2.2
        ((((m, 0), (rest.2.1.1, rest.2.2.1.1, rest.2.2.2, z.2.2.1, z.2.1, z.1)) : InitIntraState),
         ((n, m), (bfsF, bfsB, rest.1, (rest.2.1.2, rest.2.2.1.2))))))
    |>.thenDo (initIntraLoopRegion.first
      ((ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ) ×
        (List ℕ × List ℕ) × (List ℕ × List ℕ)))))
    |>.congr (fun _ => rfl)

private theorem circStageCRegion_cost (z : CircStageBOut) :
    circStageCRegion.plan.cost z ≤ 12 * z.2.1.1 + 10 * z.2.1.2 + 30 := by
  dsimp only [circStageCRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have hi := initIntraLoopRegion_cost
    ((z.2.1.2, 0), (z.2.2.2.2.1.1, z.2.2.2.2.2.1.1, z.2.2.2.2.2.2,
      List.replicate z.2.1.2 0, List.replicate z.2.1.1 0, List.replicate z.2.1.1 0))
  dsimp only at hi ⊢
  omega

-- Stage D: forward & backward `treeSumLoopRegion` and extract `h`.
private def circStageDFn (z : CircStageCOut) : List ℕ :=
  let h1 := (Countdown.output treeSumRem treeSumFlag treeSumStep
    ((z.2.1.1, z.2.1.2),
     (z.2.2.1.1, z.2.2.2.2.1.1, z.2.2.1.2, z.2.2.2.2.2.1,
      z.1.2.2.2.2.1, z.1.2.2.2.2.2.1))).2.2.2.2.2.1
  (Countdown.output treeSumRem treeSumFlag treeSumStep
    ((z.2.1.1, z.2.1.2),
     (z.2.2.2.1.1, z.2.2.2.2.1.2, z.2.2.2.1.2, z.2.2.2.2.2.2,
      h1, z.1.2.2.2.2.2.2))).2.2.2.2.2.1

private noncomputable def circStageDRegion : VerifiedRegion circStageDFn :=
  ((verified_moving_action
      (fun z : CircStageCOut =>
        ((((z.2.1.1, z.2.1.2),
           (z.2.2.1.1, z.2.2.2.2.1.1, z.2.2.1.2, z.2.2.2.2.2.1,
            z.1.2.2.2.2.1, z.1.2.2.2.2.2.1)) : TreeSumState),
         (z.2.1, (z.2.2.2.1.1, z.2.2.2.2.1.2, z.2.2.2.1.2, z.2.2.2.2.2.2,
          z.1.2.2.2.2.2.2)))))
    |>.thenDo (treeSumLoopRegion.first ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : TreeSumState × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) =>
        (((z.2.1.1, z.2.1.2),
          (z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1,
           z.1.2.2.2.2.2.1, z.2.2.2.2.2.2)) : TreeSumState)))
    |>.thenDo treeSumLoopRegion
    |>.thenDo (verified_moving_action (fun s : TreeSumState => s.2.2.2.2.2.1)))
    |>.congr (fun _ => rfl)

private theorem circStageDRegion_cost (z : CircStageCOut) :
    circStageDRegion.plan.cost z ≤ 6 * z.2.1.1 + 10 := by
  dsimp only [circStageDRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set ts1 := Countdown.output treeSumRem treeSumFlag treeSumStep
    ((z.2.1.1, z.2.1.2),
     (z.2.2.1.1, z.2.2.2.2.1.1, z.2.2.1.2, z.2.2.2.2.2.1,
      z.1.2.2.2.2.1, z.1.2.2.2.2.2.1))
  have h1 := treeSumLoopRegion_cost
    ((z.2.1.1, z.2.1.2),
     (z.2.2.1.1, z.2.2.2.2.1.1, z.2.2.1.2, z.2.2.2.2.2.1,
      z.1.2.2.2.2.1, z.1.2.2.2.2.2.1))
  have h2 := treeSumLoopRegion_cost
    ((z.2.1.1, z.2.1.2),
     (z.2.2.2.1.1, z.2.2.2.2.1.2, z.2.2.2.1.2, z.2.2.2.2.2.2,
      ts1.2.2.2.2.2.1, z.1.2.2.2.2.2.2))
  dsimp only [ts1] at h1 h2 ⊢
  omega

/-- Compiled `O(n + m + 1)` region computing `sccInteriorCircFromTopo`. -/
noncomputable def sccInteriorCircFromTopoRegion : VerifiedRegion sccInteriorCircFromTopo :=
  (circPrepRegion
    |>.thenDo circStageA1Region
    |>.thenDo circStageA2Region
    |>.thenDo circStageBRegion
    |>.thenDo circStageCRegion
    |>.thenDo circStageDRegion).congr (fun _ => rfl)

theorem sccInteriorCircFromTopoRegion_cost (x : FlatGraph × SccTopoOut) :
    let n := x.1.1.1; let m := x.1.1.2; let nc := x.2.1
    sccInteriorCircFromTopoRegion.plan.cost x ≤
      200 * n + 80 * m + 40 * nc +
      25 * x.1.2.1.length + 25 * x.1.2.2.length + 20 * x.2.2.2.length + 400 := by
  intro n m nc
  dsimp only [sccInteriorCircFromTopoRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    circPrepRegion_cost, circStageA1Region_cost]
  have hA2 := circStageA2Region_cost (circStageA1Fn (circPrepFn x))
  have hB := circStageBRegion_cost (circStageA2Fn (circStageA1Fn (circPrepFn x)))
  have hC := circStageCRegion_cost (circStageBFn (circStageA2Fn (circStageA1Fn (circPrepFn x))))
  have hD := circStageDRegion_cost
    (circStageCFn (circStageBFn (circStageA2Fn (circStageA1Fn (circPrepFn x)))))
  have hf := buildFlatCSRRegion_cost ((x.1.1.1, x.1.1.2), x.1.2.1)
  have hb := buildFlatCSRRegion_cost ((x.1.1.1, x.1.1.2), x.1.2.2)
  dsimp only [circPrepFn, circStageA1Fn, circStageA2Fn, circStageBFn, circStageCFn] at hA2 hB hC
  dsimp only [circPrepFn, circStageA1Fn, circStageA2Fn, circStageBFn, circStageCFn] at hD hf hb ⊢
  omega

/-- Compiled `O(n + m + 1)` region computing `sccInteriorCirc` directly from `FlatGraph`. -/
noncomputable def sccInteriorCircRegion : VerifiedRegion sccInteriorCirc :=
  (verified_moving_action (fun g : FlatGraph => (g.2.1, (g.1, g.2.2))))
    |>.thenDo (copyNatListRegion.first ((ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => (z.2.2, (z.2.1, z.1))))
    |>.thenDo (copyNatListRegion.first ((ℕ × ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ)) =>
        (((z.2.1, (z.2.2.1, z.1.1)) : FlatGraph), ((z.2.1, (z.2.2.2, z.1.2)) : FlatGraph))))
    |>.thenDo (sccTopoRegion.first FlatGraph)
    |>.thenDo (verified_moving_action (fun z : SccTopoOut × FlatGraph => (z.2, z.1)))
    |>.thenDo sccInteriorCircFromTopoRegion
    |>.congr (fun _ => rfl)

theorem sccInteriorCircRegion_cost (g : FlatGraph) :
    sccInteriorCircRegion.plan.cost g ≤
      400 * g.1.1 + 160 * g.1.2 + 60 * g.2.1.length + 60 * g.2.2.length + 700 := by
  dsimp only [sccInteriorCircRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  have ht := sccTopoRegion_cost g
  have hc := sccInteriorCircFromTopoRegion_cost (g, sccTopo g)
  dsimp only at hc
  have hnc_le := sccTopo_numComps_le g
  have him_len := sccTopo_intra_len g
  rw [him_len] at hc
  change (((((((1 + (7 * g.2.1.length + 4)) + 1) + (7 * g.2.2.length + 4)) + 1) +
    sccTopoRegion.plan.cost g) + 1) + sccInteriorCircFromTopoRegion.plan.cost (g, sccTopo g)) ≤ _
  omega

/-- Specification of `sccInteriorCircFromTopo` and `sccInteriorCirc`. -/
structure SccInteriorCircSpec {n m : ℕ} (G : Digraph n m)
    (topo : SccTopoOut) (h : List ℕ) : Prop where
  len : h.length = m
  intra_bounds : ∀ e : Fin m,
    topo.2.1.getD (G.tail e).val 0 = topo.2.1.getD (G.head e).val 0 →
    1 ≤ h.getD e.val 0 ∧ h.getD e.val 0 ≤ 2 * m + 1
  inter_zero : ∀ e : Fin m,
    topo.2.1.getD (G.tail e).val 0 ≠ topo.2.1.getD (G.head e).val 0 →
    h.getD e.val 0 = 0
  inflow_zero_int : ∀ v : Fin n,
    G.inflow (R := ℤ) (fun e => (h.getD e.val 0 : ℤ)) v = 0
  inflow_zero_real : ∀ v : Fin n,
    G.inflow (fun e => (h.getD e.val 0 : ℝ)) v = 0

private theorem inflow_add_edge {n m : ℕ} (G : Digraph n m) (f : Fin m → ℤ)
    (e0 : Fin m) (d : ℤ) (v : Fin n) :
    G.inflow (R := ℤ) (fun e => if e = e0 then f e + d else f e) v =
      G.inflow (R := ℤ) f v + (if G.head e0 = v then d else 0) -
        (if G.tail e0 = v then d else 0) := by
  unfold Digraph.inflow
  have hterm : ∀ e : Fin m,
      ((if G.head e = v then (if e = e0 then f e + d else f e) else 0) -
       (if G.tail e = v then (if e = e0 then f e + d else f e) else 0)) =
      ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)) +
      (if e = e0 then
        (if G.head e0 = v then d else 0) - (if G.tail e0 = v then d else 0)
       else 0) := by
    intro e
    by_cases he : e = e0
    · subst he; split_ifs <;> ring
    · simp [he]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem inflow_cast_real {n m : ℕ} (G : Digraph n m) (f : Fin m → ℕ) (v : Fin n) :
    G.inflow (fun e => (f e : ℝ)) v = ((G.inflow (R := ℤ) (fun e => (f e : ℤ)) v : ℤ) : ℝ) := by
  unfold Digraph.inflow; rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp

/-- Correctness of `sccInteriorCircFromTopo` given `FlatGraphSpec` and `SccTopoSpec`. -/
theorem sccInteriorCircFromTopo_spec {n m : ℕ} (G : Digraph n m) (g : FlatGraph) (topo : SccTopoOut)
    (hg : FlatGraphSpec G g) (ht : SccTopoSpec G topo) :
    SccInteriorCircSpec G topo (sccInteriorCircFromTopo (g, topo)) := by
  unfold sccInteriorCircFromTopo pickRoots
  dsimp only [Countdown.output, pickRootRem, initIntraRem, treeSumRem]
  rw [hg.n_eq, hg.m_eq]
  set tails := g.2.1; set heads := g.2.2
  set nc := topo.1; set comp := topo.2.1; set intra := topo.2.2
  have hfwd := buildFlatCSR_spec tails G.tail hg.tail_eq
  have hbwd := buildFlatCSR_spec heads G.head hg.head_eq
  -- Step 1: `pickRoots` specification
  have hpr_inv : ∀ (rem v : ℕ) (hasR roots isR : List ℕ),
      v + rem = n → hasR.length = nc → roots.length = nc → isR.length = n →
      (∀ c < nc, hasR.getD c 0 = 0 ∨ hasR.getD c 0 = 1) →
      (∀ c < nc, hasR.getD c 0 = 1 ↔ ∃ u : Fin n, u.val < v ∧ comp.getD u.val 0 = c) →
      (∀ c < nc, hasR.getD c 0 = 1 →
        roots.getD c 0 < v ∧ comp.getD (roots.getD c 0) 0 = c) →
      (∀ u : Fin n, isR.getD u.val 0 = 0 ∨ isR.getD u.val 0 = 1) →
      (∀ u : Fin n, isR.getD u.val 0 = 1 ↔
        ∃ c < nc, hasR.getD c 0 = 1 ∧ roots.getD c 0 = u.val) →
      let fin := Countdown.run pickRootFlag pickRootStep rem ((rem, v), (comp, hasR, roots, isR))
      fin.2.2.2.1.length = nc ∧ fin.2.2.2.2.length = n ∧
      (∀ c < nc, fin.2.2.2.1.getD c 0 < n ∧ comp.getD (fin.2.2.2.1.getD c 0) 0 = c) ∧
      (∀ u : Fin n, fin.2.2.2.2.getD u.val 0 = 0 ∨ fin.2.2.2.2.getD u.val 0 = 1) ∧
      (∀ u : Fin n, fin.2.2.2.2.getD u.val 0 = 1 ↔ ∃ c < nc, fin.2.2.2.1.getD c 0 = u.val) := by
    intro rem
    induction rem with
    | zero =>
      intro v hasR roots isR hsum hhr hrt hir h01 hhr_iff hrt_ok hir01 hir_iff
      have hv : v = n := by omega
      simp only [Countdown.run]
      have hall : ∀ c < nc, hasR.getD c 0 = 1 := fun c hc => by
        rw [hhr_iff c hc]; obtain ⟨u, hu⟩ := ht.comp_nonempty c hc; exact ⟨u, by rw [hv]; exact u.isLt, hu⟩
      exact ⟨hrt, hir, fun c hc => by have := hrt_ok c hc (hall c hc); rw [hv] at this; exact this, hir01,
        fun u => by
          rw [hir_iff u]; constructor
          · rintro ⟨c, hc, _, hr⟩; exact ⟨c, hc, hr⟩
          · rintro ⟨c, hc, hr⟩; exact ⟨c, hc, hall c hc, hr⟩⟩
    | succ rem ih =>
      intro v hasR roots isR hsum hhr hrt hir h01 hhr_iff hrt_ok hir01 hir_iff
      simp only [Countdown.run, pickRootFlag, if_true]
      unfold pickRootStep; dsimp only
      have hv_lt : v < n := by omega
      set c0 := comp.getD v 0
      have hc0_lt : c0 < nc := ht.comp_lt ⟨v, hv_lt⟩
      by_cases h0 : hasR.getD c0 0 = 0
      · rw [if_pos h0]
        refine ih (v + 1) _ _ _ (by omega) (by simp [hhr]) (by simp [hrt]) (by simp [hir])
          (fun c hc => by
            by_cases heq : c = c0
            · subst heq; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hhr]; exact hc),
                Option.getD_some]; right; rfl
            · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq),
                ← List.getD_eq_getElem?_getD]; exact h01 c hc)
          (fun c hc => by
            by_cases heq : c = c0
            · subst heq; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hhr]; exact hc),
                Option.getD_some]
              exact ⟨fun _ => ⟨⟨v, hv_lt⟩, Nat.lt_succ_self v, rfl⟩, fun _ => rfl⟩
            · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq),
                ← List.getD_eq_getElem?_getD, hhr_iff c hc]
              constructor
              · rintro ⟨u, hu, hcu⟩; exact ⟨u, Nat.lt_succ_of_lt hu, hcu⟩
              · rintro ⟨u, hu, hcu⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | hveq
                · exact ⟨u, hu', hcu⟩
                · exact absurd (by rw [hveq] at hcu; exact hcu.symm) heq)
          (fun c hc h1 => by
            by_cases heq : c = c0
            · subst heq; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hrt]; exact hc),
                Option.getD_some]; exact ⟨Nat.lt_succ_self v, rfl⟩
            · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq),
                ← List.getD_eq_getElem?_getD] at h1 ⊢
              have := hrt_ok c hc h1; omega)
          (fun u => by
            by_cases heq : u.val = v
            · rw [heq, List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hir]; exact hv_lt),
                Option.getD_some]; right; rfl
            · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq),
                ← List.getD_eq_getElem?_getD]; exact hir01 u)
          (fun u => by
            by_cases heq : u.val = v
            · rw [heq, List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hir]; exact hv_lt),
                Option.getD_some]
              exact ⟨fun _ => ⟨c0, hc0_lt, by
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hhr]; exact hc0_lt),
                  Option.getD_some], by
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hrt]; exact hc0_lt),
                  Option.getD_some]⟩, fun _ => rfl⟩
            · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq),
                ← List.getD_eq_getElem?_getD, hir_iff u]
              constructor
              · rintro ⟨c, hc, h1, hr⟩
                have hne : c0 ≠ c := by intro h; subst h; omega
                refine ⟨c, hc, ?_, ?_⟩
                · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                    ← List.getD_eq_getElem?_getD]; exact h1
                · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                    ← List.getD_eq_getElem?_getD]; exact hr
              · rintro ⟨c, hc, h1, hr⟩
                by_cases hcc : c = c0
                · subst hcc
                  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hrt]; exact hc),
                    Option.getD_some] at hr
                  exact absurd hr.symm heq
                · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hcc),
                    ← List.getD_eq_getElem?_getD] at h1 hr
                  exact ⟨c, hc, h1, hr⟩)
      · rw [if_neg h0]
        have h1 : hasR.getD c0 0 = 1 := by rcases h01 c0 hc0_lt with h | h <;> omega
        refine ih (v + 1) hasR roots isR (by omega) hhr hrt hir h01
          (fun c hc => by
            rw [hhr_iff c hc]; constructor
            · rintro ⟨u, hu, hcu⟩; exact ⟨u, Nat.lt_succ_of_lt hu, hcu⟩
            · rintro ⟨u, hu, hcu⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | hveq
              · exact ⟨u, hu', hcu⟩
              · have hc0_eq : c = c0 := by rw [← hcu, hveq]
                subst hc0_eq; exact (hhr_iff c0 hc0_lt).mp h1)
          (fun c hc h1' => by have := hrt_ok c hc h1'; omega) hir01 hir_iff
  have hpr := hpr_inv n 0 (List.replicate nc 0) (List.replicate nc 0) (List.replicate n 0)
    (by omega) List.length_replicate List.length_replicate List.length_replicate
    (fun c hc => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hc), List.getElem_replicate]
      left; rfl)
    (fun c hc => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hc), List.getElem_replicate]
      simp)
    (fun c hc h1 => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hc), List.getElem_replicate] at h1
      omega)
    (fun u => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact u.isLt), List.getElem_replicate]
      left; rfl)
    (fun u => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact u.isLt), List.getElem_replicate]
      simp only [zero_ne_one, false_iff, not_exists, not_and]
      intro c hc h1
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hc), List.getElem_replicate] at h1
      omega)
  set prFin := Countdown.run pickRootFlag pickRootStep n
    ((n, 0), (comp, List.replicate nc 0, List.replicate nc 0, List.replicate n 0))
  set roots := prFin.2.2.2.1
  set isRoot := prFin.2.2.2.2
  have hrt_inj : ∀ c1 c2, c1 < nc → c2 < nc → roots.getD c1 0 = roots.getD c2 0 → c1 = c2 := by
    intro c1 c2 h1 h2 hEq
    have hc1 := (hpr.2.2.1 c1 h1).2
    have hc2 := (hpr.2.2.1 c2 h2).2
    rw [hEq] at hc1; exact hc1.symm.trans hc2
  -- Step 2: Forward & backward `multiIntraBFS` visit ALL `n` vertices!
  have hbfsF := multiIntraBFS_spec G.tail G.head _ _ heads intra roots
    hfwd hg.head_eq ht.numComps_le (fun c hc => (hpr.2.2.1 c hc).1) hrt_inj
  have hbfsB := multiIntraBFS_spec G.head G.tail _ _ tails intra roots
    hbwd hg.tail_eq ht.numComps_le (fun c hc => (hpr.2.2.1 c hc).1) hrt_inj
  set bfsF := multiIntraBFS ((n, m, nc), ((buildFlatCSR ((n, m), tails)).1,
    (buildFlatCSR ((n, m), tails)).2, heads, intra, roots))
  set bfsB := multiIntraBFS ((n, m, nc), ((buildFlatCSR ((n, m), heads)).1,
    (buildFlatCSR ((n, m), heads)).2, tails, intra, roots))
  have hreach_mono : ∀ u v : Fin n, Reachable G u v → comp.getD u.val 0 ≤ comp.getD v.val 0 := by
    intro u v huv; induction huv with
    | refl _ => exact le_rfl
    | step e ht' hh' _ ih => have := ht.topo e; rw [ht', hh'] at this; exact le_trans this ih
  have hvisF_all : ∀ v : Fin n, bfsF.2.1.getD v.val 0 = 1 := by
    intro v
    set c := comp.getD v.val 0
    have hc_lt : c < nc := ht.comp_lt v
    set r : Fin n := ⟨roots.getD c 0, (hpr.2.2.1 c hc_lt).1⟩
    have hcr : comp.getD r.val 0 = c := (hpr.2.2.1 c hc_lt).2
    have ⟨hrv, hvr⟩ := (ht.equiv_iff r v).mp hcr
    have hwalk : ∀ u w : Fin n, Reachable G u w → comp.getD u.val 0 = c →
        comp.getD w.val 0 = c → bfsF.2.1.getD u.val 0 = 1 → bfsF.2.1.getD w.val 0 = 1 := by
      intro u w huw
      induction huw with
      | refl _ => intro _ _ h; exact h
      | @step a b w' e hte hhe hbw ih =>
        intro hca hcw hva
        have hcb : comp.getD b.val 0 = c := by
          have h1 : c ≤ comp.getD b.val 0 := by
            have htp : comp.getD (G.tail e).val 0 ≤ comp.getD (G.head e).val 0 := ht.topo e
            rw [hte, hhe] at htp; omega
          have h2 : comp.getD b.val 0 ≤ c := by rw [← hcw]; exact hreach_mono b w' hbw
          omega
        have hint : intra.getD e.val 0 = 1 := (ht.intra_iff e).mpr (by rw [hte, hhe, hca, hcb])
        have hvb : bfsF.2.1.getD b.val 0 = 1 := by
          have := hbfsF.closed e hint (by rw [hte]; exact hva); rwa [hhe] at this
        exact ih hcb hcw hvb
    exact hwalk r v hrv hcr rfl (hbfsF.roots_vis c hc_lt)
  have hvisB_all : ∀ v : Fin n, bfsB.2.1.getD v.val 0 = 1 := by
    intro v
    set c := comp.getD v.val 0
    have hc_lt : c < nc := ht.comp_lt v
    set r : Fin n := ⟨roots.getD c 0, (hpr.2.2.1 c hc_lt).1⟩
    have hcr : comp.getD r.val 0 = c := (hpr.2.2.1 c hc_lt).2
    have ⟨hrv, hvr⟩ := (ht.equiv_iff r v).mp hcr
    have hwalk : ∀ u w : Fin n, Reachable G u w → comp.getD u.val 0 = c →
        comp.getD w.val 0 = c → bfsB.2.1.getD w.val 0 = 1 → bfsB.2.1.getD u.val 0 = 1 := by
      intro u w huw
      induction huw with
      | refl _ => intro _ _ h; exact h
      | @step a b w' e hte hhe hbw ih =>
        intro hca hcw hvw
        have hcb : comp.getD b.val 0 = c := by
          have h1 : c ≤ comp.getD b.val 0 := by
            have htp : comp.getD (G.tail e).val 0 ≤ comp.getD (G.head e).val 0 := ht.topo e
            rw [hte, hhe] at htp; omega
          have h2 : comp.getD b.val 0 ≤ c := by rw [← hcw]; exact hreach_mono b w' hbw
          omega
        have hvb := ih hcb hcw hvw
        have hint : intra.getD e.val 0 = 1 := (ht.intra_iff e).mpr (by rw [hte, hhe, hca, hcb])
        have := hbfsB.closed e hint (by rw [hhe]; exact hvb); rwa [hte] at this
    exact hwalk v r hvr rfl hcr (hbfsB.roots_vis c hc_lt)
  have hqtF : bfsF.1 = n := by
    have hcard : n ≤ bfsF.1 := by
      let f : Fin n → Fin bfsF.1 := fun v =>
        ⟨Classical.choose (hbfsF.vis_in_queue v (hvisF_all v)),
         (Classical.choose_spec (hbfsF.vis_in_queue v (hvisF_all v))).1⟩
      have hinj : Function.Injective f := fun v1 v2 hEq => by
        have h1 := (Classical.choose_spec (hbfsF.vis_in_queue v1 (hvisF_all v1))).2
        have h2 := (Classical.choose_spec (hbfsF.vis_in_queue v2 (hvisF_all v2))).2
        have hv : (f v1).val = (f v2).val := congrArg Fin.val hEq
        exact Fin.ext (h1.symm.trans (by dsimp only [f] at hv; rw [hv]; exact h2))
      simpa using Fintype.card_le_of_injective f hinj
    have := hbfsF.qTail_le; omega
  have hqtB : bfsB.1 = n := by
    have hcard : n ≤ bfsB.1 := by
      let f : Fin n → Fin bfsB.1 := fun v =>
        ⟨Classical.choose (hbfsB.vis_in_queue v (hvisB_all v)),
         (Classical.choose_spec (hbfsB.vis_in_queue v (hvisB_all v))).1⟩
      have hinj : Function.Injective f := fun v1 v2 hEq => by
        have h1 := (Classical.choose_spec (hbfsB.vis_in_queue v1 (hvisB_all v1))).2
        have h2 := (Classical.choose_spec (hbfsB.vis_in_queue v2 (hvisB_all v2))).2
        have hv : (f v1).val = (f v2).val := congrArg Fin.val hEq
        exact Fin.ext (h1.symm.trans (by dsimp only [f] at hv; rw [hv]; exact h2))
      simpa using Fintype.card_le_of_injective f hinj
    have := hbfsB.qTail_le; omega
  -- Step 3: `initIntra` specification
  have hinit_inv : ∀ (rem e : ℕ) (h oa ia : List ℕ),
      e + rem = m → h.length = m → oa.length = n → ia.length = n →
      (∀ e' : Fin m, h.getD e'.val 0 = if e'.val < e then intra.getD e'.val 0 else 0) →
      (∀ v : Fin n, oa.getD v.val 0 =
        (Finset.univ.filter fun e' : Fin m => e'.val < e ∧ intra.getD e'.val 0 = 1 ∧ G.tail e' = v).card) →
      (∀ v : Fin n, ia.getD v.val 0 =
        (Finset.univ.filter fun e' : Fin m => e'.val < e ∧ intra.getD e'.val 0 = 1 ∧ G.head e' = v).card) →
      let fin := Countdown.run initIntraFlag initIntraStep rem ((rem, e), (tails, heads, intra, h, oa, ia))
      fin.2.2.2.2.1.length = m ∧ fin.2.2.2.2.2.1.length = n ∧ fin.2.2.2.2.2.2.length = n ∧
      (∀ e' : Fin m, fin.2.2.2.2.1.getD e'.val 0 = intra.getD e'.val 0) ∧
      (∀ v : Fin n, fin.2.2.2.2.2.1.getD v.val 0 =
        (Finset.univ.filter fun e' : Fin m => intra.getD e'.val 0 = 1 ∧ G.tail e' = v).card) ∧
      (∀ v : Fin n, fin.2.2.2.2.2.2.getD v.val 0 =
        (Finset.univ.filter fun e' : Fin m => intra.getD e'.val 0 = 1 ∧ G.head e' = v).card) := by
    intro rem
    induction rem with
    | zero =>
      intro e h oa ia hsum hhl hoal hial hh hoa hia
      have he : e = m := by omega
      simp only [Countdown.run]
      refine ⟨hhl, hoal, hial, fun e' => by rw [hh e', if_pos (by rw [he]; exact e'.isLt)],
        fun v => by rw [hoa v]; congr 1; ext e'; simp [he, e'.isLt],
        fun v => by rw [hia v]; congr 1; ext e'; simp [he, e'.isLt]⟩
    | succ rem ih =>
      intro e h oa ia hsum hhl hoal hial hh hoa hia
      simp only [Countdown.run, initIntraFlag, if_true]
      unfold initIntraStep; dsimp only
      have he_lt : e < m := by omega
      set e0 : Fin m := ⟨e, he_lt⟩
      by_cases hint : intra.getD e 0 = 1
      · rw [if_pos hint]
        have hu : tails.getD e 0 = (G.tail e0).val := hg.tail_eq e0
        have hv : heads.getD e 0 = (G.head e0).val := hg.head_eq e0
        refine ih (e + 1) _ _ _ (by omega) (by simp [hhl]) (by simp [hoal]) (by simp [hial]) ?_ ?_ ?_
        · intro e'
          by_cases heq : e' = e0
          · subst heq; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hhl]; exact he_lt),
              Option.getD_some, if_pos (Nat.lt_succ_self e)]; exact hint.symm
          · have hne : e ≠ e'.val := fun h => heq (Fin.ext h.symm)
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD, hh e']
            by_cases hlt : e'.val < e
            · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
            · rw [if_neg hlt, if_neg (by omega)]
        · intro v
          by_cases htv : G.tail e0 = v
          · rw [hu, htv, List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hoal]; exact v.isLt),
              Option.getD_some, hoa v]
            have hset : (Finset.univ.filter fun e' : Fin m => e'.val < e + 1 ∧ intra.getD e'.val 0 = 1 ∧ G.tail e' = v) =
                insert e0 (Finset.univ.filter fun e' : Fin m => e'.val < e ∧ intra.getD e'.val 0 = 1 ∧ G.tail e' = v) := by
              ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hlt, hi, ht'⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
                · exact Or.inr ⟨h', hi, ht'⟩
                · exact Or.inl (Fin.ext h')
              · rintro (rfl | ⟨hlt, hi, ht'⟩)
                · exact ⟨Nat.lt_succ_self e, hint, htv⟩
                · exact ⟨Nat.lt_succ_of_lt hlt, hi, ht'⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [e0])]
          · have hne : tails.getD e 0 ≠ v.val := by rw [hu]; exact fun h => htv (Fin.ext h)
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD, hoa v]
            congr 1; ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hi, ht'⟩; exact ⟨Nat.lt_succ_of_lt hlt, hi, ht'⟩
            · rintro ⟨hlt, hi, ht'⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
              · exact ⟨h', hi, ht'⟩
              · exact absurd (by rw [← show e' = e0 from Fin.ext h']; exact ht') htv
        · intro v
          by_cases hhv : G.head e0 = v
          · rw [hv, hhv, List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hial]; exact v.isLt),
              Option.getD_some, hia v]
            have hset : (Finset.univ.filter fun e' : Fin m => e'.val < e + 1 ∧ intra.getD e'.val 0 = 1 ∧ G.head e' = v) =
                insert e0 (Finset.univ.filter fun e' : Fin m => e'.val < e ∧ intra.getD e'.val 0 = 1 ∧ G.head e' = v) := by
              ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hlt, hi, hh'⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
                · exact Or.inr ⟨h', hi, hh'⟩
                · exact Or.inl (Fin.ext h')
              · rintro (rfl | ⟨hlt, hi, hh'⟩)
                · exact ⟨Nat.lt_succ_self e, hint, hhv⟩
                · exact ⟨Nat.lt_succ_of_lt hlt, hi, hh'⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [e0])]
          · have hne : heads.getD e 0 ≠ v.val := by rw [hv]; exact fun h => hhv (Fin.ext h)
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD, hia v]
            congr 1; ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hi, hh'⟩; exact ⟨Nat.lt_succ_of_lt hlt, hi, hh'⟩
            · rintro ⟨hlt, hi, hh'⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
              · exact ⟨h', hi, hh'⟩
              · exact absurd (by rw [← show e' = e0 from Fin.ext h']; exact hh') hhv
      · rw [if_neg hint]
        have hint0 : intra.getD e 0 = 0 := by
          rcases ht.intra_01 e0 with h | h <;> change intra.getD e 0 = _ at h <;> omega
        refine ih (e + 1) h oa ia (by omega) hhl hoal hial ?_ ?_ ?_
        · intro e'
          rw [hh e']
          by_cases hlt : e'.val < e
          · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
          · by_cases heq : e'.val = e
            · rw [if_neg hlt, if_pos (by omega), heq, hint0]
            · rw [if_neg hlt, if_neg (by omega)]
        · intro v; rw [hoa v]; congr 1; ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hi, ht'⟩; exact ⟨Nat.lt_succ_of_lt hlt, hi, ht'⟩
          · rintro ⟨hlt, hi, ht'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
            · exact ⟨h', hi, ht'⟩
            · rw [h'] at hi; omega
        · intro v; rw [hia v]; congr 1; ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hi, hh'⟩; exact ⟨Nat.lt_succ_of_lt hlt, hi, hh'⟩
          · rintro ⟨hlt, hi, hh'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
            · exact ⟨h', hi, hh'⟩
            · rw [h'] at hi; omega
  have hinit := hinit_inv m 0 (List.replicate m 0) (List.replicate n 0) (List.replicate n 0)
    (by omega) List.length_replicate List.length_replicate List.length_replicate
    (fun e' => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact e'.isLt), List.getElem_replicate]
      simp)
    (fun v => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt), List.getElem_replicate]
      simp)
    (fun v => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt), List.getElem_replicate]
      simp)
  set init := Countdown.run initIntraFlag initIntraStep m
    ((m, 0), (tails, heads, intra, List.replicate m 0, List.replicate n 0, List.replicate n 0))
  set h0 := init.2.2.2.2.1; set oa0 := init.2.2.2.2.2.1; set ia0 := init.2.2.2.2.2.2
  have hh0_val : ∀ e' : Fin m, h0.getD e'.val 0 = intra.getD e'.val 0 := hinit.2.2.2.1
  have hoa0_val : ∀ v : Fin n, oa0.getD v.val 0 =
      (Finset.univ.filter fun e' : Fin m => intra.getD e'.val 0 = 1 ∧ G.tail e' = v).card :=
    hinit.2.2.2.2.1
  have hia0_val : ∀ v : Fin n, ia0.getD v.val 0 =
      (Finset.univ.filter fun e' : Fin m => intra.getD e'.val 0 = 1 ∧ G.head e' = v).card :=
    hinit.2.2.2.2.2
  have hinflow0 : ∀ v : Fin n,
      G.inflow (R := ℤ) (fun e => (h0.getD e.val 0 : ℤ)) v = (ia0.getD v.val 0 : ℤ) - (oa0.getD v.val 0 : ℤ) := by
    intro v
    unfold Digraph.inflow
    rw [Finset.sum_sub_distrib, hoa0_val v, hia0_val v]
    congr 1
    · rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hh0_val e]
      rcases ht.intra_01 e with h | h <;> change intra.getD e.val 0 = _ at h <;>
        (rw [h]; by_cases hh : G.head e = v <;> simp [hh])
    · rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hh0_val e]
      rcases ht.intra_01 e with h | h <;> change intra.getD e.val 0 = _ at h <;>
        (rw [h]; by_cases ht' : G.tail e = v <;> simp [ht'])
  have hcomp_eq_cnt : ∀ c < nc,
      (∑ v : Fin n with comp.getD v.val 0 = c, oa0.getD v.val 0) =
      (Finset.univ.filter fun e : Fin m => intra.getD e.val 0 = 1 ∧ comp.getD (G.tail e).val 0 = c).card ∧
      (∑ v : Fin n with comp.getD v.val 0 = c, ia0.getD v.val 0) =
      (Finset.univ.filter fun e : Fin m => intra.getD e.val 0 = 1 ∧ comp.getD (G.tail e).val 0 = c).card := by
    intro c _
    constructor
    · simp_rw [hoa0_val]
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨v, hv, hi, htv⟩ => ⟨hi, htv ▸ hv⟩, fun ⟨hi, htc⟩ => ⟨G.tail e, htc, hi, rfl⟩⟩
      · intro v1 _ v2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    · simp_rw [hia0_val]
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, hi, hhv⟩
          have hth := (ht.intra_iff e).mp hi
          exact ⟨hi, by rw [hth, hhv]; exact hv⟩
        · rintro ⟨hi, htc⟩
          have hth := (ht.intra_iff e).mp hi
          exact ⟨G.head e, by rw [← hth]; exact htc, hi, rfl⟩
      · intro v1 _ v2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hoa0_sum_le : ∑ v : Fin n, oa0.getD v.val 0 ≤ m := by
    simp_rw [hoa0_val]
    rw [← Finset.card_biUnion]
    · exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    · intro v1 _ v2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hia0_sum_le : ∑ v : Fin n, ia0.getD v.val 0 ≤ m := by
    simp_rw [hia0_val]
    rw [← Finset.card_biUnion]
    · exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    · intro v1 _ v2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  -- Step 4: Generic tree-sum invariant (instantiated for BOTH forward and backward!)
  have hts_inv : ∀ (nearEnd otherEnd : Fin m → Fin n) (nearList : List ℕ)
      (_hnear : ∀ e : Fin m, nearList.getD e.val 0 = (nearEnd e).val)
      (hcomp_end : ∀ e : Fin m, intra.getD e.val 0 = 1 →
        comp.getD (nearEnd e).val 0 = comp.getD (otherEnd e).val 0)
      (bfs : MultiBfsOut) (hbfs : MultiIntraBFSSpec nearEnd otherEnd intra nc roots bfs)
      (hqt : bfs.1 = n)
      (sgn : ℤ) (hsgn : ∀ (hcur : List ℕ) (e0 : Fin m) (d : ℤ) (v : Fin n),
        G.inflow (R := ℤ) (fun e => if e = e0 then (hcur.getD e.val 0 : ℤ) + d else (hcur.getD e.val 0 : ℤ)) v =
          G.inflow (R := ℤ) (fun e => (hcur.getD e.val 0 : ℤ)) v +
            sgn * ((if otherEnd e0 = v then d else 0) - (if nearEnd e0 = v then d else 0)))
      (baseInflow : Fin n → ℤ)
      (hStart accStart : List ℕ),
      hStart.length = m → accStart.length = n →
      (∑ v : Fin n, accStart.getD v.val 0) ≤ m →
      (∀ v : Fin n, G.inflow (R := ℤ) (fun e => (hStart.getD e.val 0 : ℤ)) v =
        baseInflow v - sgn * (accStart.getD v.val 0 : ℤ)) →
      let fin := Countdown.run treeSumFlag treeSumStep n
        ((n, m), (bfs.2.2.1, isRoot, bfs.2.2.2, nearList, hStart, accStart))
      fin.2.2.2.2.2.1.length = m ∧ fin.2.2.2.2.2.2.length = n ∧
      (∀ e : Fin m, hStart.getD e.val 0 ≤ fin.2.2.2.2.2.1.getD e.val 0 ∧
        fin.2.2.2.2.2.1.getD e.val 0 ≤ hStart.getD e.val 0 + m) ∧
      (∀ e : Fin m, intra.getD e.val 0 = 0 → fin.2.2.2.2.2.1.getD e.val 0 = hStart.getD e.val 0) ∧
      (∀ v : Fin n, G.inflow (R := ℤ) (fun e => (fin.2.2.2.2.2.1.getD e.val 0 : ℤ)) v =
        baseInflow v - sgn * (if isRoot.getD v.val 0 = 1 then (fin.2.2.2.2.2.2.getD v.val 0 : ℤ) else 0)) ∧
      (∀ c < nc,
        fin.2.2.2.2.2.2.getD (roots.getD c 0) 0 =
          ∑ v : Fin n with comp.getD v.val 0 = c, accStart.getD v.val 0) := by
    intro nearEnd otherEnd nearList hnear hcomp_end bfs hbfs hqt sgn hsgn baseInflow hStart accStart
      hhS haS hsumS hinfS
    -- Position map `pos : Fin n → Fin n` inverting `bfs.2.2.1`
    have hpos_ex : ∀ v : Fin n, ∃ j < n, bfs.2.2.1.getD j 0 = v.val := fun v => by
      have hsurj : Function.Surjective
          (fun j : Fin n => (⟨bfs.2.2.1.getD j.val 0, hbfs.queue_lt j.val (by omega)⟩ : Fin n)) :=
        Finite.injective_iff_surjective.mp
          (fun a b h => Fin.ext (hbfs.queue_inj a.val b.val (by omega) (by omega) (congrArg Fin.val h)))
      obtain ⟨j, hj⟩ := hsurj v; exact ⟨j.val, j.isLt, congrArg Fin.val hj⟩
    let pos : Fin n → ℕ := fun v => Classical.choose (hpos_ex v)
    have hpos_lt : ∀ v : Fin n, pos v < n := fun v => (Classical.choose_spec (hpos_ex v)).1
    have hpos_q : ∀ v : Fin n, bfs.2.2.1.getD (pos v) 0 = v.val := fun v =>
      (Classical.choose_spec (hpos_ex v)).2
    have hpos_of_q : ∀ j (hj : j < n), pos ⟨bfs.2.2.1.getD j 0, hbfs.queue_lt j (by omega)⟩ = j := by
      intro j hj
      have hp1 := hpos_lt ⟨bfs.2.2.1.getD j 0, hbfs.queue_lt j (by omega)⟩
      exact hbfs.queue_inj _ j (by omega) (by omega) (hpos_q _)
    have hroot_pos_iff : ∀ v : Fin n, isRoot.getD v.val 0 = 1 ↔ pos v < nc := by
      intro v
      rw [hpr.2.2.2.2 v]
      constructor
      · rintro ⟨c, hc, hrc⟩
        have hq := hbfs.roots_in_q c hc
        have hp1 := hpos_lt v
        have hnc := ht.numComps_le
        have hpeq : pos v = c := hbfs.queue_inj (pos v) c (by omega) (by omega) (by rw [hpos_q v, hq, hrc])
        omega
      · intro hlt
        refine ⟨pos v, hlt, ?_⟩
        rw [← hbfs.roots_in_q (pos v) hlt, hpos_q v]
    have hloop : ∀ (rem : ℕ) (hcur acc : List ℕ),
        rem ≤ n → hcur.length = m → acc.length = n →
        (∑ v : Fin n with pos v < rem ∨ isRoot.getD v.val 0 = 1, acc.getD v.val 0) ≤ m →
        (∀ e : Fin m, hStart.getD e.val 0 ≤ hcur.getD e.val 0 ∧
          (pos (otherEnd e) < rem → hcur.getD e.val 0 = hStart.getD e.val 0) ∧
          hcur.getD e.val 0 ≤ hStart.getD e.val 0 + m) →
        (∀ e : Fin m, intra.getD e.val 0 = 0 → hcur.getD e.val 0 = hStart.getD e.val 0) →
        (∀ v : Fin n, G.inflow (R := ℤ) (fun e => (hcur.getD e.val 0 : ℤ)) v =
          baseInflow v - sgn * (if pos v < rem ∨ isRoot.getD v.val 0 = 1 then (acc.getD v.val 0 : ℤ) else 0)) →
        (∀ c < nc,
          (∑ v : Fin n with comp.getD v.val 0 = c ∧ (pos v < rem ∨ isRoot.getD v.val 0 = 1),
            acc.getD v.val 0) =
          ∑ v : Fin n with comp.getD v.val 0 = c, accStart.getD v.val 0) →
        let fin := Countdown.run treeSumFlag treeSumStep rem
          ((rem, m), (bfs.2.2.1, isRoot, bfs.2.2.2, nearList, hcur, acc))
        fin.2.2.2.2.2.1.length = m ∧ fin.2.2.2.2.2.2.length = n ∧
        (∀ e : Fin m, hStart.getD e.val 0 ≤ fin.2.2.2.2.2.1.getD e.val 0 ∧
          fin.2.2.2.2.2.1.getD e.val 0 ≤ hStart.getD e.val 0 + m) ∧
        (∀ e : Fin m, intra.getD e.val 0 = 0 → fin.2.2.2.2.2.1.getD e.val 0 = hStart.getD e.val 0) ∧
        (∀ v : Fin n, G.inflow (R := ℤ) (fun e => (fin.2.2.2.2.2.1.getD e.val 0 : ℤ)) v =
          baseInflow v - sgn * (if isRoot.getD v.val 0 = 1 then (fin.2.2.2.2.2.2.getD v.val 0 : ℤ) else 0)) ∧
        (∀ c < nc,
          fin.2.2.2.2.2.2.getD (roots.getD c 0) 0 =
            ∑ v : Fin n with comp.getD v.val 0 = c, accStart.getD v.val 0) := by
      intro rem
      induction rem with
      | zero =>
        intro hcur acc _ hhl hal _ hhb hzero hinf hcsum
        simp only [Countdown.run]
        refine ⟨hhl, hal, fun e => ⟨(hhb e).1, (hhb e).2.2⟩, hzero,
          fun v => by simpa using hinf v, fun c hc => ?_⟩
        rw [← hcsum c hc]
        set r : Fin n := ⟨roots.getD c 0, (hpr.2.2.1 c hc).1⟩
        have hsing : (Finset.univ.filter fun v : Fin n =>
            comp.getD v.val 0 = c ∧ (pos v < 0 ∨ isRoot.getD v.val 0 = 1)) = {r} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt_zero,
            false_or, Finset.mem_singleton]
          constructor
          · rintro ⟨hcv, hr1⟩
            obtain ⟨c', hc', hrc'⟩ := (hpr.2.2.2.2 v).mp hr1
            have hc'eq : c' = c := by rw [← hcv, ← hrc']; exact (hpr.2.2.1 c' hc').2.symm
            subst hc'eq; exact Fin.ext hrc'.symm
          · rintro rfl; exact ⟨(hpr.2.2.1 c hc).2, (hpr.2.2.2.2 r).mpr ⟨c, hc, rfl⟩⟩
        rw [hsing, Finset.sum_singleton]
      | succ rem ih =>
        intro hcur acc hrem hhl hal hsum hhb hzero hinf hcsum
        simp only [Countdown.run, treeSumFlag, if_true]
        unfold treeSumStep; dsimp only
        have hrem_lt : rem < n := by omega
        set v0 : Fin n := ⟨bfs.2.2.1.getD rem 0, hbfs.queue_lt rem (by omega)⟩
        have hv0_pos : pos v0 = rem := hpos_of_q rem hrem_lt
        have hrem_sub : rem + 1 - 1 = rem := Nat.add_sub_cancel rem 1
        rw [hrem_sub]
        by_cases hr0 : isRoot.getD v0.val 0 = 0
        · rw [if_pos hr0]
          have hnc_le_rem : nc ≤ rem := by
            by_contra hlt
            have : isRoot.getD v0.val 0 = 1 := (hroot_pos_iff v0).mpr (by omega)
            omega
          obtain ⟨he_lt, he_intra, he_oth, j', hj'lt, he_near⟩ :=
            hbfs.parent_tree rem hnc_le_rem (by omega)
          set e0 : Fin m := ⟨bfs.2.2.2.getD v0.val 0, he_lt⟩
          have he0_oth : otherEnd e0 = v0 := Fin.ext he_oth
          set u0 : Fin n := nearEnd e0
          have hu0_pos : pos u0 = j' := by
            have heq : u0 = ⟨bfs.2.2.1.getD j' 0, hbfs.queue_lt j' (by omega)⟩ := Fin.ext he_near
            rw [heq]; exact hpos_of_q j' (by omega)
          have hu0_ne_v0 : u0 ≠ v0 := fun h => by rw [h, hv0_pos] at hu0_pos; omega
          have hu0_eq : nearList.getD e0.val 0 = u0.val := hnear e0
          have hv0_mem : v0 ∈ Finset.univ.filter (fun v : Fin n => pos v < rem + 1 ∨ isRoot.getD v.val 0 = 1) := by
            simp [hv0_pos]
          have hd_le_m : acc.getD v0.val 0 ≤ m :=
            (Finset.single_le_sum (f := fun v : Fin n => acc.getD v.val 0)
              (fun _ _ => Nat.zero_le _) hv0_mem).trans hsum
          have hmin_eq : min m (acc.getD v0.val 0) = acc.getD v0.val 0 := Nat.min_eq_right hd_le_m
          rw [hmin_eq]
          -- Note: `otherEnd e0 = v0` has `pos v0 = rem < rem + 1`, so `hcur[e0] = hStart[e0]`!
          have he0_fresh : hcur.getD e0.val 0 = hStart.getD e0.val 0 :=
            (hhb e0).2.1 (by rw [he0_oth, hv0_pos]; omega)
          have hcomp_u0_v0 : comp.getD u0.val 0 = comp.getD v0.val 0 := by
            rw [← he0_oth]; exact hcomp_end e0 he_intra
          have hsum_step :
              (∑ v : Fin n with pos v < rem ∨ isRoot.getD v.val 0 = 1,
                (acc.set u0.val (acc.getD u0.val 0 + acc.getD v0.val 0)).getD v.val 0) =
              ∑ v : Fin n with pos v < rem + 1 ∨ isRoot.getD v.val 0 = 1, acc.getD v.val 0 := by
            have hset_split :
                (Finset.univ.filter fun v : Fin n => pos v < rem + 1 ∨ isRoot.getD v.val 0 = 1) =
                insert v0 (Finset.univ.filter fun v : Fin n => pos v < rem ∨ isRoot.getD v.val 0 = 1) := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro (hlt | hr1)
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
                  · exact Or.inr (Or.inl h')
                  · exact Or.inl (Fin.ext (by rw [← hpos_q v, h']))
                · exact Or.inr (Or.inr hr1)
              · rintro (rfl | hlt | hr1)
                · left; rw [hv0_pos]; exact Nat.lt_succ_self rem
                · left; exact Nat.lt_succ_of_lt hlt
                · right; exact hr1
            have hv0_nmem : v0 ∉ Finset.univ.filter (fun v : Fin n => pos v < rem ∨ isRoot.getD v.val 0 = 1) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv0_pos, Nat.lt_irrefl, false_or]
              omega
            have hu0_mem : u0 ∈ Finset.univ.filter (fun v : Fin n => pos v < rem ∨ isRoot.getD v.val 0 = 1) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu0_pos, hj'lt, true_or]
            rw [hset_split, Finset.sum_insert hv0_nmem]
            have hterm : ∀ v : Fin n,
                (acc.set u0.val (acc.getD u0.val 0 + acc.getD v0.val 0)).getD v.val 0 =
                  acc.getD v.val 0 + (if v = u0 then acc.getD v0.val 0 else 0) := by
              intro v
              by_cases hv : v = u0
              · subst hv; rw [if_pos rfl, getD_set_self _ _ _ _ (by rw [hal]; exact u0.isLt)]
              · rw [if_neg hv, getD_set_ne _ _ _ _ _ (fun h => hv (Fin.ext h.symm))]; omega
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hu0_mem]
            omega
          refine ih _ _ (by omega) (by simp [hhl]) (by simp [hal]) ?_ ?_ ?_ ?_ ?_
          · rw [hu0_eq]; exact hsum_step.le.trans hsum
          · intro e
            by_cases he : e = e0
            · subst he
              rw [getD_set_self _ _ _ _ (by rw [hhl]; exact he_lt), he0_fresh]
              refine ⟨by omega, fun hlt => by rw [he0_oth, hv0_pos] at hlt; omega, by omega⟩
            · have hne : e0.val ≠ e.val := fun h => he (Fin.ext h.symm)
              rw [getD_set_ne _ _ _ _ _ hne]
              exact ⟨(hhb e).1, fun hlt => (hhb e).2.1 (Nat.lt_succ_of_lt hlt), (hhb e).2.2⟩
          · intro e hi0
            have hne : e0.val ≠ e.val := fun h => by
              have h' : bfs.2.2.2.getD (bfs.2.2.1.getD rem 0) 0 = e.val := h
              rw [h'] at he_intra; omega
            rw [getD_set_ne _ _ _ _ _ hne]
            exact hzero e hi0
          · intro v
            have hfn : (fun e : Fin m =>
                ((hcur.set e0.val (hcur.getD e0.val 0 + acc.getD v0.val 0)).getD e.val 0 : ℤ)) =
                fun e : Fin m => if e = e0 then (hcur.getD e.val 0 : ℤ) + (acc.getD v0.val 0 : ℤ)
                  else (hcur.getD e.val 0 : ℤ) := by
              funext e
              by_cases he : e = e0
              · subst he; rw [if_pos rfl, getD_set_self _ _ _ _ (by rw [hhl]; exact he_lt)]; push_cast; rfl
              · rw [if_neg he, getD_set_ne _ _ _ _ _ (fun h => he (Fin.ext h.symm))]
            rw [hfn, hsgn hcur e0 (acc.getD v0.val 0 : ℤ) v, hinf v, he0_oth, hu0_eq]
            by_cases hv1 : v = v0
            · subst hv1
              rw [if_pos rfl, if_neg hu0_ne_v0, if_pos (Or.inl (by rw [hv0_pos]; exact Nat.lt_succ_self rem)),
                if_neg (by rw [hv0_pos]; omega)]; ring
            · by_cases hv2 : v = u0
              · subst hv2
                rw [if_neg (Ne.symm hv1), if_pos rfl,
                  if_pos (Or.inl (by rw [hu0_pos]; exact Nat.lt_succ_of_lt hj'lt)),
                  if_pos (Or.inl (by rw [hu0_pos]; exact hj'lt)),
                  getD_set_self _ _ _ _ (by rw [hal]; exact u0.isLt)]
                push_cast; ring
              · have hne_u : u0.val ≠ v.val := fun h => hv2 (Fin.ext h.symm)
                rw [if_neg (Ne.symm hv1), if_neg (Ne.symm hv2), getD_set_ne _ _ _ _ _ hne_u]
                have hiff : (pos v < rem + 1 ∨ isRoot.getD v.val 0 = 1) ↔
                    (pos v < rem ∨ isRoot.getD v.val 0 = 1) := by
                  constructor
                  · rintro (hlt | hr1)
                    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
                      · exact Or.inl h'
                      · exact absurd (Fin.ext (by rw [← hpos_q v, h'])) hv1
                    · exact Or.inr hr1
                  · rintro (hlt | hr1)
                    · exact Or.inl (Nat.lt_succ_of_lt hlt)
                    · exact Or.inr hr1
                by_cases hp : pos v < rem ∨ isRoot.getD v.val 0 = 1
                · rw [if_pos (hiff.mpr hp), if_pos hp]; ring
                · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp]; ring
          · intro c hc
            rw [← hcsum c hc, hu0_eq]
            by_cases hc0 : comp.getD v0.val 0 = c
            · have hset_split :
                  (Finset.univ.filter fun v : Fin n =>
                    comp.getD v.val 0 = c ∧ (pos v < rem + 1 ∨ isRoot.getD v.val 0 = 1)) =
                  insert v0 (Finset.univ.filter fun v : Fin n =>
                    comp.getD v.val 0 = c ∧ (pos v < rem ∨ isRoot.getD v.val 0 = 1)) := by
                ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨hcv, hlt | hr1⟩
                  · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
                    · exact Or.inr ⟨hcv, Or.inl h'⟩
                    · exact Or.inl (Fin.ext (by rw [← hpos_q v, h']))
                  · exact Or.inr ⟨hcv, Or.inr hr1⟩
                · rintro (rfl | ⟨hcv, hlt | hr1⟩)
                  · exact ⟨hc0, Or.inl (by rw [hv0_pos]; exact Nat.lt_succ_self rem)⟩
                  · exact ⟨hcv, Or.inl (Nat.lt_succ_of_lt hlt)⟩
                  · exact ⟨hcv, Or.inr hr1⟩
              have hv0_nmem : v0 ∉ Finset.univ.filter (fun v : Fin n =>
                  comp.getD v.val 0 = c ∧ (pos v < rem ∨ isRoot.getD v.val 0 = 1)) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv0_pos, Nat.lt_irrefl, false_or]
                omega
              have hu0_mem : u0 ∈ Finset.univ.filter (fun v : Fin n =>
                  comp.getD v.val 0 = c ∧ (pos v < rem ∨ isRoot.getD v.val 0 = 1)) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcomp_u0_v0, hc0,
                  hu0_pos, hj'lt, true_or, and_self]
              rw [hset_split, Finset.sum_insert hv0_nmem]
              have hterm : ∀ v : Fin n,
                  (acc.set u0.val (acc.getD u0.val 0 + acc.getD v0.val 0)).getD v.val 0 =
                    acc.getD v.val 0 + (if v = u0 then acc.getD v0.val 0 else 0) := by
                intro v
                by_cases hv : v = u0
                · subst hv; rw [if_pos rfl, getD_set_self _ _ _ _ (by rw [hal]; exact u0.isLt)]
                · rw [if_neg hv, getD_set_ne _ _ _ _ _ (fun h => hv (Fin.ext h.symm))]; omega
              simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hu0_mem]
              omega
            · have hset_eq :
                  (Finset.univ.filter fun v : Fin n =>
                    comp.getD v.val 0 = c ∧ (pos v < rem ∨ isRoot.getD v.val 0 = 1)) =
                  (Finset.univ.filter fun v : Fin n =>
                    comp.getD v.val 0 = c ∧ (pos v < rem + 1 ∨ isRoot.getD v.val 0 = 1)) := by
                ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hcv, hlt | hr1⟩
                  · exact ⟨hcv, Or.inl (Nat.lt_succ_of_lt hlt)⟩
                  · exact ⟨hcv, Or.inr hr1⟩
                · rintro ⟨hcv, hlt | hr1⟩
                  · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
                    · exact ⟨hcv, Or.inl h'⟩
                    · have hv_eq : v = v0 := Fin.ext (by rw [← hpos_q v, h'])
                      rw [hv_eq] at hcv; exact absurd hcv hc0
                  · exact ⟨hcv, Or.inr hr1⟩
              rw [hset_eq]
              refine Finset.sum_congr rfl fun v hv => ?_
              have hcv : comp.getD v.val 0 = c := (Finset.mem_filter.mp hv).2.1
              have hne : u0.val ≠ v.val := fun h => by
                have : u0 = v := Fin.ext h; rw [← this, hcomp_u0_v0] at hcv; exact hc0 hcv
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
        · -- `v0` is a root (`isRoot[v0] = 1`): state unchanged, `pos v < rem ∨ isRoot[v] = 1` unchanged!
          rw [if_neg hr0]
          have hr1 : isRoot.getD v0.val 0 = 1 := by
            rcases hpr.2.2.2.1 v0 with h | h <;> change isRoot.getD v0.val 0 = _ at h <;> omega
          have hiff : ∀ v : Fin n,
              (pos v < rem ∨ isRoot.getD v.val 0 = 1) ↔
              (pos v < rem + 1 ∨ isRoot.getD v.val 0 = 1) := by
            intro v; constructor
            · rintro (h | h)
              · exact Or.inl (Nat.lt_succ_of_lt h)
              · exact Or.inr h
            · rintro (h | h)
              · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
                · exact Or.inl h'
                · right; have : v = v0 := Fin.ext (by rw [← hpos_q v, h']); rw [this]; exact hr1
              · exact Or.inr h
          refine ih hcur acc (by omega) hhl hal
            (by
              have : (Finset.univ.filter fun v : Fin n => pos v < rem ∨ isRoot.getD v.val 0 = 1) =
                  (Finset.univ.filter fun v : Fin n => pos v < rem + 1 ∨ isRoot.getD v.val 0 = 1) := by
                ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff v]
              rw [this]; exact hsum)
            (fun e => ⟨(hhb e).1, fun hlt => (hhb e).2.1 (Nat.lt_succ_of_lt hlt), (hhb e).2.2⟩)
            hzero
            (fun v => by
              rw [hinf v]
              by_cases hp : pos v < rem ∨ isRoot.getD v.val 0 = 1
              · rw [if_pos hp, if_pos ((hiff v).mp hp)]
              · rw [if_neg hp, if_neg (fun h => hp ((hiff v).mpr h))])
            (fun c hc => by
              have : (Finset.univ.filter fun v : Fin n =>
                  comp.getD v.val 0 = c ∧ (pos v < rem ∨ isRoot.getD v.val 0 = 1)) =
                (Finset.univ.filter fun v : Fin n =>
                  comp.getD v.val 0 = c ∧ (pos v < rem + 1 ∨ isRoot.getD v.val 0 = 1)) := by
                ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff v]
              rw [this]; exact hcsum c hc)
    exact hloop n hStart accStart le_rfl hhS haS
      (by
        have : (Finset.univ.filter fun v : Fin n => pos v < n ∨ isRoot.getD v.val 0 = 1) = Finset.univ := by
          ext v; simp [hpos_lt v]
        rw [this]; exact hsumS)
      (fun e => ⟨le_rfl, fun _ => rfl, by omega⟩)
      (fun _ _ => rfl)
      (fun v => by rw [if_pos (Or.inl (hpos_lt v))]; exact hinfS v)
      (fun c _ => by
        congr 1; ext v; simp [hpos_lt v])
  -- Step 5: Apply `hts_inv` to forward pass (`sgn = 1`) and backward pass (`sgn = -1`)!
  have htsF := hts_inv G.tail G.head tails hg.tail_eq (fun e hi => (ht.intra_iff e).mp hi)
    bfsF hbfsF hqtF 1
    (fun hcur e0 d v => by
      have := inflow_add_edge G (fun e => (hcur.getD e.val 0 : ℤ)) e0 d v; linarith)
    (fun v => (ia0.getD v.val 0 : ℤ)) h0 oa0 hinit.1 hinit.2.1 hoa0_sum_le
    (fun v => by rw [hinflow0 v]; ring)
  set finF := Countdown.run treeSumFlag treeSumStep n
    ((n, m), (bfsF.2.2.1, isRoot, bfsF.2.2.2, tails, h0, oa0))
  set h1 := finF.2.2.2.2.2.1
  set oaF := finF.2.2.2.2.2.2
  have htsB := hts_inv G.head G.tail heads hg.head_eq (fun e hi => ((ht.intra_iff e).mp hi).symm)
    bfsB hbfsB hqtB (-1)
    (fun hcur e0 d v => by
      have := inflow_add_edge G (fun e => (hcur.getD e.val 0 : ℤ)) e0 d v; linarith)
    (fun v => -(if isRoot.getD v.val 0 = 1 then (oaF.getD v.val 0 : ℤ) else 0))
    h1 ia0 htsF.1 hinit.2.2.1 hia0_sum_le
    (fun v => by have := htsF.2.2.2.2.1 v; linarith)
  set finB := Countdown.run treeSumFlag treeSumStep n
    ((n, m), (bfsB.2.2.1, isRoot, bfsB.2.2.2, heads, h1, ia0))
  set h2 := finB.2.2.2.2.2.1
  set iaB := finB.2.2.2.2.2.2
  have hzero_int : ∀ v : Fin n, G.inflow (R := ℤ) (fun e => (h2.getD e.val 0 : ℤ)) v = 0 := by
    intro v
    rw [htsB.2.2.2.2.1 v]
    by_cases hr : isRoot.getD v.val 0 = 1
    · rw [if_pos hr, if_pos hr]
      obtain ⟨c, hc, hrc⟩ := (hpr.2.2.2.2 v).mp hr
      have hoa_c : oaF.getD v.val 0 =
          (Finset.univ.filter fun e : Fin m => intra.getD e.val 0 = 1 ∧ comp.getD (G.tail e).val 0 = c).card := by
        rw [← hrc, htsF.2.2.2.2.2 c hc, (hcomp_eq_cnt c hc).1]
      have hia_c : iaB.getD v.val 0 =
          (Finset.univ.filter fun e : Fin m => intra.getD e.val 0 = 1 ∧ comp.getD (G.tail e).val 0 = c).card := by
        rw [← hrc, htsB.2.2.2.2.2 c hc, (hcomp_eq_cnt c hc).2]
      change -(oaF.getD v.val 0 : ℤ) - (-1) * (iaB.getD v.val 0 : ℤ) = 0
      rw [hoa_c, hia_c]; ring
    · rw [if_neg hr, if_neg hr]; ring
  refine ⟨htsB.1, ?_, ?_, hzero_int, fun v => by rw [inflow_cast_real, hzero_int v]; simp⟩
  · intro e hsame
    have hint1 : intra.getD e.val 0 = 1 := (ht.intra_iff e).mpr hsame
    have hh0 : h0.getD e.val 0 = 1 := by rw [hh0_val e, hint1]
    have h1b : h0.getD e.val 0 ≤ h1.getD e.val 0 ∧ h1.getD e.val 0 ≤ h0.getD e.val 0 + m := htsF.2.2.1 e
    have h2b : h1.getD e.val 0 ≤ h2.getD e.val 0 ∧ h2.getD e.val 0 ≤ h1.getD e.val 0 + m := htsB.2.2.1 e
    change 1 ≤ h2.getD e.val 0 ∧ h2.getD e.val 0 ≤ 2 * m + 1
    omega
  · intro e hdiff
    have hint0 : intra.getD e.val 0 = 0 := by
      rcases ht.intra_01 e with h | h
      · exact h
      · exact absurd ((ht.intra_iff e).mp h) hdiff
    rw [htsB.2.2.2.1 e hint0, htsF.2.2.2.1 e hint0, hinit.2.2.2.1 e, hint0]

/-- Correctness of standalone `sccInteriorCirc`. -/
theorem sccInteriorCirc_spec {n m : ℕ} (G : Digraph n m) (g : FlatGraph) (hg : FlatGraphSpec G g) :
    SccInteriorCircSpec G (sccTopo g) (sccInteriorCirc g) :=
  sccInteriorCircFromTopo_spec G g (sccTopo g) hg (sccTopo_spec G g hg)

end BlockFlow.Word.DirectedSpectral
