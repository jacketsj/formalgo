import BlockFlow.Word.Applications.Multi.KMultiBFSBase
import MachineKit.VerifiedMoving
import BlockFlow.Core.Graph
import Engine.ClonePlan

set_option linter.all false

/-!
# Linear-Time Flat CSR & Multi-Source Intra-SCC BFS (`DirectedSpectral/FlatCSR.lean`)

Reusable `O(n + m + 1)` small-word `VerifiedRegion` primitives for directed graph algorithms
(shared by Kosaraju SCC, SCC tree-sum interior circulation, Lemma 7.3 rounding, and Lemma 6.2):

1. `FlatGraph` / `FlatGraphSpec`: flat representation `((n, m), (tails, heads))` of `Digraph n m`.
2. `Reachable G u v`: inductive directed reachability relation on `Digraph n m`.
3. `copyNatListRegion`: `O(xs.length + 1)` list cloning via `Engine.ClonePlan`.
4. `buildFlatCSR` / `buildFlatCSRRegion`: `O(n + m + 1)` CSR `(off, adj)` builder for any
   endpoint list `endpt : List ℕ` (used for both forward and reverse adjacency lists),
   proving `CSRSpec endpoint off adj`.
5. `multiIntraBFS` / `multiIntraBFSRegion`: `O(n + m + 1)` multi-source BFS from a list of
   distinct roots restricted to edges with `intraMask[e] = 1`, returning `(qTail, (vis, q, par))`
   with parent-tree and closure specifications.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open BlockFlow
open BlockFlow.Word.Applications.Multi

/-- Helper: `getD` after `List.set` at the same in-bounds index. -/
theorem getD_set_self {α : Type} (xs : List α) (i : ℕ) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

/-- Helper: `getD` after `List.set` at a distinct index. -/
theorem getD_set_ne {α : Type} (xs : List α) (i j : ℕ) (v d : α) (hne : i ≠ j) :
    (xs.set i v).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]

/-- Helper: `SizeOK B xs` implies `xs.getD i 0 < B` whenever `0 < B`. -/
theorem sizeOK_getD_lt {B : ℕ} {xs : List ℕ} (h : SizeOK B xs) (hpos : 0 < B) (i : ℕ) :
    xs.getD i 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  exact SizeOK.nat_iff.mp (SizeOK.rowGet h (SizeOK.nat_iff.mpr hpos))

/-! ## 1. `FlatGraph`, `Reachable`, and `copyNatListRegion` -/

/-- Flat digraph `((n, m), (tails, heads))` representing a `Digraph n m`. -/
abbrev FlatGraph := (ℕ × ℕ) × (List ℕ × List ℕ)

/-- Specification linking a `FlatGraph` to a mathematical `Digraph n m`. -/
structure FlatGraphSpec {n m : ℕ} (G : Digraph n m) (g : FlatGraph) : Prop where
  n_eq : g.1.1 = n
  m_eq : g.1.2 = m
  tails_len : g.2.1.length = m
  heads_len : g.2.2.length = m
  tail_eq : ∀ e : Fin m, g.2.1.getD e.val 0 = (G.tail e).val
  head_eq : ∀ e : Fin m, g.2.2.getD e.val 0 = (G.head e).val

/-- Construct a `FlatGraph` from a `Digraph n m`. -/
def FlatGraph.ofDigraph {n m : ℕ} (G : Digraph n m) : FlatGraph :=
  ((n, m), (List.ofFn fun e => (G.tail e).val, List.ofFn fun e => (G.head e).val))

theorem FlatGraph.ofDigraph_spec {n m : ℕ} (G : Digraph n m) :
    FlatGraphSpec G (FlatGraph.ofDigraph G) where
  n_eq := rfl
  m_eq := rfl
  tails_len := by simp [FlatGraph.ofDigraph]
  heads_len := by simp [FlatGraph.ofDigraph]
  tail_eq e := by
    simp only [FlatGraph.ofDigraph, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      e.isLt, ↓reduceDIte, Option.getD_some]
  head_eq e := by
    simp only [FlatGraph.ofDigraph, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      e.isLt, ↓reduceDIte, Option.getD_some]

/-- Directed reachability in `G : Digraph n m`. -/
inductive Reachable {n m : ℕ} (G : Digraph n m) : Fin n → Fin n → Prop where
  | refl (v : Fin n) : Reachable G v v
  | step {u v w : Fin n} (e : Fin m) :
      G.tail e = u → G.head e = v → Reachable G v w → Reachable G u w

theorem Reachable.single {n m : ℕ} {G : Digraph n m} (e : Fin m) :
    Reachable G (G.tail e) (G.head e) :=
  Reachable.step e rfl rfl (Reachable.refl _)

theorem Reachable.trans {n m : ℕ} {G : Digraph n m} {u v w : Fin n}
    (h1 : Reachable G u v) (h2 : Reachable G v w) : Reachable G u w := by
  induction h1 with
  | refl _ => exact h2
  | step e ht hh _ ih => exact Reachable.step e ht hh (ih h2)

theorem Reachable.snoc {n m : ℕ} {G : Digraph n m} {u v w : Fin n}
    (h1 : Reachable G u v) (e : Fin m) (ht : G.tail e = v) (hh : G.head e = w) :
    Reachable G u w :=
  h1.trans (Reachable.step e ht hh (Reachable.refl w))

/-- List cloning region (`cost = 7 * xs.length + 4`). -/
private theorem copyNatList_bound (xs : List ℕ) :
    (ClonePlan.plan (List ℕ)).cost xs ≤ ClonePlan.work xs := le_rfl

noncomputable def copyNatListRegion : VerifiedRegion (fun xs : List ℕ => (xs, xs)) :=
  verified_bounded(ClonePlan.plan (List ℕ), ClonePlan.work (A := List ℕ), copyNatList_bound)

theorem copyNatListRegion_cost (xs : List ℕ) :
    copyNatListRegion.plan.cost xs = 7 * xs.length + 4 :=
  ClonePlan.work_list xs

/-! ## 2. `O(n + m + 1)` Flat CSR Builder (`buildFlatCSR`, `buildFlatCSRRegion`) -/

private abbrev FCsrDegState := (ℕ × ℕ) × (List ℕ × List ℕ)

private def fcsrDegRem (s : FCsrDegState) : ℕ := s.1.1
private def fcsrDegFlag (_ : FCsrDegState) : ℕ := 0

private def fcsrDegStep (s : FCsrDegState) : FCsrDegState :=
  let rem := s.1.1
  let e := s.1.2
  let endpt := s.2.1
  let deg := s.2.2
  let u := endpt.getD e 0
  ((rem - 1, e + 1), (endpt, deg.set u (deg.getD u 0 + 1)))

private noncomputable def fcsrDegStepRegion : VerifiedRegion fcsrDegStep :=
  verified_action(fcsrDegStep)

private noncomputable def fcsrDegProbe : CheckedProbe (Countdown.more fcsrDegRem fcsrDegFlag) :=
  compile_checked_probe(Countdown.more fcsrDegRem fcsrDegFlag)

private def fcsrDegBound :
    IterationBound (Kernel.call fcsrDegStep fcsrDegStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21, h22.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, he, hend, hdeg⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem
    have hev := SizeOK.nat_iff.mp he
    have hdv := sizeOK_getD_lt hdeg (by omega) (s.2.1.getD s.1.2 0)
    unfold fcsrDegStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hend,
      SizeOK.rowSet (hdeg.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, he, hend, hdeg⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), he.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨hend.widen (by omega), hdeg.widen (by omega)⟩⟩

private instance : Growth fcsrDegRem := by unfold fcsrDegRem; infer_instance

private noncomputable def fcsrDegLoopRegion :
    VerifiedRegion (Countdown.output fcsrDegRem fcsrDegFlag fcsrDegStep) :=
  VerifiedRegion.countdown fcsrDegRem fcsrDegFlag fcsrDegStep fcsrDegStepRegion fcsrDegProbe
    (fun _ _ => rfl) fcsrDegBound

private theorem fcsrDegLoopRegion_cost (s : FCsrDegState) :
    fcsrDegLoopRegion.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one fcsrDegFlag fcsrDegStep s.1.1 s

private abbrev FCsrPreState := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private def fcsrPreRem (s : FCsrPreState) : ℕ := s.1.1
private def fcsrPreFlag (_ : FCsrPreState) : ℕ := 0

private def fcsrPreStep (s : FCsrPreState) : FCsrPreState :=
  let rem := s.1.1
  let v := s.1.2.1
  let acc := s.1.2.2
  let deg := s.2.1
  let off := s.2.2.1
  let cur := s.2.2.2
  let acc' := acc + deg.getD v 0
  ((rem - 1, v + 1, acc'), (deg, off.set (v + 1) acc', cur.set v acc))

private noncomputable def fcsrPreStepRegion : VerifiedRegion fcsrPreStep :=
  verified_action(fcsrPreStep)

private noncomputable def fcsrPreProbe : CheckedProbe (Countdown.more fcsrPreRem fcsrPreFlag) :=
  compile_checked_probe(Countdown.more fcsrPreRem fcsrPreFlag)

private def fcsrPreBound :
    IterationBound (Kernel.call fcsrPreStep fcsrPreStepRegion.plan.cost) where
  cap := bilinearEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK (m * (k + 1) + m) s.1.2.2 ∧
      SizeOK m s.2.1 ∧
      SizeOK (m * (k + 1) + m) s.2.2.1 ∧ SizeOK (m * (k + 1) + m) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h122.widen (by nlinarith),
      h21, h221.widen (by nlinarith), h222.widen (by nlinarith)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hacc, hdeg, hoff, hcur⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hav := SizeOK.nat_iff.mp hacc
    have hdv := sizeOK_getD_lt hdeg hm s.1.2.1
    unfold fcsrPreStep; dsimp only
    have hacc' : s.1.2.2 + s.2.1.getD s.1.2.1 0 < m * (k + 1 + 1) + m := by nlinarith
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr hacc', hdeg,
      SizeOK.rowSet (hoff.widen (by nlinarith)) (SizeOK.nat_iff.mpr hacc'),
      SizeOK.rowSet (hcur.widen (by nlinarith)) (SizeOK.nat_iff.mpr (by nlinarith))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hv, hacc, hdeg, hoff, hcur⟩ := hst
    change SizeOK (m * (k + 1) + m + k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by nlinarith),
        SizeOK.pair_iff.mpr ⟨hv.widen (by nlinarith), hacc.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr ⟨hdeg.widen (by nlinarith),
        SizeOK.pair_iff.mpr ⟨hoff.widen (by omega), hcur.widen (by omega)⟩⟩⟩

private instance : Growth fcsrPreRem := by unfold fcsrPreRem; infer_instance

private noncomputable def fcsrPreLoopRegion :
    VerifiedRegion (Countdown.output fcsrPreRem fcsrPreFlag fcsrPreStep) :=
  VerifiedRegion.countdown fcsrPreRem fcsrPreFlag fcsrPreStep fcsrPreStepRegion fcsrPreProbe
    (fun _ _ => rfl) fcsrPreBound

private theorem fcsrPreLoopRegion_cost (s : FCsrPreState) :
    fcsrPreLoopRegion.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one fcsrPreFlag fcsrPreStep s.1.1 s

private abbrev FCsrFillState := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private def fcsrFillRem (s : FCsrFillState) : ℕ := s.1.1
private def fcsrFillFlag (_ : FCsrFillState) : ℕ := 0

private def fcsrFillStep (s : FCsrFillState) : FCsrFillState :=
  let rem := s.1.1
  let e := s.1.2
  let endpt := s.2.1
  let cur := s.2.2.1
  let adj := s.2.2.2
  let u := endpt.getD e 0
  let p := cur.getD u 0
  ((rem - 1, e + 1), (endpt, cur.set u (p + 1), adj.set p e))

private noncomputable def fcsrFillStepRegion : VerifiedRegion fcsrFillStep :=
  verified_action(fcsrFillStep)

private noncomputable def fcsrFillProbe : CheckedProbe (Countdown.more fcsrFillRem fcsrFillFlag) :=
  compile_checked_probe(Countdown.more fcsrFillRem fcsrFillFlag)

private def fcsrFillBound :
    IterationBound (Kernel.call fcsrFillStep fcsrFillStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2.1 ∧ SizeOK (m + k) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21,
      h221.widen (by omega), h222.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, he, hend, hcur, hadj⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem
    have hev := SizeOK.nat_iff.mp he
    have hpv := sizeOK_getD_lt hcur (by omega) (s.2.1.getD s.1.2 0)
    unfold fcsrFillStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hend,
      SizeOK.rowSet (hcur.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
      SizeOK.rowSet (hadj.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, he, hend, hcur, hadj⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), he.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨hend.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hcur.widen (by omega), hadj.widen (by omega)⟩⟩⟩

private instance : Growth fcsrFillRem := by unfold fcsrFillRem; infer_instance

private noncomputable def fcsrFillLoopRegion :
    VerifiedRegion (Countdown.output fcsrFillRem fcsrFillFlag fcsrFillStep) :=
  VerifiedRegion.countdown fcsrFillRem fcsrFillFlag fcsrFillStep fcsrFillStepRegion fcsrFillProbe
    (fun _ _ => rfl) fcsrFillBound

private theorem fcsrFillLoopRegion_cost (s : FCsrFillState) :
    fcsrFillLoopRegion.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one fcsrFillFlag fcsrFillStep s.1.1 s

/-- Build flat CSR `(off, adj)` from `((n, m), endpt)` in `O(n + m + 1)` time. -/
def buildFlatCSR (x : (ℕ × ℕ) × List ℕ) : List ℕ × List ℕ :=
  let n := x.1.1
  let m := x.1.2
  let endpt := x.2
  let deg := (Countdown.output fcsrDegRem fcsrDegFlag fcsrDegStep
    ((m, 0), (endpt, List.replicate n 0))).2.2
  let pre := Countdown.output fcsrPreRem fcsrPreFlag fcsrPreStep
    ((n, 0, 0), (deg, List.replicate (n + 1) 0, List.replicate n 0))
  let off := pre.2.2.1
  let cur := pre.2.2.2
  let adj := (Countdown.output fcsrFillRem fcsrFillFlag fcsrFillStep
    ((m, 0), (endpt, cur, List.replicate m 0))).2.2.2
  (off, adj)

private theorem fcsrDeg_endpt (k : ℕ) (s : FCsrDegState) :
    (Countdown.run fcsrDegFlag fcsrDegStep k s).2.1 = s.2.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, fcsrDegFlag, if_true]
    exact ih (fcsrDegStep s)

/-- Compiled `O(n + m + 1)` region computing `buildFlatCSR`. -/
noncomputable def buildFlatCSRRegion : VerifiedRegion buildFlatCSR :=
  (verified_moving_action (fun x : (ℕ × ℕ) × List ℕ => (x.1.1, x)))
    |>.thenDo (zerosRegion.first ((ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action (fun z : List ℕ × ((ℕ × ℕ) × List ℕ) =>
      ((((z.2.1.2, 0), (z.2.2, z.1)) : FCsrDegState), z.2.1)))
    |>.thenDo (fcsrDegLoopRegion.first (ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : FCsrDegState × (ℕ × ℕ) =>
      (z.2.1 + 1, (z.1.2.1, z.1.2.2, z.2))))
    |>.thenDo (zerosRegion.first (List ℕ × List ℕ × (ℕ × ℕ)))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × List ℕ × (ℕ × ℕ)) =>
      (z.2.2.2.1, (z.2.1, z.2.2.1, z.1, z.2.2.2))))
    |>.thenDo (zerosRegion.first (List ℕ × List ℕ × List ℕ × (ℕ × ℕ)))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × List ℕ × List ℕ × (ℕ × ℕ)) =>
      ((((z.2.2.2.2.1, 0, 0), (z.2.2.1, z.2.2.2.1, z.1)) : FCsrPreState), (z.2.1, z.2.2.2.2.2))))
    |>.thenDo (fcsrPreLoopRegion.first (List ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : FCsrPreState × (List ℕ × ℕ) =>
      (z.2.2, (z.2.1, z.1.2.2.1, z.1.2.2.2, z.2.2))))
    |>.thenDo (zerosRegion.first (List ℕ × List ℕ × List ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × List ℕ × List ℕ × ℕ) =>
      ((((z.2.2.2.2, 0), (z.2.1, z.2.2.2.1, z.1)) : FCsrFillState), z.2.2.1)))
    |>.thenDo (fcsrFillLoopRegion.first (List ℕ))
    |>.thenDo (verified_moving_action (fun z : FCsrFillState × List ℕ => (z.2, z.1.2.2.2)))
    |>.congr (fun x => by
      dsimp only [buildFlatCSR, Countdown.output, fcsrDegRem, fcsrPreRem, fcsrFillRem]
      have h := fcsrDeg_endpt x.1.2 ((x.1.2, 0), (x.2, List.replicate x.1.1 0))
      dsimp only at h
      rw [h])

theorem buildFlatCSRRegion_cost (x : (ℕ × ℕ) × List ℕ) :
    buildFlatCSRRegion.plan.cost x ≤ 25 * x.1.1 + 15 * x.1.2 + 40 := by
  dsimp only [buildFlatCSRRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have h1 := fcsrDegLoopRegion_cost ((x.1.2, 0), (x.2, List.replicate x.1.1 0))
  have h2 := fcsrPreLoopRegion_cost
    ((x.1.1, 0, 0),
      ((Countdown.output fcsrDegRem fcsrDegFlag fcsrDegStep
        ((x.1.2, 0), (x.2, List.replicate x.1.1 0))).2.2,
       List.replicate (x.1.1 + 1) 0, List.replicate x.1.1 0))
  have h3 := fcsrFillLoopRegion_cost
    ((x.1.2, 0),
      ((Countdown.output fcsrDegRem fcsrDegFlag fcsrDegStep
        ((x.1.2, 0), (x.2, List.replicate x.1.1 0))).2.1,
       (Countdown.output fcsrPreRem fcsrPreFlag fcsrPreStep
        ((x.1.1, 0, 0),
          ((Countdown.output fcsrDegRem fcsrDegFlag fcsrDegStep
            ((x.1.2, 0), (x.2, List.replicate x.1.1 0))).2.2,
           List.replicate (x.1.1 + 1) 0, List.replicate x.1.1 0))).2.2.2,
       List.replicate x.1.2 0))
  dsimp only at h1 h2 h3 ⊢
  omega

/-- Exact length of the offset array returned by `buildFlatCSR` (even on arbitrary inputs). -/
theorem buildFlatCSR_off_len (x : (ℕ × ℕ) × List ℕ) :
    (buildFlatCSR x).1.length = x.1.1 + 1 := by
  unfold buildFlatCSR; dsimp only [Countdown.output, fcsrPreRem]
  have hpre_len : ∀ (k : ℕ) (s : FCsrPreState),
      (Countdown.run fcsrPreFlag fcsrPreStep k s).2.2.1.length = s.2.2.1.length := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro s; simp only [Countdown.run, fcsrPreFlag, if_true]
      rw [ih]; unfold fcsrPreStep; simp
  rw [hpre_len]; simp

/-- Exact `CSRSpec` proof for `buildFlatCSR`. -/
theorem buildFlatCSR_spec {n m : ℕ} (endpt : List ℕ) (endpoint : Fin m → Fin n)
    (hend : ∀ e : Fin m, endpt.getD e.val 0 = (endpoint e).val) :
    CSRSpec endpoint (buildFlatCSR ((n, m), endpt)).1 (buildFlatCSR ((n, m), endpt)).2 := by
  -- Pass 1: degree array
  have hdeg_inv : ∀ (rem e : ℕ) (deg : List ℕ),
      e + rem = m → deg.length = n →
      (∀ u : Fin n, deg.getD u.val 0 =
        (Finset.univ.filter fun e' : Fin m => e'.val < e ∧ endpoint e' = u).card) →
      let fin := Countdown.run fcsrDegFlag fcsrDegStep rem ((rem, e), (endpt, deg))
      fin.2.2.length = n ∧
      ∀ u : Fin n, fin.2.2.getD u.val 0 =
        (Finset.univ.filter fun e' : Fin m => endpoint e' = u).card := by
    intro rem
    induction rem with
    | zero =>
      intro e deg hsum hlen hinv
      have he : e = m := by omega
      subst he
      simp only [Countdown.run]
      refine ⟨hlen, fun u => ?_⟩
      rw [hinv u]; congr 1; ext e'; simp
    | succ rem ih =>
      intro e deg hsum hlen hinv
      simp only [Countdown.run, fcsrDegFlag, if_true]
      unfold fcsrDegStep; dsimp only
      have he_lt : e < m := by omega
      have hu_eq : endpt.getD e 0 = (endpoint ⟨e, he_lt⟩).val := hend ⟨e, he_lt⟩
      have hu_lt : endpt.getD e 0 < deg.length := by rw [hlen, hu_eq]; exact (endpoint _).isLt
      refine ih (e + 1) _ (by omega) (by simp [hlen]) fun u => ?_
      have hset : (Finset.univ.filter fun e' : Fin m => e'.val < e + 1 ∧ endpoint e' = u) =
          if endpoint ⟨e, he_lt⟩ = u then
            insert ⟨e, he_lt⟩ (Finset.univ.filter fun e' : Fin m => e'.val < e ∧ endpoint e' = u)
          else Finset.univ.filter fun e' : Fin m => e'.val < e ∧ endpoint e' = u := by
        split_ifs with heq
        · ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hp⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inr ⟨h, hp⟩
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | ⟨hlt, hp⟩)
            · exact ⟨Nat.lt_succ_self e, heq⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
        · ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hp⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact ⟨h, hp⟩
            · exact absurd (by
                have hfin : (⟨e, he_lt⟩ : Fin m) = e' := Fin.ext h.symm
                rw [hfin]; exact hp) heq
          · rintro ⟨hlt, hp⟩; exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
      rw [hset]
      by_cases heq : endpoint ⟨e, he_lt⟩ = u
      · rw [if_pos heq, Finset.card_insert_of_notMem (by simp)]
        have hidx : endpt.getD e 0 = u.val := by rw [hu_eq, heq]
        rw [← hidx, getD_set_self _ _ _ _ hu_lt, hidx, hinv u]
      · rw [if_neg heq]
        have hne : endpt.getD e 0 ≠ u.val := by
          rw [hu_eq]; intro h; exact heq (Fin.ext h)
        rw [getD_set_ne _ _ _ _ _ hne, hinv u]
  have hdeg := hdeg_inv m 0 (List.replicate n 0) (by omega) List.length_replicate (fun u => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact u.isLt),
      List.getElem_replicate]; simp)
  set deg := (Countdown.run fcsrDegFlag fcsrDegStep m
    ((m, 0), (endpt, List.replicate n 0))).2.2
  -- Pass 2: prefix sum
  have hpre_inv : ∀ (rem v acc : ℕ) (off cur : List ℕ),
      v + rem = n → off.length = n + 1 → cur.length = n →
      off.getD 0 0 = 0 →
      acc = (Finset.univ.filter fun e' : Fin m => (endpoint e').val < v).card →
      off.getD v 0 = acc →
      (∀ u : Fin n, u.val < v →
        off.getD u.val 0 = cur.getD u.val 0 ∧
        off.getD (u.val + 1) 0 = off.getD u.val 0 + deg.getD u.val 0) →
      let fin := Countdown.run fcsrPreFlag fcsrPreStep rem ((rem, v, acc), (deg, off, cur))
      fin.2.2.1.length = n + 1 ∧ fin.2.2.2.length = n ∧
      fin.2.2.1.getD 0 0 = 0 ∧ fin.2.2.1.getD n 0 = m ∧
      (∀ u : Fin n,
        fin.2.2.1.getD u.val 0 = fin.2.2.2.getD u.val 0 ∧
        fin.2.2.1.getD (u.val + 1) 0 = fin.2.2.1.getD u.val 0 + deg.getD u.val 0) := by
    intro rem
    induction rem with
    | zero =>
      intro v acc off cur hsum hoff hcur h0 hacc hfv hinv
      have hv : v = n := by omega
      simp only [Countdown.run]
      have hm_eq : acc = m := by
        rw [hacc, hv]
        have : (Finset.univ.filter fun e' : Fin m => (endpoint e').val < n) = Finset.univ := by
          ext e'; simp
        rw [this]; simp
      exact ⟨hoff, hcur, h0, by rw [← hv, hfv, hm_eq], fun u => hinv u (by omega)⟩
    | succ rem ih =>
      intro v acc off cur hsum hoff hcur h0 hacc hfv hinv
      simp only [Countdown.run, fcsrPreFlag, if_true]
      unfold fcsrPreStep; dsimp only
      have hv_lt : v < n := by omega
      have hacc' : acc + deg.getD v 0 =
          (Finset.univ.filter fun e' : Fin m => (endpoint e').val < v + 1).card := by
        rw [hacc, hdeg.2 ⟨v, hv_lt⟩]
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e'; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (h | h); · omega
            · rw [h]; exact Nat.lt_succ_self v
          · intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inl h
            · exact Or.inr (Fin.ext h)
        · rw [Finset.disjoint_left]; intro e' h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rw [h2] at h1; exact Nat.lt_irrefl v h1
      refine ih (v + 1) (acc + deg.getD v 0) _ _ (by omega) (by simp [hoff]) (by simp [hcur])
        (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
            ← List.getD_eq_getElem?_getD, h0])
        hacc'
        (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hoff]; omega),
            Option.getD_some])
        (fun u hu => ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
      · have h1 := hinv u hlt
        constructor
        · rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega)]
          exact h1.1
        · rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_ne _ _ _ _ _ (by omega)]
          exact h1.2
      · constructor
        · rw [heq, getD_set_ne _ _ _ _ _ (by omega), hfv,
            getD_set_self _ _ _ _ (by rw [hcur]; omega)]
        · rw [heq, getD_set_self _ _ _ _ (by rw [hoff]; omega),
            getD_set_ne _ _ _ _ _ (by omega), hfv]
  have hpre := hpre_inv n 0 0 (List.replicate (n + 1) 0) (List.replicate n 0)
    (by omega) List.length_replicate List.length_replicate
    (by simp) (by simp) (by simp) (fun _ hu => by omega)
  set pre := Countdown.run fcsrPreFlag fcsrPreStep n
    ((n, 0, 0), (deg, List.replicate (n + 1) 0, List.replicate n 0))
  set off := pre.2.2.1
  set cur0 := pre.2.2.2
  have hpre_len1 : off.length = n + 1 := hpre.1
  have hpre_len2 : cur0.length = n := hpre.2.1
  have hpre_0 : off.getD 0 0 = 0 := hpre.2.2.1
  have hpre_n : off.getD n 0 = m := hpre.2.2.2.1
  have hpre_u : ∀ u : Fin n, off.getD u.val 0 = cur0.getD u.val 0 ∧
      off.getD (u.val + 1) 0 = off.getD u.val 0 + deg.getD u.val 0 := hpre.2.2.2.2
  have hoff_mono : ∀ u : Fin n, off.getD u.val 0 ≤ off.getD (u.val + 1) 0 := fun u => by
    have := (hpre_u u).2; omega
  have hoff_le_m : ∀ v ≤ n, off.getD v 0 ≤ m := by
    intro v hv
    have hstep : ∀ k ≤ n, off.getD (n - k) 0 ≤ off.getD n 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt : n - (k + 1) < n := by omega
        have h1 := hoff_mono ⟨n - (k + 1), hlt⟩
        have h2 : n - (k + 1) + 1 = n - k := by omega
        rw [h2] at h1
        exact h1.trans (ih (by omega))
    have := hstep (n - v) (by omega)
    rw [Nat.sub_sub_self hv, hpre_n] at this
    exact this
  have hoff_disj : ∀ (u1 u2 : Fin n), u1 ≠ u2 →
      off.getD (u1.val + 1) 0 ≤ off.getD u2.val 0 ∨
      off.getD (u2.val + 1) 0 ≤ off.getD u1.val 0 := by
    have hle : ∀ a b : ℕ, a ≤ b → b ≤ n → off.getD a 0 ≤ off.getD b 0 := by
      intro a b hab hbn
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        rw [ha0]
      | succ b ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hab) with hlt | rfl
        · exact (ih (Nat.le_of_lt_succ hlt) (by omega)).trans (hoff_mono ⟨b, by omega⟩)
        · exact le_rfl
    intro u1 u2 hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · left; exact hle (u1.val + 1) u2.val h u2.isLt.le
    · right; exact hle (u2.val + 1) u1.val h u1.isLt.le
  -- Pass 3: fill adjacency array
  have hfill_inv : ∀ (rem e : ℕ) (cur adj : List ℕ),
      e + rem = m → cur.length = n → adj.length = m →
      (∀ u : Fin n, cur.getD u.val 0 = off.getD u.val 0 +
        (Finset.univ.filter fun e' : Fin m => e'.val < e ∧ endpoint e' = u).card) →
      (∀ (u : Fin n) (j : ℕ), off.getD u.val 0 ≤ j → j < cur.getD u.val 0 →
        ∃ h : adj.getD j 0 < m, endpoint ⟨adj.getD j 0, h⟩ = u) →
      (∀ e' : Fin m, e'.val < e →
        ∃ j, off.getD (endpoint e').val 0 ≤ j ∧ j < cur.getD (endpoint e').val 0 ∧
          adj.getD j 0 = e'.val) →
      let fin := Countdown.run fcsrFillFlag fcsrFillStep rem ((rem, e), (endpt, cur, adj))
      fin.2.2.2.length = m ∧
      (∀ (u : Fin n) (j : ℕ), off.getD u.val 0 ≤ j → j < off.getD (u.val + 1) 0 →
        ∃ h : fin.2.2.2.getD j 0 < m, endpoint ⟨fin.2.2.2.getD j 0, h⟩ = u) ∧
      (∀ e' : Fin m,
        ∃ j, off.getD (endpoint e').val 0 ≤ j ∧ j < off.getD ((endpoint e').val + 1) 0 ∧
          fin.2.2.2.getD j 0 = e'.val) := by
    intro rem
    induction rem with
    | zero =>
      intro e cur adj hsum hcl hal hcur hsrc hsurj
      have he : e = m := by omega
      subst he
      simp only [Countdown.run]
      have hcur_end : ∀ u : Fin n, cur.getD u.val 0 = off.getD (u.val + 1) 0 := fun u => by
        rw [hcur u, (hpre_u u).2, hdeg.2 u]
        congr 2; ext e'; simp
      refine ⟨hal, fun u j hj1 hj2 => hsrc u j hj1 (by rw [hcur_end u]; exact hj2),
        fun e' => by
          obtain ⟨j, hj1, hj2, hj3⟩ := hsurj e' e'.isLt
          exact ⟨j, hj1, by rw [← hcur_end]; exact hj2, hj3⟩⟩
    | succ rem ih =>
      intro e cur adj hsum hcl hal hcur hsrc hsurj
      simp only [Countdown.run, fcsrFillFlag, if_true]
      unfold fcsrFillStep; dsimp only
      have he_lt : e < m := by omega
      set u0 : Fin n := endpoint ⟨e, he_lt⟩
      have hu0_eq : endpt.getD e 0 = u0.val := hend ⟨e, he_lt⟩
      have hp_lt_end : cur.getD u0.val 0 < off.getD (u0.val + 1) 0 := by
        rw [hcur u0, (hpre_u u0).2, hdeg.2 u0]
        have hss : (Finset.univ.filter fun e' : Fin m => e'.val < e ∧ endpoint e' = u0) ⊂
            (Finset.univ.filter fun e' : Fin m => endpoint e' = u0) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e' he' => by simp only [Finset.mem_filter] at he' ⊢; exact ⟨he'.1, he'.2.2⟩,
            fun hEq => by
              have hmem : (⟨e, he_lt⟩ : Fin m) ∈
                  Finset.univ.filter (fun e' : Fin m => endpoint e' = u0) := by simp [u0]
              rw [← hEq] at hmem; simp at hmem⟩
        have := Finset.card_lt_card hss; omega
      have hp_lt_m : cur.getD u0.val 0 < m := lt_of_lt_of_le hp_lt_end (hoff_le_m _ u0.isLt)
      have hp_ge_off : off.getD u0.val 0 ≤ cur.getD u0.val 0 := by rw [hcur u0]; omega
      refine ih (e + 1) _ _ (by omega) (by simp [hcl]) (by simp [hal]) ?_ ?_ ?_
      · intro u
        by_cases hu : u = u0
        · subst hu
          rw [hu0_eq, getD_set_self _ _ _ _ (by rw [hcl]; exact u0.isLt), hcur u0]
          have hset : (Finset.univ.filter fun e' : Fin m => e'.val < e + 1 ∧ endpoint e' = u0) =
              insert ⟨e, he_lt⟩ (Finset.univ.filter fun e' : Fin m => e'.val < e ∧ endpoint e' = u0) := by
            ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, hp⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
              · exact Or.inr ⟨h, hp⟩
              · exact Or.inl (Fin.ext h)
            · rintro (rfl | ⟨hlt, hp⟩)
              · exact ⟨Nat.lt_succ_self e, rfl⟩
              · exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
          rw [hset, Finset.card_insert_of_notMem (by simp)]; omega
        · have hne : endpt.getD e 0 ≠ u.val := by rw [hu0_eq]; exact fun h => hu (Fin.ext h.symm)
          rw [getD_set_ne _ _ _ _ _ hne, hcur u]
          congr 2; ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hp⟩; exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
          · rintro ⟨hlt, hp⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact ⟨h, hp⟩
            · exact absurd (by
                have hfin : e' = ⟨e, he_lt⟩ := Fin.ext h
                have : endpoint e' = u0 := by rw [hfin]
                exact this.symm.trans hp) (Ne.symm hu)
      · intro u j hj1 hj2
        by_cases hu : u = u0
        · subst hu
          rw [hu0_eq, getD_set_self _ _ _ _ (by rw [hcl]; exact u0.isLt)] at hj2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hlt | rfl
          · have hne : cur.getD (endpt.getD e 0) 0 ≠ j := by rw [hu0_eq]; omega
            rw [getD_set_ne _ _ _ _ _ hne]
            exact hsrc u0 j hj1 hlt
          · rw [hu0_eq, getD_set_self _ _ _ _ (by rw [hal]; exact hp_lt_m)]
            exact ⟨he_lt, rfl⟩
        · have hne_u : endpt.getD e 0 ≠ u.val := by rw [hu0_eq]; exact fun h => hu (Fin.ext h.symm)
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_u, ← List.getD_eq_getElem?_getD] at hj2
          have hj_lt_end : j < off.getD (u.val + 1) 0 := by
            have hc_le : cur.getD u.val 0 ≤ off.getD (u.val + 1) 0 := by
              rw [hcur u, (hpre_u u).2, hdeg.2 u]
              have : (Finset.univ.filter fun e' : Fin m => e'.val < e ∧ endpoint e' = u) ⊆
                  (Finset.univ.filter fun e' : Fin m => endpoint e' = u) := fun e' he' => by
                simp only [Finset.mem_filter] at he' ⊢; exact ⟨he'.1, he'.2.2⟩
              have := Finset.card_le_card this; omega
            omega
          have hne_j : cur.getD (endpt.getD e 0) 0 ≠ j := by
            rw [hu0_eq]; rcases hoff_disj u u0 hu with hd | hd <;> omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_j, ← List.getD_eq_getElem?_getD]
          exact hsrc u j hj1 hj2
      · intro e' he'
        rcases Nat.lt_succ_iff_lt_or_eq.mp he' with hlt | heq
        · obtain ⟨j, hj1, hj2, hj3⟩ := hsurj e' hlt
          refine ⟨j, hj1, ?_, ?_⟩
          · by_cases hu : endpoint e' = u0
            · rw [hu, hu0_eq, List.getD_eq_getElem?_getD,
                List.getElem?_set_self (by rw [hcl]; exact u0.isLt), Option.getD_some]
              rw [hu] at hj2; omega
            · have hne : endpt.getD e 0 ≠ (endpoint e').val := by
                rw [hu0_eq]; exact fun h => hu (Fin.ext h.symm)
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
              exact hj2
          · have hne_j : cur.getD (endpt.getD e 0) 0 ≠ j := by
              rw [hu0_eq]
              by_cases hu : endpoint e' = u0
              · rw [hu] at hj2; omega
              · have hc_le : cur.getD (endpoint e').val 0 ≤ off.getD ((endpoint e').val + 1) 0 := by
                  rw [hcur (endpoint e'), (hpre_u (endpoint e')).2, hdeg.2 (endpoint e')]
                  have : (Finset.univ.filter fun e'' : Fin m => e''.val < e ∧ endpoint e'' = endpoint e') ⊆
                      (Finset.univ.filter fun e'' : Fin m => endpoint e'' = endpoint e') := fun e'' h => by
                    simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩
                  have := Finset.card_le_card this; omega
                rcases hoff_disj (endpoint e') u0 hu with hd | hd <;> omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_j, ← List.getD_eq_getElem?_getD,
              hj3]
        · have he'_eq : e' = ⟨e, he_lt⟩ := Fin.ext heq
          subst he'_eq
          refine ⟨cur.getD u0.val 0, hp_ge_off, ?_, ?_⟩
          · change cur.getD u0.val 0 < (cur.set (endpt.getD e 0) (cur.getD (endpt.getD e 0) 0 + 1)).getD u0.val 0
            rw [hu0_eq, getD_set_self _ _ _ _ (by rw [hcl]; exact u0.isLt)]; omega
          · rw [hu0_eq, getD_set_self _ _ _ _ (by rw [hal]; exact hp_lt_m)]
  have hfill := hfill_inv m 0 cur0 (List.replicate m 0) (by omega) hpre_len2 List.length_replicate
    (fun u => by
      simp only [Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty, Nat.add_zero]
      exact (hpre_u u).1.symm)
    (fun u j hj1 hj2 => by rw [← (hpre_u u).1] at hj2; omega)
    (fun _ h => by omega)
  change CSRSpec endpoint off
    (Countdown.run fcsrFillFlag fcsrFillStep m ((m, 0), (endpt, cur0, List.replicate m 0))).2.2.2
  refine ⟨hpre_len1, hfill.1, hpre_0, hpre_n, hoff_mono, fun u => ?_, ?_, hfill.2.1, hfill.2.2⟩
  · have := (hpre_u u).2; rw [hdeg.2 u] at this; omega
  · intro j hj
    have hcov : ∃ u : Fin n, off.getD u.val 0 ≤ j ∧ j < off.getD (u.val + 1) 0 := by
      have hwalk : ∀ k ≤ n, j < off.getD k 0 →
          ∃ u : Fin n, u.val < k ∧ off.getD u.val 0 ≤ j ∧ j < off.getD (u.val + 1) 0 := by
        intro k
        induction k with
        | zero => intro _ hlt; rw [hpre_0] at hlt; omega
        | succ k ih =>
          intro hk hlt
          by_cases hle : off.getD k 0 ≤ j
          · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hle, hlt⟩
          · obtain ⟨u, hu, h1, h2⟩ := ih (by omega) (by omega)
            exact ⟨u, Nat.lt_succ_of_lt hu, h1, h2⟩
      obtain ⟨u, _, h1, h2⟩ := hwalk n le_rfl (by rw [hpre_n]; exact hj)
      exact ⟨u, h1, h2⟩
    obtain ⟨u, hj1, hj2⟩ := hcov
    exact (hfill.2.1 u j hj1 hj2).1

/-! ## 3. `O(n + m + 1)` Multi-Source Intra-SCC BFS (`multiIntraBFS`, `multiIntraBFSRegion`) -/

/-- Seeding loop state: `((rem, c), (roots, vis, q))`. -/
private abbrev BfsSeedState := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private def bfsSeedRem (s : BfsSeedState) : ℕ := s.1.1
private def bfsSeedFlag (_ : BfsSeedState) : ℕ := 0

private def bfsSeedStep (s : BfsSeedState) : BfsSeedState :=
  let rem := s.1.1
  let c := s.1.2
  let roots := s.2.1
  let vis := s.2.2.1
  let q := s.2.2.2
  let r := roots.getD c 0
  ((rem - 1, c + 1), (roots, vis.set r 1, q.set c r))

private noncomputable def bfsSeedStepRegion : VerifiedRegion bfsSeedStep :=
  verified_action(bfsSeedStep)

private noncomputable def bfsSeedProbe : CheckedProbe (Countdown.more bfsSeedRem bfsSeedFlag) :=
  compile_checked_probe(Countdown.more bfsSeedRem bfsSeedFlag)

private def bfsSeedBound :
    IterationBound (Kernel.call bfsSeedStep bfsSeedStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2.1 ∧ SizeOK (m + k) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21,
      h221.widen (by omega), h222.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hc, hrt, Hvis, hq⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem
    have hcv := SizeOK.nat_iff.mp hc
    have hrtv := sizeOK_getD_lt hrt hm s.1.2
    unfold bfsSeedStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hrt,
      SizeOK.rowSet (Hvis.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
      SizeOK.rowSet (hq.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hc, hrt, Hvis, hq⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), hc.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨hrt.widen (by omega),
        SizeOK.pair_iff.mpr ⟨Hvis.widen (by omega), hq.widen (by omega)⟩⟩⟩

private instance : Growth bfsSeedRem := by unfold bfsSeedRem; infer_instance

private noncomputable def bfsSeedLoopRegion :
    VerifiedRegion (Countdown.output bfsSeedRem bfsSeedFlag bfsSeedStep) :=
  VerifiedRegion.countdown bfsSeedRem bfsSeedFlag bfsSeedStep bfsSeedStepRegion bfsSeedProbe
    (fun _ _ => rfl) bfsSeedBound

private theorem bfsSeedLoopRegion_cost (s : BfsSeedState) :
    bfsSeedLoopRegion.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one bfsSeedFlag bfsSeedStep s.1.1 s

/-- Multi-source intra-SCC BFS state:
`((rem, qHead, qTail, curEdge), (off, adj, otherEnd, intraMask, vis, q, par))`. -/
private abbrev MultiBfsState :=
  (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def mbfsRem (s : MultiBfsState) : ℕ := s.1.1
private def mbfsFlag (s : MultiBfsState) : ℕ := if s.1.2.1 < s.1.2.2.1 then 0 else 1

private def mbfsStep (s : MultiBfsState) : MultiBfsState :=
  let rem := s.1.1
  let qHead := s.1.2.1
  let qTail := s.1.2.2.1
  let curEdge := s.1.2.2.2
  let off := s.2.1
  let adj := s.2.2.1
  let otherEnd := s.2.2.2.1
  let intra := s.2.2.2.2.1
  let vis := s.2.2.2.2.2.1
  let q := s.2.2.2.2.2.2.1
  let par := s.2.2.2.2.2.2.2
  let u := q.getD qHead 0
  let pEnd := off.getD (u + 1) 0
  if curEdge < pEnd then
    let e := adj.getD curEdge 0
    if intra.getD e 0 = 1 then
      let w := otherEnd.getD e 0
      if vis.getD w 0 = 0 then
        ((rem - 1, qHead, qTail + 1, curEdge + 1),
         (off, adj, otherEnd, intra, vis.set w 1, q.set qTail w, par.set w e))
      else
        ((rem - 1, qHead, qTail, curEdge + 1),
         (off, adj, otherEnd, intra, vis, q, par))
    else
      ((rem - 1, qHead, qTail, curEdge + 1),
       (off, adj, otherEnd, intra, vis, q, par))
  else
    let qHead' := qHead + 1
    let curEdge' := if qHead' < qTail then off.getD (q.getD qHead' 0) 0 else 0
    ((rem - 1, qHead', qTail, curEdge'),
     (off, adj, otherEnd, intra, vis, q, par))

private noncomputable def mbfsStepRegion : VerifiedRegion mbfsStep :=
  verified_action(mbfsStep)

private noncomputable def mbfsProbe : CheckedProbe (Countdown.more mbfsRem mbfsFlag) :=
  compile_checked_probe(Countdown.more mbfsRem mbfsFlag)

private def mbfsBound :
    IterationBound (Kernel.call mbfsStep mbfsStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK (m + k) s.1.2.2.1 ∧ SizeOK (m + k) s.1.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    obtain ⟨h222221, h222222⟩ := SizeOK.pair_iff.mp h22222
    obtain ⟨h2222221, h2222222⟩ := SizeOK.pair_iff.mp h222222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h1222.widen (by omega), h21, h221, h2221, h22221,
      h222221.widen (by omega), h2222221.widen (by omega), h2222222.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hqh, hqt, hce, hoff, hadj, hoth, hint, Hvis, hq, hpar⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem
    have hqhv := SizeOK.nat_iff.mp hqh
    have hqtv := SizeOK.nat_iff.mp hqt
    have hcev := SizeOK.nat_iff.mp hce
    unfold mbfsStep; dsimp only
    split_ifs <;> dsimp only
    · have hwv := sizeOK_getD_lt hoth hm (s.2.2.1.getD s.1.2.2.2 0)
      have hev := sizeOK_getD_lt hadj hm s.1.2.2.2
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hqh.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hoff, hadj, hoth, hint,
        SizeOK.rowSet (Hvis.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hq.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hpar.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hqh.widen (by omega),
        hqt.widen (by omega), SizeOK.nat_iff.mpr (by omega),
        hoff, hadj, hoth, hint, Hvis.widen (by omega), hq.widen (by omega), hpar.widen (by omega)⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hqh.widen (by omega),
        hqt.widen (by omega), SizeOK.nat_iff.mpr (by omega),
        hoff, hadj, hoth, hint, Hvis.widen (by omega), hq.widen (by omega), hpar.widen (by omega)⟩
    · have := sizeOK_getD_lt hoff hm (s.2.2.2.2.2.2.1.getD (s.1.2.1 + 1) 0)
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hqt.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), hoff, hadj, hoth, hint,
        Hvis.widen (by omega), hq.widen (by omega), hpar.widen (by omega)⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hqt.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), hoff, hadj, hoth, hint,
        Hvis.widen (by omega), hq.widen (by omega), hpar.widen (by omega)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hqh, hqt, hce, hoff, hadj, hoth, hint, Hvis, hq, hpar⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hqh.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hqt.widen (by omega), hce.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hoff.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hadj.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hoth.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hint.widen (by omega),
           SizeOK.pair_iff.mpr ⟨Hvis.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hq.widen (by omega), hpar.widen (by omega)⟩⟩⟩⟩⟩⟩⟩

private instance : Growth mbfsRem := by unfold mbfsRem; infer_instance

private noncomputable def mbfsLoopRegion :
    VerifiedRegion (Countdown.output mbfsRem mbfsFlag mbfsStep) :=
  VerifiedRegion.countdown mbfsRem mbfsFlag mbfsStep mbfsStepRegion mbfsProbe
    (fun s _ => by unfold mbfsRem mbfsStep; dsimp only; split_ifs <;> rfl) mbfsBound

private theorem mbfsLoopRegion_cost (s : MultiBfsState) :
    mbfsLoopRegion.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one mbfsFlag mbfsStep s.1.1 s

/-- Input to `multiIntraBFS`:
`((n, m, numRoots), (off, adj, otherEnd, intraMask, roots))`. -/
abbrev MultiBfsIn := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

/-- Output of `multiIntraBFS`: `(qTail, (vis, q, par))`. -/
abbrev MultiBfsOut := ℕ × (List ℕ × List ℕ × List ℕ)

/-- Multi-source BFS on CSR `(off, adj, otherEnd)` restricted to `intraMask[e] = 1`,
seeded with `roots[0..numRoots)`. -/
def multiIntraBFS (x : MultiBfsIn) : MultiBfsOut :=
  let n := x.1.1
  let m := x.1.2.1
  let rCnt := x.1.2.2
  let off := x.2.1
  let adj := x.2.2.1
  let oth := x.2.2.2.1
  let intra := x.2.2.2.2.1
  let roots := x.2.2.2.2.2
  let seeded := Countdown.output bfsSeedRem bfsSeedFlag bfsSeedStep
    ((rCnt, 0), (roots, List.replicate n 0, List.replicate n 0))
  let vis0 := seeded.2.2.1
  let q0 := seeded.2.2.2
  let cur0 := if 0 < rCnt then off.getD (q0.getD 0 0) 0 else 0
  let res := Countdown.output mbfsRem mbfsFlag mbfsStep
    ((n + m, 0, rCnt, cur0), (off, adj, oth, intra, vis0, q0, List.replicate n 0))
  (res.1.2.2.1, (res.2.2.2.2.2.1, res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2))

/-- Compiled `O(n + m + 1)` region computing `multiIntraBFS`. -/
noncomputable def multiIntraBFSRegion : VerifiedRegion multiIntraBFS :=
  (((((((((verified_moving_action (fun x : MultiBfsIn => (x.1.1, x)))
      |>.thenDo (zerosRegion.first MultiBfsIn))
      |>.thenDo (verified_moving_action (fun z : List ℕ × MultiBfsIn => (z.2.1.1, (z.1, z.2)))))
      |>.thenDo (zerosRegion.first (List ℕ × MultiBfsIn)))
      |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × MultiBfsIn) =>
        ((((z.2.2.1.2.2, 0), (z.2.2.2.2.2.2.2, z.2.1, z.1)) : BfsSeedState),
          (z.2.2.1, (z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1))))))
      |>.thenDo (bfsSeedLoopRegion.first
        ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ))))
      |>.thenDo (verified_moving_action
        (fun z : BfsSeedState × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)) =>
          (z.2.1.1, (z.1.2.2.1, z.1.2.2.2, z.2)))))
      |>.thenDo (zerosRegion.first
        (List ℕ × List ℕ × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)))))
      |>.thenDo (verified_moving_action
        (fun z : List ℕ × (List ℕ × List ℕ × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ))) =>
          let n := z.2.2.2.1.1
          let m := z.2.2.2.1.2.1
          let rCnt := z.2.2.2.1.2.2
          let off := z.2.2.2.2.1
          let q0 := z.2.2.1
          let cur0 := if 0 < rCnt then off.getD (q0.getD 0 0) 0 else 0
          (((n + m, 0, rCnt, cur0),
            (off, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2,
              z.2.1, q0, z.1)) : MultiBfsState)))
      |>.thenDo mbfsLoopRegion
      |>.thenDo (verified_moving_action (fun res : MultiBfsState =>
        (res.1.2.2.1, (res.2.2.2.2.2.1, res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2))))).congr
    (fun _ => rfl)

theorem multiIntraBFSRegion_cost (x : MultiBfsIn) :
    multiIntraBFSRegion.plan.cost x ≤ 25 * x.1.1 + 5 * x.1.2.1 + 3 * x.1.2.2 + 35 := by
  dsimp only [multiIntraBFSRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  set seeded := Countdown.output bfsSeedRem bfsSeedFlag bfsSeedStep
    ((x.1.2.2, 0), (x.2.2.2.2.2, List.replicate x.1.1 0, List.replicate x.1.1 0))
  have h1 := bfsSeedLoopRegion_cost
    ((x.1.2.2, 0), (x.2.2.2.2.2, List.replicate x.1.1 0, List.replicate x.1.1 0))
  have h2 := mbfsLoopRegion_cost
    ((x.1.1 + x.1.2.1, 0, x.1.2.2,
      if 0 < x.1.2.2 then x.2.1.getD (seeded.2.2.2.getD 0 0) 0 else 0),
     (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, seeded.2.2.1, seeded.2.2.2, List.replicate x.1.1 0))
  dsimp only [seeded] at h1 h2 ⊢
  omega

/-- Specification of `multiIntraBFS`. -/
structure MultiIntraBFSSpec {n m : ℕ} (nearEnd otherEnd : Fin m → Fin n)
    (intraMask : List ℕ) (rCnt : ℕ) (roots : List ℕ) (out : MultiBfsOut) : Prop where
  qTail_ge : rCnt ≤ out.1
  qTail_le : out.1 ≤ n
  vis_len : out.2.1.length = n
  q_len : out.2.2.1.length = n
  par_len : out.2.2.2.length = n
  roots_in_q : ∀ c < rCnt, out.2.2.1.getD c 0 = roots.getD c 0
  roots_vis : ∀ c < rCnt, out.2.1.getD (roots.getD c 0) 0 = 1
  queue_lt : ∀ j < out.1, out.2.2.1.getD j 0 < n
  queue_inj : ∀ j1 j2, j1 < out.1 → j2 < out.1 →
    out.2.2.1.getD j1 0 = out.2.2.1.getD j2 0 → j1 = j2
  vis_of_queue : ∀ j < out.1, out.2.1.getD (out.2.2.1.getD j 0) 0 = 1
  vis_in_queue : ∀ v : Fin n, out.2.1.getD v.val 0 = 1 →
    ∃ j < out.1, out.2.2.1.getD j 0 = v.val
  closed : ∀ e : Fin m, intraMask.getD e.val 0 = 1 →
    out.2.1.getD (nearEnd e).val 0 = 1 → out.2.1.getD (otherEnd e).val 0 = 1
  parent_tree : ∀ j, rCnt ≤ j → j < out.1 →
    let v := out.2.2.1.getD j 0
    let pe := out.2.2.2.getD v 0
    ∃ (he : pe < m),
      intraMask.getD pe 0 = 1 ∧
      (otherEnd ⟨pe, he⟩).val = v ∧
      ∃ j' < j, (nearEnd ⟨pe, he⟩).val = out.2.2.1.getD j' 0

theorem multiIntraBFS_spec {n m rCnt : ℕ}
    (nearEnd otherEnd : Fin m → Fin n)
    (off adj otherList intraMask roots : List ℕ)
    (hcsr : CSRSpec nearEnd off adj)
    (hoth : ∀ e : Fin m, otherList.getD e.val 0 = (otherEnd e).val)
    (hr_le : rCnt ≤ n)
    (hr_lt : ∀ c < rCnt, roots.getD c 0 < n)
    (hr_inj : ∀ c1 c2, c1 < rCnt → c2 < rCnt → roots.getD c1 0 = roots.getD c2 0 → c1 = c2) :
    MultiIntraBFSSpec nearEnd otherEnd intraMask rCnt roots
      (multiIntraBFS ((n, m, rCnt), (off, adj, otherList, intraMask, roots))) := by
  -- Step 1: Seeding loop invariant
  have hseed_inv : ∀ (rem c : ℕ) (vis q : List ℕ),
      c + rem = rCnt → vis.length = n → q.length = n →
      (∀ i < c, q.getD i 0 = roots.getD i 0) →
      (∀ v : Fin n, vis.getD v.val 0 = 1 ↔ ∃ i < c, roots.getD i 0 = v.val) →
      (∀ v : Fin n, vis.getD v.val 0 = 0 ∨ vis.getD v.val 0 = 1) →
      let fin := Countdown.run bfsSeedFlag bfsSeedStep rem ((rem, c), (roots, vis, q))
      fin.2.2.1.length = n ∧ fin.2.2.2.length = n ∧
      (∀ i < rCnt, fin.2.2.2.getD i 0 = roots.getD i 0) ∧
      (∀ v : Fin n, fin.2.2.1.getD v.val 0 = 1 ↔ ∃ i < rCnt, roots.getD i 0 = v.val) ∧
      (∀ v : Fin n, fin.2.2.1.getD v.val 0 = 0 ∨ fin.2.2.1.getD v.val 0 = 1) := by
    intro rem
    induction rem with
    | zero =>
      intro c vis q hsum hv hq hqi Hvis h01
      have hc : c = rCnt := by omega
      subst hc; exact ⟨hv, hq, hqi, Hvis, h01⟩
    | succ rem ih =>
      intro c vis q hsum hv hq hqi Hvis h01
      simp only [Countdown.run, bfsSeedFlag, if_true]
      unfold bfsSeedStep; dsimp only
      have hc_lt : c < rCnt := by omega
      have hrc_lt : roots.getD c 0 < n := hr_lt c hc_lt
      refine ih (c + 1) _ _ (by omega) (by simp [hv]) (by simp [hq]) ?_ ?_ ?_
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
            ← List.getD_eq_getElem?_getD]; exact hqi i hlt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hq]; omega),
            Option.getD_some]
      · intro v
        by_cases heq : roots.getD c 0 = v.val
        · rw [← heq, getD_set_self _ _ _ _ (by rw [hv]; exact hrc_lt)]
          exact ⟨fun _ => ⟨c, Nat.lt_succ_self c, rfl⟩, fun _ => rfl⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne heq, ← List.getD_eq_getElem?_getD,
            Hvis v]
          constructor
          · rintro ⟨i, hi, hri⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hri⟩
          · rintro ⟨i, hi, hri⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact ⟨i, hlt, hri⟩
            · exact absurd hri heq
      · intro v
        by_cases heq : roots.getD c 0 = v.val
        · rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hv]; exact hrc_lt),
            Option.getD_some]; right; rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne heq, ← List.getD_eq_getElem?_getD]
          exact h01 v
  have hseed := hseed_inv rCnt 0 (List.replicate n 0) (List.replicate n 0)
    (by omega) List.length_replicate List.length_replicate
    (fun _ h => by omega)
    (fun v => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt),
        List.getElem_replicate]; simp)
    (fun v => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt),
        List.getElem_replicate]; left; rfl)
  -- Helper: CSR degree sum over `q[0..qh)` is `≤ m`
  have hdeg_sum_le : ∀ (q : List ℕ) (qh : ℕ),
      (∀ j < qh, q.getD j 0 < n) →
      (∀ j1 j2, j1 < qh → j2 < qh → q.getD j1 0 = q.getD j2 0 → j1 = j2) →
      ((List.range qh).map fun j =>
        off.getD (q.getD j 0 + 1) 0 - off.getD (q.getD j 0) 0).sum ≤ m := by
    intro q qh hqlt hqinj
    have hsum_fin : ∀ (k : ℕ) (f : ℕ → ℕ),
        ((List.range k).map f).sum = ∑ j : Fin k, f j.val := by
      intro k f
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Fin.sum_univ_castSucc]
        rfl
    rw [hsum_fin qh (fun j => off.getD (q.getD j 0 + 1) 0 - off.getD (q.getD j 0) 0)]
    let S : Finset (Fin n) := Finset.univ.image fun j : Fin qh => ⟨q.getD j.val 0, hqlt j.val j.isLt⟩
    have hinj_f : Function.Injective (fun j : Fin qh => (⟨q.getD j.val 0, hqlt j.val j.isLt⟩ : Fin n)) :=
      fun a b h => Fin.ext (hqinj a.val b.val a.isLt b.isLt (congrArg Fin.val h))
    have h1 : ∑ j : Fin qh, (off.getD (q.getD j.val 0 + 1) 0 - off.getD (q.getD j.val 0) 0) =
        ∑ u ∈ S, (off.getD (u.val + 1) 0 - off.getD u.val 0) := by
      rw [Finset.sum_image (fun a _ b _ h => hinj_f h)]
    rw [h1]
    have h2 : ∑ u ∈ S, (off.getD (u.val + 1) 0 - off.getD u.val 0) ≤
        ∑ u : Fin n, (off.getD (u.val + 1) 0 - off.getD u.val 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    refine h2.trans ?_
    have h3 : ∑ u : Fin n, (off.getD (u.val + 1) 0 - off.getD u.val 0) =
        ∑ u : Fin n, (Finset.univ.filter fun e : Fin m => nearEnd e = u).card :=
      Finset.sum_congr rfl fun u _ => hcsr.off_deg u
    rw [h3, ← Finset.card_biUnion]
    · have : (Finset.univ.biUnion fun u : Fin n =>
          Finset.univ.filter fun e : Fin m => nearEnd e = u) ⊆ Finset.univ := Finset.subset_univ _
      exact (Finset.card_le_card this).trans (by simp)
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  -- Step 2: Main BFS loop invariant
  have hinv : ∀ (rem qh qt ce : ℕ) (vis q par : List ℕ),
      vis.length = n → q.length = n → par.length = n →
      rCnt ≤ qt → qt ≤ n → qh ≤ qt →
      (∀ c < rCnt, q.getD c 0 = roots.getD c 0) →
      (∀ j < qt, q.getD j 0 < n) →
      (∀ j1 j2, j1 < qt → j2 < qt → q.getD j1 0 = q.getD j2 0 → j1 = j2) →
      (∀ v : Fin n, vis.getD v.val 0 = 0 ∨ vis.getD v.val 0 = 1) →
      (∀ v : Fin n, vis.getD v.val 0 = 1 ↔ ∃ j < qt, q.getD j 0 = v.val) →
      (qh < qt →
        off.getD (q.getD qh 0) 0 ≤ ce ∧ ce ≤ off.getD (q.getD qh 0 + 1) 0) →
      (∀ j < qh, ∀ p, off.getD (q.getD j 0) 0 ≤ p → p < off.getD (q.getD j 0 + 1) 0 →
        intraMask.getD (adj.getD p 0) 0 = 1 →
        vis.getD (otherList.getD (adj.getD p 0) 0) 0 = 1) →
      (qh < qt → ∀ p, off.getD (q.getD qh 0) 0 ≤ p → p < ce →
        intraMask.getD (adj.getD p 0) 0 = 1 →
        vis.getD (otherList.getD (adj.getD p 0) 0) 0 = 1) →
      (∀ j, rCnt ≤ j → j < qt →
        let v := q.getD j 0
        let pe := par.getD v 0
        ∃ (he : pe < m),
          intraMask.getD pe 0 = 1 ∧
          (otherEnd ⟨pe, he⟩).val = v ∧
          ∃ j' < j, (nearEnd ⟨pe, he⟩).val = q.getD j' 0) →
      let doneEdges := ((List.range qh).map fun j =>
        off.getD (q.getD j 0 + 1) 0 - off.getD (q.getD j 0) 0).sum +
        (if qh < qt then ce - off.getD (q.getD qh 0) 0 else 0)
      n + m ≤ qh + doneEdges + rem →
      let fin := Countdown.run mbfsFlag mbfsStep rem
        ((rem, qh, qt, ce), (off, adj, otherList, intraMask, vis, q, par))
      MultiIntraBFSSpec nearEnd otherEnd intraMask rCnt roots
        (fin.1.2.2.1, (fin.2.2.2.2.2.1, fin.2.2.2.2.2.2.1, fin.2.2.2.2.2.2.2)) := by
    intro rem
    induction rem with
    | zero =>
      intro qh qt ce vis q par hv hq hp hrq hqn hqht hroots hqlt hqinj h01 Hvis
        hce hclosed_done hclosed_cur hpar doneEdges hpot
      have hdone_le : doneEdges ≤ m := by
        dsimp only [doneEdges]
        by_cases hlt : qh < qt
        · rw [if_pos hlt]
          have h1 := hdeg_sum_le q (qh + 1) (fun j hj => hqlt j (by omega))
            (fun j1 j2 h1 h2 => hqinj j1 j2 (by omega) (by omega))
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton] at h1
          have hce_b := hce hlt
          omega
        · rw [if_neg hlt, Nat.add_zero]
          exact hdeg_sum_le q qh (fun j hj => hqlt j (by omega))
            (fun j1 j2 h1 h2 => hqinj j1 j2 (by omega) (by omega))
      have hqh_eq : qh = qt := by omega
      subst hqh_eq
      refine ⟨hrq, hqn, hv, hq, hp, hroots, ?_, hqlt, hqinj,
        fun j hj => (Hvis ⟨q.getD j 0, hqlt j hj⟩).mpr ⟨j, hj, rfl⟩,
        fun v hv1 => (Hvis v).mp hv1, ?_, hpar⟩
      · intro c hc
        rw [← hroots c hc]
        exact (Hvis ⟨q.getD c 0, hqlt c (lt_of_lt_of_le hc hrq)⟩).mpr
          ⟨c, lt_of_lt_of_le hc hrq, rfl⟩
      · intro e hint hu_vis
        obtain ⟨j, hj, hqj⟩ := (Hvis (nearEnd e)).mp hu_vis
        obtain ⟨p, hp1, hp2, hpe⟩ := hcsr.adj_surj e
        rw [← hqj] at hp1 hp2
        have h := hclosed_done j hj p hp1 hp2 (by rw [hpe]; exact hint)
        rw [hpe, hoth e] at h; exact h
    | succ rem ih =>
      intro qh qt ce vis q par hv hq hp hrq hqn hqht hroots hqlt hqinj h01 Hvis
        hce hclosed_done hclosed_cur hpar doneEdges hpot
      simp only [Countdown.run, mbfsFlag]
      by_cases hlt : qh < qt
      · simp only [if_pos hlt]
        unfold mbfsStep; dsimp only
        have hu_lt : q.getD qh 0 < n := hqlt qh hlt
        set u : Fin n := ⟨q.getD qh 0, hu_lt⟩
        have hu_val : u.val = q.getD qh 0 := rfl
        have hce_b := hce hlt
        by_cases hcp : ce < off.getD (u.val + 1) 0
        · rw [if_pos hcp]
          have hcp' : ce < off.getD (q.getD qh 0 + 1) 0 := by rw [← hu_val]; exact hcp
          have hadj_src := hcsr.adj_src u ce hce_b.1 hcp
          obtain ⟨he_lt, he_near⟩ := hadj_src
          set e : Fin m := ⟨adj.getD ce 0, he_lt⟩
          by_cases hint : intraMask.getD e.val 0 = 1
          · rw [if_pos hint]
            set w : Fin n := otherEnd e
            have hw_eq : otherList.getD e.val 0 = w.val := hoth e
            by_cases hvw : vis.getD w.val 0 = 0
            · have hvw' : vis.getD (otherList.getD e.val 0) 0 = 0 := by rw [hw_eq]; exact hvw
              rw [if_pos hvw']
              have hqt_lt_n : qt < n := by
                by_contra hge
                have hqt_eq : qt = n := by omega
                have hsurj : Function.Surjective
                    (fun j : Fin n => (⟨q.getD j.val 0, hqlt j.val (by omega)⟩ : Fin n)) :=
                  Finite.injective_iff_surjective.mp
                    (fun a b h => Fin.ext (hqinj a.val b.val (by omega) (by omega) (congrArg Fin.val h)))
                obtain ⟨j, hj⟩ := hsurj w
                have hv1 : vis.getD w.val 0 = 1 :=
                  (Hvis w).mpr ⟨j.val, by omega, congrArg Fin.val hj⟩
                omega
              have hw_not_in : ∀ j < qt, q.getD j 0 ≠ w.val := fun j hj hEq => by
                have := (Hvis w).mpr ⟨j, hj, hEq⟩; omega
              have hq_set : ∀ j < qt, (q.set qt (otherList.getD e.val 0)).getD j 0 = q.getD j 0 := by
                intro j hj
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                  ← List.getD_eq_getElem?_getD]
              refine ih qh (qt + 1) (ce + 1) _ _ _ (by rw [List.length_set, hv])
                (by rw [List.length_set, hq]) (by rw [List.length_set, hp])
                (by omega) (by omega) (by omega)
                (fun c hc => by rw [hq_set c (lt_of_lt_of_le hc hrq), hroots c hc])
                (fun j hj => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
                  · rw [hq_set j hj']; exact hqlt j hj'
                  · rw [getD_set_self _ _ _ _ (by rw [hq]; exact hqt_lt_n), hw_eq]; exact w.isLt)
                (fun j1 j2 h1 h2 hEq => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1' | rfl
                  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | rfl
                    · rw [hq_set j1 h1', hq_set j2 h2'] at hEq; exact hqinj j1 j2 h1' h2' hEq
                    · rw [hq_set j1 h1', getD_set_self _ _ _ _ (by rw [hq]; exact hqt_lt_n),
                        hw_eq] at hEq
                      exact absurd hEq (hw_not_in j1 h1')
                  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | rfl
                    · rw [hq_set j2 h2', getD_set_self _ _ _ _ (by rw [hq]; exact hqt_lt_n),
                        hw_eq] at hEq
                      exact absurd hEq.symm (hw_not_in j2 h2')
                    · rfl)
                (fun v => by
                  by_cases heqv : otherList.getD e.val 0 = v.val
                  · rw [← heqv, getD_set_self _ _ _ _ (by rw [hv, hw_eq]; exact w.isLt)]
                    right; rfl
                  · rw [getD_set_ne _ _ _ _ _ heqv]; exact h01 v)
                (fun v => by
                  by_cases heqv : v = w
                  · subst heqv
                    rw [← hw_eq, getD_set_self _ _ _ _ (by rw [hv, hw_eq]; exact w.isLt)]
                    exact ⟨fun _ => ⟨qt, Nat.lt_succ_self qt, by
                      rw [getD_set_self _ _ _ _ (by rw [hq]; exact hqt_lt_n)]⟩, fun _ => rfl⟩
                  · have hne : otherList.getD e.val 0 ≠ v.val := by
                      rw [hw_eq]; exact fun h => heqv (Fin.ext h.symm)
                    rw [getD_set_ne _ _ _ _ _ hne, Hvis v]
                    constructor
                    · rintro ⟨j, hj, hqj⟩
                      exact ⟨j, Nat.lt_succ_of_lt hj, by rw [hq_set j hj]; exact hqj⟩
                    · rintro ⟨j, hj, hqj⟩
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
                      · exact ⟨j, hj', by rw [← hq_set j hj']; exact hqj⟩
                      · rw [getD_set_self _ _ _ _ (by rw [hq]; exact hqt_lt_n)] at hqj
                        exact absurd hqj hne)
                (fun _ => by rw [hq_set qh hlt]; exact ⟨by omega, by omega⟩)
                (fun j hj p hp1 hp2 hpint => by
                  rw [hq_set j (lt_trans hj hlt)] at hp1 hp2
                  have h := hclosed_done j hj p hp1 hp2 hpint
                  by_cases heqv : otherList.getD e.val 0 = otherList.getD (adj.getD p 0) 0
                  · rw [← heqv, getD_set_self _ _ _ _ (by rw [hv, hw_eq]; exact w.isLt)]
                  · rw [getD_set_ne _ _ _ _ _ heqv]; exact h)
                (fun _ p hp1 hp2 hpint => by
                  rw [hq_set qh hlt] at hp1
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with hp2' | rfl
                  · have h := hclosed_cur hlt p hp1 hp2' hpint
                    by_cases heqv : otherList.getD e.val 0 = otherList.getD (adj.getD p 0) 0
                    · rw [← heqv, getD_set_self _ _ _ _ (by rw [hv, hw_eq]; exact w.isLt)]
                    · rw [getD_set_ne _ _ _ _ _ heqv]; exact h
                  · rw [getD_set_self _ _ _ _ (by rw [hv, hw_eq]; exact w.isLt)])
                (fun j hj1 hj2 => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj' | hjeq
                  · have hqv : (q.set qt (otherList.getD e.val 0)).getD j 0 = q.getD j 0 :=
                      hq_set j hj'
                    have hne : otherList.getD e.val 0 ≠ q.getD j 0 := by
                      rw [hw_eq]; exact (hw_not_in j hj').symm
                    dsimp only
                    rw [hqv, getD_set_ne _ _ _ _ _ hne]
                    obtain ⟨he', hi', ho', j', hj'lt, hne'⟩ := hpar j hj1 hj'
                    exact ⟨he', hi', ho', j', hj'lt, by rw [hq_set j' (lt_trans hj'lt hj')]; exact hne'⟩
                  · dsimp only
                    rw [hjeq]
                    have hqv : (q.set qt (otherList.getD e.val 0)).getD qt 0 = w.val := by
                      rw [getD_set_self _ _ _ _ (by rw [hq]; exact hqt_lt_n), hw_eq]
                    rw [hqv, ← hw_eq, getD_set_self _ _ _ _ (by rw [hp, hw_eq]; exact w.isLt)]
                    exact ⟨he_lt, hint, hw_eq.symm, qh, hlt, by
                      rw [hq_set qh hlt]; exact congrArg Fin.val he_near⟩)
                (by
                  dsimp only [doneEdges] at hpot ⊢
                  rw [if_pos hlt] at hpot
                  rw [if_pos (Nat.lt_succ_of_lt hlt), hq_set qh hlt]
                  have hmap : ((List.range qh).map fun j =>
                      off.getD ((q.set qt (otherList.getD e.val 0)).getD j 0 + 1) 0 -
                      off.getD ((q.set qt (otherList.getD e.val 0)).getD j 0) 0) =
                      ((List.range qh).map fun j =>
                        off.getD (q.getD j 0 + 1) 0 - off.getD (q.getD j 0) 0) :=
                    List.map_congr_left fun j hj => by
                      have hj' : j < qh := List.mem_range.mp hj
                      rw [hq_set j (lt_trans hj' hlt)]
                  rw [hmap]; omega)
            · -- Already visited: advance `curEdge`
              have hvw' : ¬ vis.getD (otherList.getD e.val 0) 0 = 0 := by rw [hw_eq]; exact hvw
              rw [if_neg hvw']
              have hvw1 : vis.getD w.val 0 = 1 := by rcases h01 w with h | h <;> omega
              refine ih qh qt (ce + 1) vis q par hv hq hp hrq hqn hqht hroots hqlt hqinj h01 Hvis
                (fun _ => ⟨by omega, by omega⟩) hclosed_done
                (fun _ p hp1 hp2 hpint => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with hp2' | rfl
                  · exact hclosed_cur hlt p hp1 hp2' hpint
                  · rw [hw_eq]; exact hvw1)
                hpar (by dsimp only [doneEdges] at hpot ⊢; rw [if_pos hlt] at hpot ⊢; omega)
          · -- Not intra-SCC: advance `curEdge`
            rw [if_neg hint]
            refine ih qh qt (ce + 1) vis q par hv hq hp hrq hqn hqht hroots hqlt hqinj h01 Hvis
              (fun _ => ⟨by omega, by omega⟩) hclosed_done
              (fun _ p hp1 hp2 hpint => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with hp2' | rfl
                · exact hclosed_cur hlt p hp1 hp2' hpint
                · exact absurd hpint hint)
              hpar (by dsimp only [doneEdges] at hpot ⊢; rw [if_pos hlt] at hpot ⊢; omega)
        · -- Finished vertex `u`: advance `qHead`
          rw [if_neg hcp]
          have hcp' : ¬ ce < off.getD (q.getD qh 0 + 1) 0 := by rw [← hu_val]; exact hcp
          have hce_eq : ce = off.getD (q.getD qh 0 + 1) 0 := by omega
          refine ih (qh + 1) qt (if qh + 1 < qt then off.getD (q.getD (qh + 1) 0) 0 else 0)
            vis q par hv hq hp hrq hqn (by omega) hroots hqlt hqinj h01 Hvis
            (fun hlt' => by rw [if_pos hlt']; exact ⟨le_rfl, hcsr.off_mono ⟨q.getD (qh + 1) 0, hqlt _ hlt'⟩⟩)
            (fun j hj p hp1 hp2 hpint => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
              · exact hclosed_done j hj' p hp1 hp2 hpint
              · exact hclosed_cur hlt p hp1 (by rw [hce_eq]; exact hp2) hpint)
            (fun hlt' p hp1 hp2 _ => by rw [if_pos hlt'] at hp2; omega)
            hpar
            (by
              dsimp only [doneEdges] at hpot ⊢
              rw [if_pos hlt, hce_eq] at hpot
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              split_ifs with hlt'
              · rw [Nat.sub_self, Nat.add_zero]; omega
              · rw [Nat.add_zero]; omega)
      · -- `qHead = qTail`: done early!
        simp only [if_neg hlt]
        have hqh_eq : qh = qt := by omega
        subst hqh_eq
        refine ⟨hrq, hqn, hv, hq, hp, hroots, ?_, hqlt, hqinj,
          fun j hj => (Hvis ⟨q.getD j 0, hqlt j hj⟩).mpr ⟨j, hj, rfl⟩,
          fun v hv1 => (Hvis v).mp hv1, ?_, hpar⟩
        · intro c hc
          rw [← hroots c hc]
          exact (Hvis ⟨q.getD c 0, hqlt c (lt_of_lt_of_le hc hrq)⟩).mpr
            ⟨c, lt_of_lt_of_le hc hrq, rfl⟩
        · intro e hint hu_vis
          obtain ⟨j, hj, hqj⟩ := (Hvis (nearEnd e)).mp hu_vis
          obtain ⟨p, hp1, hp2, hpe⟩ := hcsr.adj_surj e
          rw [← hqj] at hp1 hp2
          have h := hclosed_done j hj p hp1 hp2 (by rw [hpe]; exact hint)
          rw [hpe, hoth e] at h; exact h
  -- Apply `hinv` to initial state after seeding
  unfold multiIntraBFS; dsimp only [Countdown.output, mbfsRem, bfsSeedRem]
  set seeded := Countdown.run bfsSeedFlag bfsSeedStep rCnt
    ((rCnt, 0), (roots, List.replicate n 0, List.replicate n 0))
  refine hinv (n + m) 0 rCnt (if 0 < rCnt then off.getD (seeded.2.2.2.getD 0 0) 0 else 0)
    seeded.2.2.1 seeded.2.2.2 (List.replicate n 0)
    hseed.1 hseed.2.1 List.length_replicate le_rfl hr_le (Nat.zero_le _)
    hseed.2.2.1
    (fun j hj => by rw [hseed.2.2.1 j hj]; exact hr_lt j hj)
    (fun j1 j2 h1 h2 hEq => by
      rw [hseed.2.2.1 j1 h1, hseed.2.2.1 j2 h2] at hEq; exact hr_inj j1 j2 h1 h2 hEq)
    hseed.2.2.2.2
    (fun v => by
      rw [hseed.2.2.2.1 v]
      constructor
      · rintro ⟨i, hi, hri⟩; exact ⟨i, hi, by rw [hseed.2.2.1 i hi]; exact hri⟩
      · rintro ⟨i, hi, hqi⟩; exact ⟨i, hi, by rw [← hseed.2.2.1 i hi]; exact hqi⟩)
    (fun h0 => by
      rw [if_pos h0]
      exact ⟨le_rfl, hcsr.off_mono ⟨seeded.2.2.2.getD 0 0, by rw [hseed.2.2.1 0 h0]; exact hr_lt 0 h0⟩⟩)
    (fun _ h => by omega)
    (fun h0 _ hp1 hp2 _ => by rw [if_pos h0] at hp2; omega)
    (fun _ h1 h2 => by omega)
    (by simp)

end BlockFlow.Word.DirectedSpectral
