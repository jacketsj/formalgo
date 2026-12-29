import BlockFlow.Word.Program.Types
import BlockFlow.Word.Program.RefineRegion.CopyFullCtx
import Engine.RawMetricPlan

/-!
# Fast linear copy and metric-scan `VerifiedRegion`s for `SolverCfg` and `SolverCfg × Store`

Uses `CopyFullCtx.rowListCopy` and a matching `rowListMeasure` via `Mobile.recodeLayout`
so every concrete list type inside `SolverCfg` compiles in O(1) time without quoting huge
nested products, with cost strictly linear in the list lengths.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.ExtraCfg

open Engine Engine.FixedGrid Engine.SignedRatio Engine.FlagRetry.Glue
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Word BlockFlow.Word.Setup BlockFlow.Word.StageRegion
open BlockFlow.Word.Trial.HeadCopy BlockFlow.Word.Trial.ContextLoop
open BlockFlow.Word.Program
open BlockFlow.Word.Program.RefineRegion.CopyFullCtx

/-! ## 1. Copy regions for `SolverCfg` and sub-structures -/

noncomputable def quad4 : VerifiedRegion (fun x : ℕ × ℕ × ℕ × ℕ => (x, x)) :=
  prodCopy natCopy triple3

noncomputable def quint5 : VerifiedRegion (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => (x, x)) :=
  prodCopy natCopy quad4

noncomputable def partsListCopy : VerifiedRegion (fun l : List Parts => (l, l)) :=
  rowListCopy ℕ ℕ

noncomputable def tripleListCopy : VerifiedRegion (fun l : List (ℕ × ℕ × ℕ) => (l, l)) :=
  rowListCopy ℕ (ℕ × ℕ)

noncomputable def cutWordsCopy : VerifiedRegion (fun c : Setup.CutWords => (c, c)) :=
  prodCopy natList natList

noncomputable def controlsCopy : VerifiedRegion (fun c : Prepare.Controls => (c, c)) :=
  prodCopy quint5 natCopy

noncomputable def arcRowsCopy :
    VerifiedRegion (fun g : Engine.Library.ArcRowsWords.Input => (g, g)) :=
  prodCopy natCopy (prodCopy natCopy partsListCopy)

noncomputable def paramsStaticCopy : VerifiedRegion (fun p : ParamsStatic => (p, p)) :=
  prodCopy quad4 (prodCopy triple3 (prodCopy pair2 (prodCopy pair2 natCopy)))

noncomputable def setupStaticCopy : VerifiedRegion (fun s : Setup.StaticWords => (s, s)) :=
  prodCopy quad4
    (prodCopy tripleListCopy
      (prodCopy natList
        (prodCopy cutWordsCopy
          (prodCopy natCopy (prodCopy partsListCopy (prodCopy partsListCopy partsListCopy))))))

noncomputable def readoutStaticCopy : VerifiedRegion (fun r : ReadoutStatic => (r, r)) :=
  prodCopy triple3 partsListCopy

noncomputable def stepScalesCopy : VerifiedRegion (fun s : StepScaleWords => (s, s)) :=
  prodCopy triple3 (prodCopy triple3 (prodCopy pair2 natCopy))

noncomputable def resScalesCopy : VerifiedRegion (fun s : ResScaleWords => (s, s)) :=
  prodCopy pair2 (prodCopy triple3 triple3)

noncomputable def fineScalesCopy : VerifiedRegion (fun s : FineScaleWords => (s, s)) :=
  prodCopy triple3 natCopy

noncomputable def copyCfgRegion : VerifiedRegion (fun c : SolverCfg => (c, c)) :=
  prodCopy (prodCopy controlsCopy (prodCopy arcRowsCopy pair2))
    (prodCopy paramsStaticCopy
      (prodCopy setupStaticCopy
        (prodCopy readoutStaticCopy
          (prodCopy stepScalesCopy (prodCopy resScalesCopy (prodCopy fineScalesCopy natCopy))))))

/-- Linear length measure of all lists inside `Setup.StaticWords`. -/
def setupStaticLen (s : Setup.StaticWords) : ℕ :=
  s.2.1.length + s.2.2.1.length + s.2.2.2.1.1.length + s.2.2.2.1.2.length +
    s.2.2.2.2.2.1.length + s.2.2.2.2.2.2.1.length + s.2.2.2.2.2.2.2.length + 1

/-- Linear length measure of all lists inside `SolverCfg`. -/
def cfgLen (c : SolverCfg) : ℕ :=
  c.hierGraph.2.2.length + setupStaticLen c.setupStatic + c.readoutStatic.2.length + 1

theorem setupStaticCopy_cost (s : Setup.StaticWords) :
    setupStaticCopy.plan.cost s ≤ 100 * setupStaticLen s := by
  have hn : ∀ n, natCopy.plan.cost n = 1 := natCopy_cost
  have h1 : ∀ l, natList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  have h2 : ∀ l, partsListCopy.plan.cost l = 3 * (Layout.width (A := Parts) * l.length) + 7 :=
    fun _ => rfl
  have h3 : ∀ l, tripleListCopy.plan.cost l =
      3 * (Layout.width (A := ℕ × ℕ × ℕ) * l.length) + 7 := fun _ => rfl
  have hw2 : Layout.width (A := Parts) = 2 := rfl
  have hw3 : Layout.width (A := ℕ × ℕ × ℕ) = 3 := rfl
  simp only [setupStaticCopy, cutWordsCopy, quad4, triple3, pair2, prodCopy_cost,
    hn, h1, h2, h3, hw2, hw3, setupStaticLen]
  omega

theorem readoutStaticCopy_cost (r : ReadoutStatic) :
    readoutStaticCopy.plan.cost r ≤ 10 * r.2.length + 30 := by
  have hn : ∀ n, natCopy.plan.cost n = 1 := natCopy_cost
  have h2 : ∀ l, partsListCopy.plan.cost l = 3 * (Layout.width (A := Parts) * l.length) + 7 :=
    fun _ => rfl
  have hw2 : Layout.width (A := Parts) = 2 := rfl
  simp only [readoutStaticCopy, triple3, pair2, prodCopy_cost, hn, h2, hw2]
  omega

theorem cutWordsCopy_cost (c : Setup.CutWords) :
    cutWordsCopy.plan.cost c ≤ 3 * (c.1.length + c.2.length) + 10 := by
  have h1 : ∀ l, natList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  simp only [cutWordsCopy, prodCopy_cost, h1]
  omega

theorem copyCfgRegion_cost (c : SolverCfg) :
    copyCfgRegion.plan.cost c ≤ 300 * cfgLen c := by
  have hn : ∀ n, natCopy.plan.cost n = 1 := natCopy_cost
  have h1 : ∀ l, natList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  have h2 : ∀ l, partsListCopy.plan.cost l = 3 * (Layout.width (A := Parts) * l.length) + 7 :=
    fun _ => rfl
  have h3 : ∀ l, tripleListCopy.plan.cost l =
      3 * (Layout.width (A := ℕ × ℕ × ℕ) * l.length) + 7 := fun _ => rfl
  have hw2 : Layout.width (A := Parts) = 2 := rfl
  have hw3 : Layout.width (A := ℕ × ℕ × ℕ) = 3 := rfl
  simp only [copyCfgRegion, controlsCopy, arcRowsCopy, paramsStaticCopy, setupStaticCopy,
    readoutStaticCopy, stepScalesCopy, resScalesCopy, fineScalesCopy, cutWordsCopy,
    quint5, quad4, triple3, pair2, prodCopy_cost, hn, h1, h2, h3, hw2, hw3,
    cfgLen, setupStaticLen, SolverCfg.hierGraph, SolverCfg.setupStatic, SolverCfg.readoutStatic]
  omega

noncomputable def copyExtraRegion {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    (copyStore : VerifiedRegion (fun s : Store => (s, s))) :
    VerifiedRegion (fun z : SolverCfg × Store => (z, z)) :=
  prodCopy copyCfgRegion copyStore

theorem copyExtraRegion_cost {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    (copyStore : VerifiedRegion (fun s : Store => (s, s))) (z : SolverCfg × Store) :
    (copyExtraRegion copyStore).plan.cost z ≤ 300 * cfgLen z.1 + copyStore.plan.cost z.2 + 2 := by
  have h := prodCopy_cost copyCfgRegion copyStore z
  have hc := copyCfgRegion_cost z.1
  change (prodCopy copyCfgRegion copyStore).plan.cost z ≤ _
  omega

/-! ## 2. Metric-scan regions for `SolverCfg` and `SolverCfg × Store` -/

private noncomputable def natMeasure :
    VerifiedRegion (fun n : ℕ => (n, RawMetricPlan.measure n)) :=
  verified_action(fun n : ℕ => (n, (1, n)))

private def rawStatsStep (z : RawMetricPlan.Stats) (a : ℕ) : RawMetricPlan.Stats :=
  RawMetricPlan.merge z (1, a)

private def rawStatsPlan :
    Algorithm (fun ys : List ℕ => (ys, ys.foldl rawStatsStep (0, 0))) :=
  let p : Algorithm (fun z : List ℕ × RawMetricPlan.Stats =>
      (z.1, z.1.foldl rawStatsStep z.2)) :=
    ⟨Kernel.fold _, (fun z => z.1.length + 1),
      (Kernel.fold_correct _).refine (fun _ _ h => Prod.ext h.1 h.2)⟩
  p.prepare (fun ys : List ℕ => (ys, (0, 0)))

private def rawStatsWork (ys : List ℕ) : ℕ := ys.length + 2
private instance : Growth rawStatsWork := by unfold rawStatsWork; infer_instance

private theorem rawStatsPlan_cost (ys : List ℕ) : rawStatsPlan.cost ys ≤ rawStatsWork ys := by
  change 1 + (ys.length + 1) ≤ ys.length + 2
  omega

private noncomputable def rawStatsRegion :
    VerifiedRegion (fun ys : List ℕ => (ys, ys.foldl rawStatsStep (0, 0))) :=
  verified_bounded(rawStatsPlan, rawStatsWork, rawStatsPlan_cost)

private theorem foldl_rawStatsStep (ys : List ℕ) (z : RawMetricPlan.Stats) :
    ys.foldl rawStatsStep z = RawMetricPlan.merge z (RawMetricPlan.codeStats ys) := by
  induction ys generalizing z with
  | nil => simp [RawMetricPlan.merge, RawMetricPlan.codeStats]
  | cons a ys ih =>
    rw [List.foldl_cons, ih]
    rcases z with ⟨u, v⟩
    simp [rawStatsStep, RawMetricPlan.merge, RawMetricPlan.codeStats, Nat.add_assoc, max_assoc]
    omega

private noncomputable def natListMeasure :
    VerifiedRegion (fun xs : List ℕ => (xs, RawMetricPlan.measure xs)) :=
  let fin : VerifiedRegion (fun p : List ℕ × RawMetricPlan.Stats =>
      (p.1, RawMetricPlan.merge (1, p.1.length) p.2)) :=
    verified_action(fun p : List ℕ × RawMetricPlan.Stats =>
      (p.1, RawMetricPlan.merge (1, p.1.length) p.2))
  (rawStatsRegion.thenDo fin).congr (fun xs => by
    refine Prod.ext rfl ?_
    dsimp only
    unfold RawMetricPlan.measure
    rw [foldl_rawStatsStep, RawMetricPlan.Measure.exactStats (A := List ℕ) xs]
    have h0 : RawMetricPlan.merge (0, 0) (RawMetricPlan.codeStats xs) =
        RawMetricPlan.codeStats xs := by
      rcases RawMetricPlan.codeStats xs with ⟨u, v⟩
      simp [RawMetricPlan.merge]
    rw [h0]
    have h1 : (1, xs.length) = RawMetricPlan.codeStats [xs.length] := by
      simp [RawMetricPlan.codeStats]
    rw [h1, ← RawMetricPlan.codeStats_append]
    have henc : Code.encode (Value := ℕ) xs = [xs.length] ++ xs := by
      change xs.length :: xs.flatMap (fun a => [a]) = xs.length :: xs
      simp
    rw [henc])

private theorem natListMeasure_cost (xs : List ℕ) :
    natListMeasure.plan.cost xs = xs.length + 3 := by
  change rawStatsWork xs + 1 = _
  unfold rawStatsWork
  omega

/-- Generic linear-in-length metric-scan region for any packed row array `List (A × B)`. -/
noncomputable def rowListMeasure (A B : Type)
    [Layout (A × B)] [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Layout.Flat (A × B)]
    [RawMetricPlan.Row (A × B)] :
    VerifiedRegion (fun l : List (A × B) => (l, RawMetricPlan.measure l)) :=
  let rawMeas : VerifiedRegion (fun z : ℕ × List ℕ =>
      (z, RawMetricPlan.merge (1, z.1) (z.2.foldl rawStatsStep (0, 0)))) :=
    let w1 : VerifiedRegion (fun z : ℕ × List ℕ => (z.2, z.1)) :=
      verified_action(fun z : ℕ × List ℕ => (z.2, z.1))
    let w2 : VerifiedRegion (fun z : (List ℕ × RawMetricPlan.Stats) × ℕ =>
        ((z.2, z.1.1), RawMetricPlan.merge (1, z.2) z.1.2)) :=
      verified_action(fun z : (List ℕ × RawMetricPlan.Stats) × ℕ =>
        ((z.2, z.1.1), RawMetricPlan.merge (1, z.2) z.1.2))
    ((w1.thenDo (rawStatsRegion.first ℕ)).thenDo w2).congr (fun _ => rfl)
  let hmeas (l : List (A × B)) :
      RawMetricPlan.merge (1, (rows l).1) ((rows l).2.foldl rawStatsStep (0, 0)) =
        RawMetricPlan.measure l := by
    unfold RawMetricPlan.measure
    rw [foldl_rawStatsStep, RawMetricPlan.Measure.exactStats (A := List (A × B)) l]
    have h0 : RawMetricPlan.merge (0, 0) (RawMetricPlan.codeStats (rows l).2) =
        RawMetricPlan.codeStats (rows l).2 := by
      rcases RawMetricPlan.codeStats (rows l).2 with ⟨u, v⟩
      simp [RawMetricPlan.merge]
    rw [h0]
    have h1 : (1, (rows l).1) = RawMetricPlan.codeStats [l.length] := by
      simp [RawMetricPlan.codeStats, rows]
    rw [h1, ← RawMetricPlan.codeStats_append]
    change RawMetricPlan.codeStats (l.length :: (rows l).2) =
      RawMetricPlan.codeStats (words l)
    rw [words_rows]
  let w (l : List (A × B)) : ℕ := Layout.width (A := A × B) * l.length + 4
  let hw (l : List (A × B)) : rawMeas.plan.cost (rows l) = w l := by
    change 1 + rawStatsWork (rows l).2 + 1 = _
    unfold rawStatsWork w
    rw [length_payload]
    omega
  let k : Kernel (List (A × B)) (List (A × B) × RawMetricPlan.Stats) :=
    ⟨fun l out steps => out = (l, RawMetricPlan.measure l) ∧
      rawMeas.plan.kernel.run (rows l) (rows l, RawMetricPlan.measure l) steps⟩
  let hsol : k.Solves (fun l out => out = (l, RawMetricPlan.measure l)) w := fun l => by
    obtain ⟨y, s, hrun, hy, hs⟩ := rawMeas.plan.correct (rows l)
    rw [hy, hmeas l] at hrun
    exact ⟨(l, RawMetricPlan.measure l), s, ⟨rfl, hrun⟩, rfl, hw l ▸ hs⟩
  let hrec : Kernel.Recode (rows (A := A × B))
      (fun p : List (A × B) × RawMetricPlan.Stats => (rows p.1, p.2))
      k rawMeas.plan.kernel :=
    ⟨fun h => by obtain ⟨rfl, hrun⟩ := h; exact hrun⟩
  let hgrowth : Growth w := by unfold w; infer_instance
  ⟨⟨k, w, hsol⟩, hgrowth, rawMeas.limit,
    rawMeas.code.recodeLayout hrec ⟨fun _ => rfl, fun _ => rfl⟩
      ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- Combine two metric-scan regions on a product. -/
noncomputable def prodMeasure {A B : Type}
    [Layout A] [Layout B] [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    [Loader A] [Loader B] [Layout.MetricBound A] [Layout.MetricBound B]
    [RawMetricPlan.Measure A] [RawMetricPlan.Measure B]
    (a : VerifiedRegion (fun x : A => (x, RawMetricPlan.measure x)))
    (b : VerifiedRegion (fun x : B => (x, RawMetricPlan.measure x))) :
    VerifiedRegion (fun p : A × B => (p, RawMetricPlan.measure p)) :=
  let w1 : Wire (fun y : (A × RawMetricPlan.Stats) × B => (y.2, (y.1.1, y.1.2))) :=
    let w := Wire.id ((A × RawMetricPlan.Stats) × B)
    w.snd.pair (w.fst.fst.pair w.fst.snd)
  let w2 : Wire (fun y : (B × RawMetricPlan.Stats) × (A × RawMetricPlan.Stats) =>
      ((y.1.2, y.2.2), (y.2.1, y.1.1))) :=
    let w := Wire.id ((B × RawMetricPlan.Stats) × (A × RawMetricPlan.Stats))
    (w.fst.snd.pair w.snd.snd).pair (w.snd.fst.pair w.fst.fst)
  let mrg : VerifiedRegion (fun s : RawMetricPlan.Stats × RawMetricPlan.Stats =>
      RawMetricPlan.merge s.2 s.1) :=
    verified_action(fun s : RawMetricPlan.Stats × RawMetricPlan.Stats =>
      RawMetricPlan.merge s.2 s.1)
  let w3 : Wire (fun y : RawMetricPlan.Stats × (A × B) => (y.2, y.1)) :=
    let w := Wire.id (RawMetricPlan.Stats × (A × B))
    w.snd.pair w.fst
  let c1 := (a.first B).thenDo (wired w1 (by unfold w1; wire_nodup))
  let c2 := c1.thenDo (b.first (A × RawMetricPlan.Stats))
  let c3 := c2.thenDo (wired w2 (by unfold w2; wire_nodup))
  let c4 := c3.thenDo (mrg.first (A × B))
  let c5 := c4.thenDo (wired w3 (by unfold w3; wire_nodup))
  c5.congr (fun _ => rfl)

theorem prodMeasure_cost {A B : Type}
    [Layout A] [Layout B] [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    [Loader A] [Loader B] [Layout.MetricBound A] [Layout.MetricBound B]
    [RawMetricPlan.Measure A] [RawMetricPlan.Measure B]
    (a : VerifiedRegion (fun x : A => (x, RawMetricPlan.measure x)))
    (b : VerifiedRegion (fun x : B => (x, RawMetricPlan.measure x)))
    (p : A × B) :
    (prodMeasure a b).plan.cost p = a.plan.cost p.1 + b.plan.cost p.2 + 4 := by
  change a.plan.cost p.1 + 1 + b.plan.cost p.2 + 1 + 1 + 1 = _
  omega

private noncomputable def pair2M : VerifiedRegion (fun x : ℕ × ℕ => (x, RawMetricPlan.measure x)) :=
  prodMeasure natMeasure natMeasure

private noncomputable def triple3M :
    VerifiedRegion (fun x : ℕ × ℕ × ℕ => (x, RawMetricPlan.measure x)) :=
  prodMeasure natMeasure pair2M

private noncomputable def quad4M :
    VerifiedRegion (fun x : ℕ × ℕ × ℕ × ℕ => (x, RawMetricPlan.measure x)) :=
  prodMeasure natMeasure triple3M

private noncomputable def quint5M :
    VerifiedRegion (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => (x, RawMetricPlan.measure x)) :=
  prodMeasure natMeasure quad4M

private noncomputable def partsListM :
    VerifiedRegion (fun l : List Parts => (l, RawMetricPlan.measure l)) :=
  rowListMeasure ℕ ℕ

private noncomputable def tripleListM :
    VerifiedRegion (fun l : List (ℕ × ℕ × ℕ) => (l, RawMetricPlan.measure l)) :=
  rowListMeasure ℕ (ℕ × ℕ)

private noncomputable def cutWordsM :
    VerifiedRegion (fun c : Setup.CutWords => (c, RawMetricPlan.measure c)) :=
  prodMeasure natListMeasure natListMeasure

noncomputable def measureCfgRegion :
    VerifiedRegion (fun c : SolverCfg => (c, RawMetricPlan.measure c)) :=
  let controlsM := prodMeasure quint5M natMeasure
  let arcRowsM := prodMeasure natMeasure (prodMeasure natMeasure partsListM)
  let paramsStaticM := prodMeasure quad4M
    (prodMeasure triple3M (prodMeasure pair2M (prodMeasure pair2M natMeasure)))
  let setupStaticM := prodMeasure quad4M
    (prodMeasure tripleListM
      (prodMeasure natListMeasure
        (prodMeasure cutWordsM
          (prodMeasure natMeasure (prodMeasure partsListM (prodMeasure partsListM partsListM))))))
  let readoutStaticM := prodMeasure triple3M partsListM
  let stepScalesM := prodMeasure triple3M (prodMeasure triple3M (prodMeasure pair2M natMeasure))
  let resScalesM := prodMeasure pair2M (prodMeasure triple3M triple3M)
  let fineScalesM := prodMeasure triple3M natMeasure
  prodMeasure (prodMeasure controlsM (prodMeasure arcRowsM pair2M))
    (prodMeasure paramsStaticM
      (prodMeasure setupStaticM
        (prodMeasure readoutStaticM
          (prodMeasure stepScalesM (prodMeasure resScalesM (prodMeasure fineScalesM natMeasure))))))

theorem measureCfgRegion_cost (c : SolverCfg) :
    measureCfgRegion.plan.cost c ≤ 500 * cfgLen c := by
  have hn : ∀ n, natMeasure.plan.cost n = 1 := fun _ => rfl
  have h1 : ∀ l, natListMeasure.plan.cost l = l.length + 3 := natListMeasure_cost
  have h2 : ∀ l, partsListM.plan.cost l = Layout.width (A := Parts) * l.length + 4 := fun _ => rfl
  have h3 : ∀ l, tripleListM.plan.cost l = Layout.width (A := ℕ × ℕ × ℕ) * l.length + 4 :=
    fun _ => rfl
  have hw2 : Layout.width (A := Parts) = 2 := rfl
  have hw3 : Layout.width (A := ℕ × ℕ × ℕ) = 3 := rfl
  simp only [measureCfgRegion, cutWordsM, quint5M, quad4M, triple3M, pair2M, prodMeasure_cost,
    hn, h1, h2, h3, hw2, hw3, cfgLen, setupStaticLen,
    SolverCfg.hierGraph, SolverCfg.setupStatic, SolverCfg.readoutStatic]
  omega

noncomputable def measureExtraRegion {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [RawMetricPlan.Measure Store]
    (measureStore : VerifiedRegion (fun s : Store => (s, RawMetricPlan.measure s))) :
    VerifiedRegion (fun z : SolverCfg × Store => (z, RawMetricPlan.measure z)) :=
  prodMeasure measureCfgRegion measureStore

theorem measureExtraRegion_cost {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [RawMetricPlan.Measure Store]
    (measureStore : VerifiedRegion (fun s : Store => (s, RawMetricPlan.measure s)))
    (z : SolverCfg × Store) :
    (measureExtraRegion measureStore).plan.cost z ≤
      500 * cfgLen z.1 + measureStore.plan.cost z.2 + 4 := by
  have h := prodMeasure_cost measureCfgRegion measureStore z
  have hc := measureCfgRegion_cost z.1
  change (prodMeasure measureCfgRegion measureStore).plan.cost z ≤ _
  omega

end BlockFlow.Word.Program.RefineRegion.ExtraCfg
