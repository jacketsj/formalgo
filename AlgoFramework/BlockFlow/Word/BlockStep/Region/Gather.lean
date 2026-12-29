import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.BlockStep.Facts
import BlockFlow.Word.BlockStep.Region.Gather.Cost
import Engine.FlagRetryAdapter.Wire

/-! Task (c): the gather around any solve region. -/

namespace BlockFlow.Word.BlockStep.Region

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control Engine.FlagRetry.Glue
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver
open BlockFlow.Word.BlockStep.Region.Gather

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

private theorem inputMetric_pair_le {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    (a : A) (b : B) : inputMetric (a, b) ≤ inputMetric a + inputMetric b := by
  apply Engine.WordMetric.metric_le
  · exact Engine.WordMetric.prod
      (fun w hw => (le_inputMetric a hw).trans (Nat.le_add_right _ _))
      (fun w hw => (le_inputMetric b hw).trans (Nat.le_add_left _ _))
  · change (Formalgo.Code.encode (Value := ℕ) a ++ Formalgo.Code.encode (Value := ℕ) b).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (length_le_inputMetric a) (length_le_inputMetric b)

private theorem metric_le_of_sublist {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    (x : A) (y : B)
    (h : List.Sublist (Formalgo.Code.encode (Value := ℕ) x)
      (Formalgo.Code.encode (Value := ℕ) y)) :
    inputMetric x ≤ inputMetric y := by
  apply Engine.WordMetric.metric_le
  · intro w hw
    exact le_inputMetric y (h.subset hw)
  · exact h.length_le.trans (length_le_inputMetric y)

private theorem inputMetric_fst_le {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    (p : A × B) : inputMetric p.1 ≤ inputMetric p :=
  metric_le_of_sublist p.1 p (List.sublist_append_left _ _)

private theorem inputMetric_snd_le {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    (p : A × B) : inputMetric p.2 ≤ inputMetric p :=
  metric_le_of_sublist p.2 p (List.sublist_append_right _ _)

private def routeIn {S : Type} (y : Ctx S × TickWords.Selected) : Gather.In × S :=
  ((y.1.2, y.2), y.1.1)

private def routeMid {S : Type} (z : (Gather.In × Packet) × S) : (S × Packet) × Gather.In :=
  ((z.2, z.1.2), z.1.1)

private def routeOut {S : Type} (z : ((S × Packet) × List Parts) × Gather.In) :
    (Ctx S × TickWords.Selected) × List Parts :=
  (((z.1.1.1, z.2.1), z.2.2), z.1.2)

private def wireIn (S : Type) [Layout S] : Wire (routeIn (S := S)) :=
  let w := Wire.id (Ctx S × TickWords.Selected)
  Wire.pair (Wire.pair w.fst.snd w.snd) w.fst.fst

private def wireMid (S : Type) [Layout S] : Wire (routeMid (S := S)) :=
  let w := Wire.id ((Gather.In × Packet) × S)
  Wire.pair (Wire.pair w.snd w.fst.snd) w.fst.fst

private def wireOut (S : Type) [Layout S] : Wire (routeOut (S := S)) :=
  let w := Wire.id (((S × Packet) × List Parts) × Gather.In)
  Wire.pair (Wire.pair (Wire.pair w.fst.fst.fst w.snd.fst) w.snd.snd) w.fst.snd

private theorem route_eq {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (y : Ctx S × TickWords.Selected) :
    routeOut (((y.1.1, Gather.In.packet (y.1.2, y.2)),
      answer E y.1.1 (Gather.In.packet (y.1.2, y.2))), (y.1.2, y.2)) = (y, provider E y) := by
  unfold routeOut provider packetAt
  rw [packet_eq]
  rfl

/-- A provider region exists around any compiled solve: it gathers `packetAt`,
runs `solve`, and costs linear time in the block size beside it. -/
theorem gather_region {S : Type} [Layout S] [Formalgo.Code S ℕ] [Loader (Ctx S)]
    [Layout.MetricBound (Ctx S)] (E : Evaluator S)
    (solve : VerifiedRegion (fun y : S × Packet => (y, answer E y.1 y.2))) :
    ∃ (region : VerifiedRegion (fun y : Ctx S × TickWords.Selected => (y, provider E y)))
      (A e : ℕ),
      ∀ y w, GatherBounded w y →
        region.plan.cost y ≤ solve.plan.cost (y.1.1, packetAt y) +
          A * (blockSize y + 1) * (w + 2 ^ (packetAt y).fuelH + 1) ^ e := by
  let k1 : KernelRegion (Kernel.act (routeIn (S := S))) :=
    (wireIn S).region (by unfold wireIn; wire_nodup)
  let k2 : KernelRegion (gatherRegion.plan.kernel.first S) :=
    (KernelRegion.ofMobile gatherRegion.code).first S
  let k3 : KernelRegion (Kernel.act (routeMid (S := S))) :=
    (wireMid S).region (by unfold wireMid; wire_nodup)
  let k4 : KernelRegion (solve.plan.kernel.first Gather.In) :=
    (KernelRegion.ofMobile solve.code).first Gather.In
  let k5 : KernelRegion (Kernel.act (routeOut (S := S))) :=
    (wireOut S).region (by unfold wireOut; wire_nodup)
  let kAll := (((k1.thenDo k2).thenDo k3).thenDo k4).thenDo k5
  let alg : Algorithm (fun y : Ctx S × TickWords.Selected => (y, provider E y)) :=
    (((((Algorithm.act (routeIn (S := S))).thenDo (gatherRegion.plan.first S)).thenDo
      (Algorithm.act (routeMid (S := S)))).thenDo (solve.plan.first Gather.In)).thenDo
      (Algorithm.act (routeOut (S := S)))).congr (route_eq E)
  have hInMetric : Growth (fun y : Ctx S × TickWords.Selected =>
      inputMetric ((y.1.2, y.2) : Gather.In)) :=
    Growth.of_le (g := fun y => inputMetric y + inputMetric y) fun y =>
      (inputMetric_pair_le y.1.2 y.2).trans
        (Nat.add_le_add ((inputMetric_snd_le y.1).trans (inputMetric_fst_le y))
          (inputMetric_snd_le y))
  have hGatherGrowth : Growth (fun y : Ctx S × TickWords.Selected =>
      gatherRegion.plan.cost (y.1.2, y.2)) :=
    @Growth.afterMetric (Ctx S × TickWords.Selected) Gather.In _ _
      gatherRegion.plan.cost gatherRegion.growth (fun y => (y.1.2, y.2)) hInMetric
  have hSolveInMetric : Growth (fun y : Ctx S × TickWords.Selected =>
      inputMetric (y.1.1, Gather.In.packet (y.1.2, y.2))) := by
    have hPktY : Growth (fun y : Ctx S × TickWords.Selected =>
        inputMetric (Gather.In.packet (y.1.2, y.2))) :=
      @Growth.afterMetric (Ctx S × TickWords.Selected) Gather.In _ _
        (fun x : Gather.In => inputMetric x.packet) packet_metric_growth
        (fun y => (y.1.2, y.2)) hInMetric
    have hSY : Growth (fun y : Ctx S × TickWords.Selected => inputMetric y.1.1) :=
      Growth.of_le (g := fun y => inputMetric y) fun y =>
        (inputMetric_fst_le y.1).trans (inputMetric_fst_le y)
    have hSum : Growth (fun y : Ctx S × TickWords.Selected =>
        inputMetric y.1.1 + inputMetric (Gather.In.packet (y.1.2, y.2))) :=
      @Growth.add _ _ _ _ hSY hPktY
    exact @Growth.of_le _ _ _ _ hSum fun y =>
      inputMetric_pair_le y.1.1 (Gather.In.packet (y.1.2, y.2))
  have hSolveGrowth : Growth (fun y : Ctx S × TickWords.Selected =>
      solve.plan.cost (y.1.1, Gather.In.packet (y.1.2, y.2))) :=
    @Growth.afterMetric (Ctx S × TickWords.Selected) (S × Packet) _ _
      solve.plan.cost solve.growth (fun y => (y.1.1, Gather.In.packet (y.1.2, y.2))) hSolveInMetric
  have hAlgCost : ∀ y, alg.cost y =
      1 + gatherRegion.plan.cost (y.1.2, y.2) + 1 +
        solve.plan.cost (y.1.1, Gather.In.packet (y.1.2, y.2)) + 1 := fun _ => rfl
  have hAlgGrowth : Growth alg.cost := by
    have h1 : Growth (fun y : Ctx S × TickWords.Selected =>
        1 + gatherRegion.plan.cost (y.1.2, y.2)) :=
      @Growth.add _ _ _ _ (Growth.constant 1) hGatherGrowth
    have h2 : Growth (fun y : Ctx S × TickWords.Selected =>
        1 + gatherRegion.plan.cost (y.1.2, y.2) + 1) :=
      @Growth.add _ _ _ _ h1 (Growth.constant 1)
    have h3 : Growth (fun y : Ctx S × TickWords.Selected =>
        1 + gatherRegion.plan.cost (y.1.2, y.2) + 1 +
          solve.plan.cost (y.1.1, Gather.In.packet (y.1.2, y.2))) :=
      @Growth.add _ _ _ _ h2 hSolveGrowth
    have h4 : Growth (fun y : Ctx S × TickWords.Selected =>
        1 + gatherRegion.plan.cost (y.1.2, y.2) + 1 +
          solve.plan.cost (y.1.1, Gather.In.packet (y.1.2, y.2)) + 1) :=
      @Growth.add _ _ _ _ h3 (Growth.constant 1)
    exact @Growth.of_le _ _ _ _ h4 (fun y => le_of_eq (hAlgCost y))
  let reg : VerifiedRegion (fun y : Ctx S × TickWords.Selected => (y, provider E y)) :=
    kAll.verified alg.cost hAlgGrowth alg.correct
  refine ⟨reg, 353, 1, fun y w hb => ?_⟩
  have hcost : reg.plan.cost y =
      1 + gatherRegion.plan.cost (y.1.2, y.2) + 1 +
        solve.plan.cost (y.1.1, packetAt y) + 1 := by
    change alg.cost y = _
    rw [hAlgCost, packet_eq]
    rfl
  rw [hcost]
  have hc := gatherRegion_cost_le y w hb
  have hpow : (w + 2 ^ (packetAt y).fuelH + 1) ^ 1 = w + 2 ^ (packetAt y).fuelH + 1 := pow_one _
  rw [hpow]
  have hle : w + 1 ≤ w + 2 ^ (packetAt y).fuelH + 1 :=
    Nat.add_le_add_right (Nat.le_add_right w _) 1
  have h1 : 350 * (blockSize y + 1) * (w + 1) ≤
      350 * (blockSize y + 1) * (w + 2 ^ (packetAt y).fuelH + 1) :=
    Nat.mul_le_mul_left _ hle
  have h2 : 3 ≤ 3 * (blockSize y + 1) * (w + 2 ^ (packetAt y).fuelH + 1) := by
    have ha : 1 ≤ blockSize y + 1 := Nat.succ_pos _
    have hb' : 1 ≤ w + 2 ^ (packetAt y).fuelH + 1 := Nat.succ_pos _
    have hprod : 1 ≤ (blockSize y + 1) * (w + 2 ^ (packetAt y).fuelH + 1) := Nat.mul_pos ha hb'
    have h3 : 3 * (blockSize y + 1) * (w + 2 ^ (packetAt y).fuelH + 1) =
        3 * ((blockSize y + 1) * (w + 2 ^ (packetAt y).fuelH + 1)) := by ring
    omega
  have h3 : 353 * (blockSize y + 1) * (w + 2 ^ (packetAt y).fuelH + 1) =
      350 * (blockSize y + 1) * (w + 2 ^ (packetAt y).fuelH + 1) +
        3 * (blockSize y + 1) * (w + 2 ^ (packetAt y).fuelH + 1) := by ring
  omega

end BlockFlow.Word.BlockStep.Region
