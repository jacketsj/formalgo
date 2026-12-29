import BlockFlow.Impl.Hierarchy.DriverCost
import BlockFlow.Impl.Hierarchy.DriverNodeReplay
import BlockFlow.Impl.Level.WordLevelLinear

/-! Install the exact compact parent prices into the driver-level
price contract. The source control is an abstract retained tuple;
its public depth and label reserve are supplied once. -/
namespace BlockFlow.Impl.Hierarchy.DriverWords

open Engine MachineKit.Control BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level
open BlockFlow.Impl.Level BlockFlow.Impl.CMGGame

variable {n m : Nat} (G : Digraph n m) (a : Fin m → ℚ)
variable (B risk : Nat) (ctrl : Control) (xs : List Nat)
variable {raw : WordVisit.NodeInput → WordVisit.NodeOutput}

def NodesPriced (p : Algorithm raw) (C A : Nat) : Prop :=
  ∀ (s : PrefixData n), FrameWords.Bounded C s → s.length≤(hierarchyStepsPlan n m B).value →
    WordController.NodePriced p ((refinementDataPlan s).value.input (Incidence.make G) a)
      (refresh ctrl s.length) A

private theorem refresh_cap (u : Control) (L : Nat)
    (h : 2^LocalSetupWords.depth u≤LocalSetupWords.cap u) :
    2^LocalSetupWords.depth (refresh u L)≤LocalSetupWords.cap (refresh u L) := h

theorem priced_of_nodes (r : VerifiedRegion raw) (hn : WordVisit.NodeLive raw) {W A : Nat}
    (ha : NodeAgrees G a B risk ctrl raw (2^W))
    (hp : NodesPriced G a B ctrl r.plan (2^W) A)
    (hnB : n≤B) (hmB : m≤B) (hnW : n≤2^W) (hm : m≤2*n)
    (hL : levelCountBound B≤W) (hH : LocalSetupWords.depth ctrl≤W)
    (hc : 2^LocalSetupWords.depth ctrl≤LocalSetupWords.cap ctrl) :
    Priced G a B ctrl xs (WordController.region r hn).plan (2^W)
      ((n+1)*WordController.linearCoefficient W A) := by
  intro t ht hlen i
  let d := (refinementDataPlan t).value
  let x := d.input (Incidence.make G) a
  let c := refresh ctrl t.length
  have hsteps := hierarchyStepsPlan_le B n m hnB hmB
  have htL : t.length≤levelCountBound B := by
    unfold levelCountBound
    omega
  have hNode := ha t ht hlen
  have hPrice := hp t ht hlen
  have hregion := WordController.region_source_le r (x:=x) (c:=c) rfl hNode hn hPrice
    (refresh_cap ctrl t.length hc) xs i
  have hrows := MemberWords.payload_size d.layers
  rw [d.length] at hrows
  have hcount : d.cutLayers.cuts.length≤t.length*n := by
    rw [← d.rows_cuts,List.length_map]
    simpa [SuffixWords.payload,RefinementData.rows] using hrows.1
  have hu : d.cutLayers.cuts.length≤W*n := hcount.trans (Nat.mul_le_mul_right _ (htL.trans hL))
  have hdepth : LocalSetupWords.depth c≤W := hH
  change (WordController.region r hn).plan.cost (WordController.levelWords x c xs i)≤_
  exact hregion.trans (WordController.levelAllowance_linear hnW hm hu (htL.trans hL) hdepth)

end BlockFlow.Impl.Hierarchy.DriverWords
