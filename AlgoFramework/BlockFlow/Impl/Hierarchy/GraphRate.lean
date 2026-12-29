import BlockFlow.Impl.Hierarchy.GraphRegionCost
import BlockFlow.Impl.Hierarchy.GraphLevelPrice

/-! # Graph dispatch at the sparse node rate

The caller supplies a uniform cost per local incidence. The
depth-first and prefix aggregations account for all visits
on the actual random path. Only the resulting coefficient
depends on the common bit reserve.
-/
namespace BlockFlow.Impl.Hierarchy.GraphMachine
open Engine MachineKit.Control BlockFlow.Gen BlockFlow.Impl.Level
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Impl.Finite.Outer.StageWords.Controller BlockFlow.MaxFlow.Input
open BlockFlow.Approx.Level BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver BlockFlow.Impl.Services

def rate (W A : Nat) := coefficient W (WordController.linearCoefficient W A)

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : Nat)
variable (q : PointData P.n P.redEdges P.redEdges) (xs : List Nat)
variable {raw : Node} (r : VerifiedRegion raw) (hn : WordVisit.NodeLive raw)

theorem region_sparse (ha : CompactReplay raw) (c : P.FiniteCursor) (i a g W A : Nat)
    (hp : PublicNodePriced r.plan (Online.bound b.ell) (gameExponent (a+1)) b.ell S (2^W) A)
    (F : Nat) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e) (hb : Setup.Rep P F b)
    (hS : S ≤ 2^(g*b.ell)) (hW : globalCapBits a b.ell g ≤ W)
    (hq : (splitGuardPlan q S b.ell).value=true) :
    (region r hn).plan.cost (Refine.graphInput (Refine.sourceConfig P b S c q (a,g,2^W) xs i)) ≤
      (P.n+P.redEdges+1)*rate W A :=
  region_linear P b S q xs r hn ha c i a g W _ F hF hcap hb hS hW hq
    (level_price P b S q xs r hn ha a g W A hp F hF hcap hb hS hW hq)

-- Sketch: Cost per incidence is polynomial in the width and
-- in the per-node allowance. No node count enters this factor.
theorem rate_poly {X : Type} {s W A : X → Nat} (hw : PolynomialIn s W) (ha : PolynomialIn s A) :
    PolynomialIn s (fun x => rate (W x) (A x)) := by
  let C := PolynomialIn.const s
  have h1 := hw.add (C 1)
  have hs := ((C 3000).mul h1).add (((C 10000).mul h1).mul (h1.pow 3))
  have h2 := (((C 300).mul h1).mul (((C 3).mul hw).add (C 5))).add ((C 2).mul ha)
  have h3 := (hw.add (C 20)).add ((h2.add (C 28)).mul (((C 15).mul hw).add (C 6)))
  exact hs.add (hw.mul h3)

end BlockFlow.Impl.Hierarchy.GraphMachine
