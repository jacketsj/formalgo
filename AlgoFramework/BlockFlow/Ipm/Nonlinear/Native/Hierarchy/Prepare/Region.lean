import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.Prepare.Contract
import BlockFlow.Impl.Finite.StageWords.Controller.RefinePrimitiveRegions
import BlockFlow.Impl.BuildWords.BuilderFrameRep

/-! # Preparing an integer hierarchy call from retained data -/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy.Prepare
open Engine Engine.Library MachineKit.Control BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy BlockFlow.Impl.Services
open BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep BlockFlow.Impl.Level

-- Sketch: reindex the two halves in edge order and apply the indexed
-- read identities for the numerator array and the requested tape window.
theorem source {I : BlockInstance} (d : Problem I) (a : ℕ)
    (X : I.Coord → ℝ) (xs : List ℕ) (i : ℕ) :
    let ell := scaleBits d.R
    let N := Tape.Installed.installedHierarchyBudget d a
    let W := width ell (a+1)
    let controls : Controls :=
      ((cutSize d.R, gameExponent (a+1), ell, inputDenom ell, 2^W), N)
    let raw := NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head
    let x : Input := (controls, raw, List.ofFn (numerators d X), xs, i)
    (output x).2 =
      graphInput (splitGraph I.G) (numerators d X) (cutSize d.R) (a+1)
        ell W (BinaryReplay.window xs i N) 0 := by
  let ell := scaleBits d.R
  let N := Tape.Installed.installedHierarchyBudget d a
  let W := width ell (a+1)
  let raw := NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head
  let u := List.ofFn (numerators d X)
  have hrows : (List.range (2*I.m)).map (endpoints raw) =
      (NaturalIncidence.Endpoint.finiteInput (splitGraph I.G).tail (splitGraph I.G).head).2.2 := by
    rw [show 2*I.m=I.m+I.m by omega]
    apply BlockFlow.Impl.BuildWords.BuilderFrame.range_map_ofFn
    intro e
    refine Fin.addCases ?_ ?_ e
    · intro e
      simp [endpoints,raw,NaturalIncidence.Endpoint.finiteInput,NaturalIncidence.Endpoint.edge,
        splitGraph,e.isLt]
    · intro e
      simp [endpoints,raw,NaturalIncidence.Endpoint.finiteInput,NaturalIncidence.Endpoint.edge,
        splitGraph,e.isLt]
      rw [show e.addNat I.m = Fin.natAdd I.m e from Fin.ext (by simp)]
      simp only [Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd]
      trivial
  have hnums : (List.range (2*I.m)).map (Coordinates.read u)=u := by
    rw [show 2*I.m=I.m+I.m by omega]
    apply BlockFlow.Impl.BuildWords.BuilderFrame.range_map_ofFn
    intro e
    simp [u,Coordinates.read,e.isLt]
  have hbits : BinaryReplay.TapeWords.output (xs,i,N)=BinaryReplay.window xs i N := rfl
  change ((cutSize d.R,gameExponent (a+1),ell,inputDenom ell,2^W),
    ((I.n+I.m,2*I.m,(List.range (2*I.m)).map (endpoints raw)),
      (List.range (2*I.m)).map (Coordinates.read u)),BinaryReplay.TapeWords.output (xs,i,N),0) = _
  rw [hrows,hnums,hbits]
  unfold graphInput GraphPreambleWords.sourceInput
  rw [show 2*I.m=I.m+I.m by omega]
  rfl

/-- Build just the two split endpoint rows per original edge,
retaining all other caller data. -/
private def edgePlan : Algorithm (fun x : Input => (x,(List.range (2*x.2.1.2.1)).map (endpoints x.2.1))) :=
  Algorithm.fillRows (fun x : Input => 2*x.2.1.2.1) (fun x => endpoints x.2.1)

private abbrev Edges := Input × List (ℕ × ℕ)
private abbrev Copied := Edges × List ℕ

private def numPlan : Algorithm (fun x : Edges =>
    (x,(List.range (2*x.1.2.1.2.1)).map (Coordinates.read x.1.2.2.1))) :=
  Algorithm.fillRows (fun x : Edges => 2*x.1.2.1.2.1) (fun x => Coordinates.read x.1.2.2.1)

private def edgeFee (x : Input) := 6*x.2.1.2.1+4
private def numFee (x : Edges) := 6*x.1.2.1.2.1+4

-- Sketch: The generic row fill charges one allocation and two
-- instructions per row visit, with the actual split row count.
private theorem edge_cost (x : Input) : edgePlan.cost x≤edgeFee x := by
  change 2*x.2.1.2.1+1+(2*(2*x.2.1.2.1)+3)≤_
  unfold edgeFee
  omega

private theorem num_cost (x : Edges) : numPlan.cost x≤numFee x := by
  change 2*x.1.2.1.2.1+1+(2*(2*x.1.2.1.2.1)+3)≤_
  unfold numFee
  omega

private instance : Growth edgeFee := by unfold edgeFee; infer_instance
private instance : Growth numFee := by unfold numFee; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def edgesRegion := verified_bounded(edgePlan,edgeFee,edge_cost)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private noncomputable def numbersRegion := verified_bounded(numPlan,numFee,num_cost)

/-- The original tape is moved into the existing slice routine.
The saved suffix contains the other caller-owned fields and both
newly allocated graph arrays, so no tape or graph is cloned. -/
private abbrev Held := Controls × Graph × List ℕ × List (ℕ × ℕ) × List ℕ
private def takeTape (z : Copied) : BinaryReplay.TapeWords.Input × Held :=
  let x := z.1.1
  ((x.2.2.2.1,x.2.2.2.2,x.1.2),x.1,x.2.1,x.2.2.1,z.1.2,z.2)

private def publish (z : (BinaryReplay.TapeWords.Input × List ℕ) × Held) :
    Input × GraphPreambleWords.Input :=
  let tape := z.1.1
  let held := z.2
  let g := held.2.1
  ((held.1,g,held.2.2.1,tape.1,tape.2.1),
    (held.1.1,((g.1+g.2.1,2*g.2.1,held.2.2.2.1),held.2.2.2.2),z.1.2,0))

private noncomputable def takeTapeRegion := verified_moving_action(takeTape)
private noncomputable def publishRegion := verified_moving_action(publish)

-- Sketch: two charged row fills and the retained tape window.
noncomputable def verified : Provider := by
  let tape := BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine.tapeRegion
  let plan := (((edgesRegion.thenDo numbersRegion).thenDo takeTapeRegion).thenDo
    (tape.first Held)).thenDo publishRegion
  let reg : VerifiedRegion output := plan.congr (fun _ => rfl)
  refine ⟨reg,40,?_⟩
  intro x
  change (6*x.2.1.2.1+4+(6*x.2.1.2.1+4)+1+(3*x.1.2+4)+1)≤_
  omega

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy.Prepare
