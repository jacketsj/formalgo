import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.Prepare.Region
import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.WindowEnvelope

/-! # Calling the shared graph machine from the retained state -/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy.Prepare
open Engine Engine.Library MachineKit.Control BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy BlockFlow.Impl.Services
open BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep BlockFlow.Impl.Level

open BlockFlow.MaxFlow.WordFlow.Installed

def invoke (x : Input) := (graph (output x).2, x)

/-- This region is fixed before the risk exponent or input is chosen.
The outer owner pays for the resident state once. -/
structure Invocation where
  region : VerifiedRegion invoke
  price : ∀ a : ℕ, ∃ C k : ℕ, ∀ {I : BlockInstance} (d : Problem I)
    (X : I.Coord → ℝ) (_ : InRange I d.R X) (xs : List ℕ) (i : ℕ),
    let ell := scaleBits d.R
    let N := Tape.Installed.installedHierarchyBudget d a
    let W := width ell (a+1)
    let controls : Controls :=
      ((cutSize d.R, gameExponent (a+1), ell, inputDenom ell, 2^W), N)
    let raw := NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head
    let x : Input := (controls, raw, List.ofFn (numerators d X), xs, i)
    region.plan.cost x ≤ (I.m+1) * (C*(ell+1)^k)

/-- Move the new graph packet into the graph machine's input slot,
retaining the caller-owned source as its unchanged suffix. -/
private def exchange (z : Input × GraphPreambleWords.Input) : GraphPreambleWords.Input × Input :=
  (z.2,z.1)

private noncomputable def exchangeRegion := verified_moving_action(exchange)

attribute [local irreducible] verified graphRegion

-- Sketch: compose verified.region with graphRegion on the prepared packet.
-- Its encoded length absorbs the local preparation cost via window_envelope.
noncomputable def call : Invocation := by
  let plan := (verified.region.thenDo exchangeRegion).thenDo (graphRegion.first Input)
  let reg : VerifiedRegion invoke := plan.congr (fun _ => rfl)
  refine ⟨reg,?_⟩
  intro a
  obtain ⟨K,hK⟩ := verified.price
  obtain ⟨C,j,hC⟩ := window_envelope a
  refine ⟨(K+1)*C,j,?_⟩
  intro I d X hX xs i
  let ell := scaleBits d.R
  let N := Tape.Installed.installedHierarchyBudget d a
  let W := width ell (a+1)
  let controls : Controls := ((cutSize d.R,gameExponent (a+1),ell,inputDenom ell,2^W),N)
  let raw := NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head
  let x : Input := (controls,raw,List.ofFn (numerators d X),xs,i)
  let z := (output x).2
  let w := C*(ell+1)^j
  have he := hC d X hX xs i
  have hz := source d a X xs i
  change z = graphInput (splitGraph I.G) (numerators d X) (cutSize d.R) (a+1)
    ell W (BinaryReplay.window xs i N) 0 at hz
  have hlen : (words z).length=6*I.m+N+11 := by rw [hz]; exact he.2.1
  have ht : total graphRegion.plan.cost z+1≤(I.m+1)*w := by rw [hz]; exact he.2.2.1
  have hprep := hK x
  change verified.region.plan.cost x≤K*(1+I.m+N) at hprep
  have hsize : 1+I.m+N≤total graphRegion.plan.cost z+1 := by
    unfold total
    rw [hlen]
    omega
  have hgraph : graphRegion.plan.cost z+1≤total graphRegion.plan.cost z+1 := by unfold total; omega
  change verified.region.plan.cost x+1+graphRegion.plan.cost z ≤ (I.m+1)*((K+1)*C*(ell+1)^j)
  calc
    _ ≤ K*(1+I.m+N)+(graphRegion.plan.cost z+1) := by omega
    _ ≤ K*((I.m+1)*w)+(I.m+1)*w :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (hsize.trans ht)) (hgraph.trans ht)
    _ = _ := by unfold w; ring

-- Sketch: rewrite by source and apply window_replay.
theorem invoke_correct {I : BlockInstance} (d : Problem I) (a : ℕ)
    (X : I.Coord → ℝ) (hX : InRange I d.R X) (xs : List ℕ) (i : ℕ) :
    let ell := scaleBits d.R
    let N := Tape.Installed.installedHierarchyBudget d a
    let W := width ell (a+1)
    let controls : Controls :=
      ((cutSize d.R, gameExponent (a+1), ell, inputDenom ell, 2^W), N)
    let raw := NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head
    let x : Input := (controls, raw, List.ofFn (numerators d X), xs, i)
    ∃ (f : Family (I.n+I.m)) (j : ℕ), j ≤ N ∧
      invoke x = ((1,DriverWords.familyWords f,j),x) ∧
      BinaryReplay.run xs ((approximationSource d a).draw X hX) i =
        (Tape.Installed.familyCuts (some f),i+j) := by
  let ell := scaleBits d.R
  let N := Tape.Installed.installedHierarchyBudget d a
  let W := width ell (a+1)
  let controls : Controls := ((cutSize d.R,gameExponent (a+1),ell,inputDenom ell,2^W),N)
  let raw := NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head
  let x : Input := (controls,raw,List.ofFn (numerators d X),xs,i)
  obtain ⟨f,j,hj,hgraph,hr⟩ := window_replay d a X hX xs i
  refine ⟨f,j,hj,?_,hr⟩
  have hz := source d a X xs i
  change (output x).2 = graphInput (splitGraph I.G) (numerators d X) (cutSize d.R) (a+1)
    ell W (BinaryReplay.window xs i N) 0 at hz
  change (graph (output x).2,x)=((1,DriverWords.familyWords f,j),x)
  rw [hz,hgraph]

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy.Prepare
