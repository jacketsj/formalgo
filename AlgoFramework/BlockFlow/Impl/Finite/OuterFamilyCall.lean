import BlockFlow.Impl.Finite.OuterFamily
import BlockFlow.Impl.Finite.Serialization.Prepared
import BlockFlow.Impl.Sampling.GenerateMeasure

/-! The actual per-family callback prepares one shared rational
sparse record and one shared header, then consumes exactly the
scheduled independent tape and executes the finite retry kernel.
Failed preparation, unsuccessful solver flags, and successful
readout all keep their accumulated preparation charge. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.Independent
open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRoute BlockFlow.Gen.BinaryRounding
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep BlockFlow.Ipm.GridTrim
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open BlockFlow.Impl.Sampling
open scoped ENNReal

variable (P : Input) {Q : Type} {R : Q → Type}

/-- Execute at a present ordered sparse family. The actual returned
header and settings remain retained across the independent draws. -/
def familyM {L : ℕ} (b : P.Setup) (S a : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (rows : Vector (List (Fin (P.n+P.redEdges))) L)
    (bit : Method R (Fin 2)) : Method R (FiniteMeter (Option (PointData P.n P.redEdges P.redEdges))) := do
  let t := P.rationalIndexPlan b
  let z := settingsPlan a (P.familyShape b c L)
  let x := P.rationalInput b t.value q S c.stage rows z.value.param
  let h := prepare x b.ell a z.value
  let prep := (⟨t.cost+3,0,z.cost⟩ : FiniteWork)+h.work
  match h.value with
  | none => pure ⟨none,prep⟩
  | some hdr =>
    let xs ← repeatDraw bit (tapeSize b.ell a z.value)
    let out := preparedRun q x S b.ell a z.value hdr xs
    pure ⟨out.value,prep+⟨4*xs.length+4,0,out.cost⟩⟩

variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
variable (a g S : ℕ) (b : P.Setup) (hb : Setup.Rep P F b) (c : P.FiniteCursor)
variable (q : PointData P.n P.redEdges P.redEdges)
variable (cuts : List (Finset (Fin (P.n+P.redEdges))))
variable (rows : Vector (List (Fin (P.n+P.redEdges))) cuts.length) (hr : Layout.Rows cuts rows)
include hb hr

set_option maxHeartbeats 1000000 in
/-- The actual per-family callback has the finite kernel's conditional
quarter-power failure guarantee. Work attachments leave its output
and finite invariant unchanged. -/
-- Sketch: Preparation always succeeds on rational input; replace its
-- returned header by the verified kernel input. The independent draw
-- law and the per-tape kernel equivalence give the result.
theorem familyM_almost (r : ℕ) (hl : c.left=r+1)
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (hS : sharpGrid P.decisionScale ≤ S) (hW : S ≤ 2^(g*b.ell))
    (hc : P.FamilySparse F hF hcap a S q cuts) (bit : Method R (Fin 2))
    (provide : ∀ j, PMF (R j)) (hbit : bit.interpret provide=PMF.uniformOfFintype (Fin 2)) :
    Almost ((P.familyM b S a c q rows bit).interpret provide)
      (fun z => ∃ p, z.value=some p ∧ P.FiniteLive F hF hcap a g S (FiniteCursor.advance P c r p))
      (ENNReal.ofReal ((1/4:ℝ)^((a+15)*b.ell))) := by
  let x := P.familyInput b S a c q rows
  let u := (settingsPlan a (P.familyShape b c cuts.length)).value
  let h := prepare x b.ell a u
  let prep := (⟨(P.rationalIndexPlan b).cost+3,0,(settingsPlan a (P.familyShape b c cuts.length)).cost⟩ : FiniteWork)+h.work
  obtain ⟨z,hz,_,_,_,_⟩ := BuildRat.build_spec x
  have hh : ∃ hdr, h.value=some hdr := by
    unfold h
    rw [prepare_value,hz]
    exact ⟨_,rfl⟩
  obtain ⟨hdr,hh⟩ := hh
  change Almost ((match h.value with
    | none => pure ⟨none,prep⟩
    | some hdr => do
      let xs ← repeatDraw bit (tapeSize b.ell a u)
      let out := preparedRun q x S b.ell a u hdr xs
      pure ⟨out.value,prep+⟨4*xs.length+4,0,out.cost⟩⟩ :
      Method R (FiniteMeter (Option (PointData P.n P.redEdges P.redEdges)))).interpret provide) _ _
  rw [hh,Method.interpret_bind,repeatDraw_law _ _ hbit]
  let f : List (Fin 2) → FiniteMeter (Option (PointData P.n P.redEdges P.redEdges)) := fun xs =>
    let out := preparedRun q x S b.ell a u hdr xs
    ⟨out.value,prep+⟨4*xs.length+4,0,out.cost⟩⟩
  have hgood := P.familyKernel_almost F hF hcap a g S b hb c q cuts rows hr r hl hs ht hS hW hc
  change Almost ((tapePMF (Law.uniform (Fin 2)) (P.familyTapeSize b a c cuts.length)).map f) _ _
  apply Almost.map
  exact hgood.monoOn (fun xs _ hx => by
    obtain ⟨p,hp,hlive⟩ := hx
    refine ⟨p,?_,hlive⟩
    change (preparedRun q x S b.ell a u hdr xs).value=some p
    rw [preparedRun_eq q x S b.ell a u xs hdr hh]
    exact hp)

end BlockFlow.MaxFlow.Input
