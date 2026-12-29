import Engine.Library.CSRMapLeadingCost
import Engine.Library.CSRMapLeadingPhysical
import MachineKit.QuoteInvariantProgram
import Engine.WordMetricRows

/-! Specialize the checked leading-cell transformation to record
indices. A leading (0,0) marks the reset; actual stored indices carry
tag one. The original index CSR is retained. -/

namespace Engine.Library.CSRLeadingEvents
open Engine Engine.Library MachineKit.Control

abbrev Input := CSRMapLeading.Table Nat
abbrev Event := Nat × Nat
abbrev Output := Input × CSRMapLeading.Table Event

def transform (i : Nat) : Event := (1,i)
def leading : Event := (0,0)

def output (x : Input) : Output := CSRMapLeading.output transform leading x
def plan : Algorithm output := CSRMapLeadingPhysical.plan transform leading
def work := CSRMapLeading.work (A := Nat)

theorem solves : plan.kernel.Solves (fun x y => y=output x) work :=
  CSRMapLeadingPhysical.solves transform leading

instance : Growth work := by
  refine ⟨⟨50,2,fun x => ?_⟩⟩
  let T := Formalgo.Lib.IR.inputMetric x+2
  have hT : 2≤T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hr : x.1.length≤T := ((WordMetric.list_iff _ _).mp hx.1).1.trans (by unfold T; omega)
  have hp : x.2.length≤T := ((WordMetric.list_iff _ _).mp hx.2).1.trans (by unfold T; omega)
  have hv : CSRMapLeading.volume x≤T*T := (CSRMapLeading.volume_le x).trans (Nat.mul_le_mul hr hp)
  unfold work
  rw [CSRMapLeading.work_eq]
  change 3*CSRMapLeading.volume x+16*x.1.length+20≤_
  calc
    _ ≤ 3*(T*T)+16*T+20 := by gcongr
    _ ≤ _ := by
      have hp₁ : T≤T^2 := by simpa using Nat.pow_le_pow_right (show 1≤T by omega) (by decide : 1≤2)
      have hp₀ : 1≤T^2 := Nat.pow_pos (by omega)
      change _≤50*T^2
      nlinarith

noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 8000000 in
-- Compile the nested retained index-only fill; no numeric arithmetic occurs here.
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

theorem output_encode (rs : List (List Nat)) :
    output (Engine.Segments.encode rs) =
      (Engine.Segments.encode rs,Engine.Segments.encode (CSRMapLeading.rows transform leading rs)) :=
  CSRMapLeading.output_encode transform leading rs

end Engine.Library.CSRLeadingEvents
