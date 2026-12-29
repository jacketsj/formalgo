import BlockFlow.MaxFlow.Public.Measure
import MachineKit.FixedPolynomialWork

/-! # Construct all storage dimensions on the small machine

All four coefficients are fixed when the program is compiled.
The measured graph determines both exponents' bases. Retain the
output decoder parameters while executing the binary machine.
-/
namespace BlockFlow.MaxFlow.Public
open Engine Engine.Library MachineKit.Control Formalgo Formalgo.Lib.IR

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 16384

namespace Schedule

def payload (x : Raw) := 3 * Pack.count x.1 + 8 + x.2.length

def scheduled (R r D j : ℕ) (f : Measure.Frame) : Job × Meta :=
  let W := R*f.1^r
  let L := D*f.1^j
  ((L,(Pack.count f.2.2.1+1)*L,W,f.2.2),L,payload f.2.2,f.2.1)

noncomputable def start := verified_moving_action(fun f : Measure.Frame => (f.1,f))
noncomputable def swap := verified_moving_action(fun z : ℕ × Measure.Frame => (z.2.1,z.1,z.2.2))
noncomputable def finish := verified_moving_action(fun z : ℕ × ℕ × ℕ × Raw =>
  ((z.1,(Pack.count z.2.2.2.1+1)*z.1,z.2.1,z.2.2.2),z.1,payload z.2.2.2,z.2.2.1))

noncomputable def monomial (C d : ℕ) : VerifiedRegion (fun v : ℕ => C*v^d) :=
  (VerifiedRegion.fixedPower d).thenDo (VerifiedRegion.fixedScale C)

noncomputable def region (R r D j : ℕ) : VerifiedRegion (fun x => scheduled R r D j (Measure.measure x)) :=
  ((((Measure.region.thenDo start).thenDo ((monomial R r).first Measure.Frame)).thenDo swap).thenDo
    ((monomial D j).first (ℕ × ℕ × Raw))).thenDo finish

theorem fee (C d v : ℕ) : (monomial C d).plan.cost v ≤ C+d+4 := by
  change (VerifiedRegion.fixedPowerKeep d).plan.cost v+1+
    ((VerifiedRegion.fixedScaleKeep C).plan.cost (v^d)+1) ≤ _
  rw [VerifiedRegion.fixedPowerKeep_cost]
  have := VerifiedRegion.fixedScaleKeep_cost C (v^d)
  omega

theorem cost (R r D j : ℕ) (P : Input) (xs : List (Fin 2)) :
    (region R r D j).plan.cost (raw P xs) ≤
      2*P.m + 6*(Pack.labelBits P+1) + (R+r+D+j+31) := by
  let x := raw P xs
  let v := (Measure.measure x).1
  change Measure.region.plan.cost x+1+(monomial R r).plan.cost v+1+
    (monomial D j).plan.cost v+1 ≤ _
  have h := Measure.cost P xs
  change Measure.region.plan.cost x ≤ _ at h
  have := fee R r v
  have := fee D j v
  omega

end Schedule
end BlockFlow.MaxFlow.Public
