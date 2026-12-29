import BlockFlow.Impl.Finite.StageWords.Controller.ReadoutRegion

/-! Compiled accepted readout and its explicit output width
check. A rejected solver result discards its transient arrays
and retains the full already consumed tape offset. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

/-- The words needed after retry are the retained point state,
family CSR, numerical parameters and the scalar solver grid.
The bulky solver header can be consumed by the actual solve. -/
abbrev RetryView := Configured × (List ℕ × List ℕ) × BlockFlow.Impl.Settings.Words.Param × ℕ
abbrev SolvedView := RetryView × (Engine.FixedGrid.Storage.Dynamic × ℕ)
def retryView (x : RetryFrame) : RetryView :=
  ((x.1.1.1.1,atIndex x.1.1.1.2 (x.1.1.1.2.2.2+tapeSize x.1)),x.1.1.2,x.1.2.1,x.2.1.2.1.1)
def viewInput (x : SolvedView) : Readout.Input := (x.1.1.2.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2.1)
def viewTail (x : SolvedView) : ReadoutTail :=
  (x.1.1.2,pointBits (a x.1.1) (ell x.1.1) (g x.1.1),C x.1.1)
def afterView (x : SolvedView) : Refined :=
  if x.2.2=1 then
    let p := Readout.output (viewInput x)
    if pointFlag p (pointCap x.1.1) then (withPoint x.1.1.2 p,1) else failed x.1.1.2
  else failed x.1.1.2

-- Sketch: The only scalar read from the final header is its
-- grid. The original remaining state already has the complete
-- consumed numerical digit offset.
theorem afterView_eq (x : SolvedFrame) : afterView (retryView x.1,x.2)=afterRetry x.1 x.2 := by
  rfl


end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
