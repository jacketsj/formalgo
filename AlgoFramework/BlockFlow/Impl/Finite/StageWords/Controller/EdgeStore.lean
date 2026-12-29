import BlockFlow.Impl.Finite.StageWords.Controller.BuilderRowCall
import MachineKit.VerifiedMoving
import MachineKit.MobileRecode

/-! A wide flat edge record is stored through its packed payload
view. Each constant-size scalar/rational field store is an
independently compiled region. The complete row replacement
uses the existing exact packed-row law and no array scan. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows.EdgeStore
open Engine Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.BuildWords.BuilderFrame (Edge)

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Input := List Edge × ℕ × Edge
abbrev View := (ℕ × List ℕ) × ℕ × Edge
abbrev Retained := ℕ × ℕ × Edge
abbrev NatIn := List ℕ × ℕ × ℕ
abbrev RatIn := List ℕ × ℕ × Words

def inputView (x : Input) : View := (rows x.1,x.2)
def update (x : Input) := x.1.set x.2.1 x.2.2
def rawUpdate (z : View) := (z.1.1,Row.write z.1.2 (z.2.1*24) z.2.2)

noncomputable def natRegion := verified_moving_action(fun z : NatIn=>z.1.set z.2.1 z.2.2)
noncomputable def ratRegion : VerifiedRegion (fun z : RatIn=>Row.write z.1 z.2.1 z.2.2) :=
  (verified_moving_action(fun z : RatIn=>((z.1.set z.2.1 z.2.2.1.1).set (z.2.1+1) z.2.2.1.2).set (z.2.1+2) z.2.2.2)).congr
    (fun z=>by simp [Row.write,Layout.width,Nat.add_assoc])
noncomputable def finish := verified_moving_action(fun z : List ℕ × Retained=>((z.2.1,z.1),z.2.2))
noncomputable def prep0 := verified_moving_action(fun z : View=>
  ((z.1.2,z.2.1*24+0,z.2.2.1),z.1.1,z.2.1,z.2.2))
noncomputable def store0 := (prep0.thenDo (natRegion.first Retained)).thenDo finish
noncomputable def prep1 := verified_moving_action(fun z : View=>
  ((z.1.2,z.2.1*24+1,z.2.2.2.1),z.1.1,z.2.1,z.2.2))
noncomputable def store1 := (prep1.thenDo (natRegion.first Retained)).thenDo finish
noncomputable def prep2 := verified_moving_action(fun z : View=>
  ((z.1.2,z.2.1*24+2,z.2.2.2.2.1),z.1.1,z.2.1,z.2.2))
noncomputable def store2 := (prep2.thenDo (natRegion.first Retained)).thenDo finish
noncomputable def prep3 := verified_moving_action(fun z : View=>
  ((z.1.2,z.2.1*24+3,z.2.2.2.2.2.1),z.1.1,z.2.1,z.2.2))
noncomputable def store3 := (prep3.thenDo (ratRegion.first Retained)).thenDo finish
noncomputable def prep4 := verified_moving_action(fun z : View=>
  ((z.1.2,z.2.1*24+6,z.2.2.2.2.2.2.1),z.1.1,z.2.1,z.2.2))
noncomputable def store4 := (prep4.thenDo (ratRegion.first Retained)).thenDo finish
noncomputable def prep5 := verified_moving_action(fun z : View=>
  ((z.1.2,z.2.1*24+9,z.2.2.2.2.2.2.2.1),z.1.1,z.2.1,z.2.2))
noncomputable def store5 := (prep5.thenDo (ratRegion.first Retained)).thenDo finish
noncomputable def prep6 := verified_moving_action(fun z : View=>
  ((z.1.2,z.2.1*24+12,z.2.2.2.2.2.2.2.2.1),z.1.1,z.2.1,z.2.2))
noncomputable def store6 := (prep6.thenDo (ratRegion.first Retained)).thenDo finish
noncomputable def prep7 := verified_moving_action(fun z : View=>
  ((z.1.2,z.2.1*24+15,z.2.2.2.2.2.2.2.2.2.1),z.1.1,z.2.1,z.2.2))
noncomputable def store7 := (prep7.thenDo (ratRegion.first Retained)).thenDo finish
noncomputable def prep8 := verified_moving_action(fun z : View=>
  ((z.1.2,z.2.1*24+18,z.2.2.2.2.2.2.2.2.2.2.1),z.1.1,z.2.1,z.2.2))
noncomputable def store8 := (prep8.thenDo (ratRegion.first Retained)).thenDo finish
noncomputable def prep9 := verified_moving_action(fun z : View=>
  ((z.1.2,z.2.1*24+21,z.2.2.2.2.2.2.2.2.2.2.2),z.1.1,z.2.1,z.2.2))
noncomputable def store9 := (prep9.thenDo (ratRegion.first Retained)).thenDo finish
noncomputable def expose := verified_moving_action(fun z : View=>z.1)
noncomputable def region : VerifiedRegion rawUpdate :=
  ((((((((((store0.thenDo store1).thenDo store2).thenDo store3).thenDo store4).thenDo store5).thenDo
    store6).thenDo store7).thenDo store8).thenDo store9).thenDo expose).congr
      (fun z=>by rfl)

-- Sketch: The actual raw replacement has ten fixed-size
-- retained field stores and one final projection. Their total
-- abstract charge is a fixed constant.
theorem expansion : Kernel.Expansion (Kernel.act rawUpdate) region.plan.kernel 31 where
  run := by
    intro x y k h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨_,j,hj,rfl,hcost⟩ := region.plan.correct x
    exact ⟨j,hj,hcost⟩

-- Sketch: The row array already uses this raw packed layout,
-- and the generic replacement theorem supplies exact equality.
theorem recode : Kernel.Recode inputView rows (Kernel.act update) (Kernel.act rawUpdate) :=
  Kernel.Recode.action _ _ _ _ (fun z=>by
    unfold inputView update rawUpdate
    rw [Row.replace]
    rfl)

def plan : Algorithm update := Algorithm.act _
noncomputable def code : Mobile plan.kernel region.limit :=
  (region.code.expandSource expansion).recodeLayout recode ⟨fun _=>rfl,fun _=>rfl⟩ ⟨fun _=>rfl,fun _=>rfl⟩

end BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows.EdgeStore
