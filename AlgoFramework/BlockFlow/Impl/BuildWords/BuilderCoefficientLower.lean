import BlockFlow.Impl.BuildWords.BuilderCoefficients
import Engine.ExpansionControl

/-! Lower the three-way coefficient field selection as a checked
branch at each row write. The original pure indexed fill is preserved
with a fixed factor-three expansion. This avoids duplicating the
large product-valued conditional in every packed output word. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

abbrev CoefState := (Input × Service.Reply) × List CoefficientBatch.Row
abbrev CoefCursor := CoefState × Nat

def coefUpdate (s : CoefState) (i : Nat) : CoefState :=
  (s.1,s.2.set i (coefRow s.1.1 i))

def flowWrite (s : CoefCursor) : CoefCursor :=
  ((s.1.1,s.1.2.set s.2 (flowFields s.1.1.1 s.2)),s.2+1)
def slackWrite (s : CoefCursor) : CoefCursor :=
  ((s.1.1,s.1.2.set s.2 (slackFields s.1.1.1 (s.2-m s.1.1.1))),s.2+1)
def loadWrite (s : CoefCursor) : CoefCursor :=
  ((s.1.1,s.1.2.set s.2 (loadFields s.1.1.1 (s.2-m s.1.1.1-m s.1.1.1))),s.2+1)

def coefBody : Kernel CoefCursor CoefCursor :=
  Kernel.branch (fun s => s.2 < m s.1.1.1) (Kernel.act flowWrite)
    (Kernel.branch (fun s => s.2-m s.1.1.1 < m s.1.1.1) (Kernel.act slackWrite) (Kernel.act loadWrite))

theorem coefBody_expand :
    Kernel.Expansion (Kernel.act (fun s : CoefCursor => (coefUpdate s.1 s.2,s.2+1))) coefBody 3 := by
  constructor
  intro x y k h
  rcases h with ⟨rfl,rfl⟩
  by_cases h₁ : x.2 < m x.1.1.1
  · refine ⟨2,Or.inl ⟨h₁,1,⟨?_,rfl⟩,rfl⟩,by decide⟩
    simp [coefUpdate,coefRow,flowWrite,h₁]
  · by_cases h₂ : x.2-m x.1.1.1 < m x.1.1.1
    · refine ⟨3,Or.inr ⟨h₁,2,Or.inl ⟨h₂,1,⟨?_,rfl⟩,rfl⟩,rfl⟩,by decide⟩
      simp [coefUpdate,coefRow,slackWrite,h₁,h₂]
    · refine ⟨3,Or.inr ⟨h₁,2,Or.inr ⟨h₂,1,⟨?_,rfl⟩,rfl⟩,rfl⟩,by decide⟩
      simp [coefUpdate,coefRow,loadWrite,h₁,h₂]

def coefLength (z : Input × Service.Reply) := N z.1
def coefResult (z : CoefState) : CoefficientBatch.Env × CoefSaved :=
  ((C z.1.1,z.1.2.2.1,N z.1.1,z.2),z.1.1,z.1.2.1)

def coefPrepLower : Kernel (Input × Service.Reply) (CoefficientBatch.Env × CoefSaved) :=
  (((Kernel.allocateRows CoefficientBatch.Row coefLength).thenDo
    (Kernel.rangeLoop (fun z : CoefState => coefLength z.1) coefBody))).thenDo (Kernel.act coefResult)

theorem coefPrep_expand : Kernel.Expansion coefPrepare.kernel coefPrepLower 3 := by
  have e := coefBody_expand.loop (fun z : CoefCursor => z.2 < coefLength z.1.1)
  have er : Kernel.Expansion
      (Kernel.forRange (fun z : CoefState => coefLength z.1) coefUpdate)
      (Kernel.rangeLoop (fun z : CoefState => coefLength z.1) coefBody) 3 := by
    unfold Kernel.forRange Kernel.rangeLoop Kernel.withCounter
    exact (Kernel.Expansion.refl _).thenDo (e.thenDo (Kernel.Expansion.refl _))
  change Kernel.Expansion
    (((Kernel.allocateRows CoefficientBatch.Row coefLength).thenDo
      (Kernel.forRange (fun z : CoefState => coefLength z.1) coefUpdate)).thenDo (Kernel.act coefResult))
      coefPrepLower 3
  exact ((Kernel.Expansion.refl _).thenDo er).thenDo (Kernel.Expansion.refl _)

-- The expanded body is a retained fixed-width row update.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def coefPrepTree : InvariantProgram coefPrepare.kernel :=
  .expand coefPrep_expand (.infer coefPrepLower)

end BlockFlow.Impl.BuildWords.BuilderFrame
