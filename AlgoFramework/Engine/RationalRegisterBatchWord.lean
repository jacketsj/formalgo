import Engine.RationalRegisterBatch

/-! The reusable scratch-register batch has one immutable tape and
source frame, one mutable register bank, and a fixed-width result
table. A caller supplies only local field-selection and observation
size lemmas. The arithmetic and both loop bounds are checked here. -/

namespace Engine.RationalWords.RegisterBatch
open MachineKit.Control

variable {P R B : Type} [Inhabited R] [Layout P] [Layout R] [Layout (List R)]
    [Layout.RowForm R] [Layout B] [Layout (List B)] [Layout.RowForm B]
variable (nt nr : Nat) (field : P → R → Nat → Words) (observe : Registers.Acc → B)

/-- A raw row field is obtained from the represented immutable frame.
No precomputed arithmetic is needed in the source row. -/
def FieldBound : Prop := ∀ {M : Nat} {p : P} {r : R}, 1 < M → SizeOK M p → SizeOK M r →
  ∀ i, SizeOK M (field p r i)

/-- The fixed-width observation uses only the completed register bank. -/
def ObservationBound : Prop := ∀ {M : Nat} {a : Registers.Acc}, 1 < M → SizeOK M a → SizeOK M (observe a)

def DefaultBound : Prop := ∀ {M : Nat}, 1 < M → SizeOK M (default : R)

private def liveInvariant (m i : Nat) (z : State P R B) : Prop :=
  SizeOK m z.1.1 ∧ SizeOK (2*m+2) z.1.2 ∧ z.2 < m+i

private theorem invariant_start {m : Nat} {z : State P R B} (h : SizeOK m z) :
    liveInvariant m 0 z := by
  obtain ⟨hstate, hi⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hparam,hbuf⟩ := SizeOK.pair_iff.mp hstate
  exact ⟨hparam,hbuf.widen (by omega),by simpa using SizeOK.nat_iff.mp hi⟩

private theorem invariant_step (hf : FieldBound field) (ho : ObservationBound observe)
    (hd : DefaultBound (R := R)) {m i : Nat} {z : State P R B} (h : liveInvariant m i z) :
    liveInvariant m (i+1) (Engine.IndexedController.next (step nt nr field observe) z) := by
  let M := 2*m+2
  have hm : 1 < M := by unfold M; omega
  have henv := (SizeOK.pair_iff.mp h.1).1
  obtain ⟨hcap,hp⟩ := SizeOK.pair_iff.mp henv
  have hc := SizeOK.nat_iff.mp hcap
  have hp' := (SizeOK.pair_iff.mp hp).1
  have hheaders := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hp).2).2
  have hcap' : Guard.cap z.1.1.1.1 < M := max_lt hm (hc.trans_le (by unfold M; omega))
  obtain ⟨hregs,hout⟩ := SizeOK.pair_iff.mp h.2.1
  have hrow : SizeOK M (header z.1.1.1 z.2) :=
    SizeOK.rowGet (hheaders.widen (by unfold M; omega)) (hd hm)
  have hload := Registers.load_size nr (fun a : P×R => field a.1 a.2)
    (loadInput z.1.1 z.1.2.1 z.2) hregs (hf hm (hp'.widen (by omega)) hrow)
  have hinit : SizeOK M (registerInput nt nr field z.1.1 z.1.2.1 z.2).2 :=
    SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hm,hload⟩
  have hrun := Registers.output_size (registerInput nt nr field z.1.1 z.1.2.1 z.2) hcap' hinit
  have hobs := ho hm hrun
  refine ⟨h.1,SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp hrun).2,SizeOK.rowSet hout hobs⟩,?_⟩
  have hi := h.2.2
  change z.2+1 < m+(i+1)
  omega

private def envelope : Envelope where
  eval m i := 2*m+2+i
  mono hm hi := by omega
  covers _ _ := by omega
  small := by
    intro A _ f g hf hg
    letI := hf; letI := hg
    infer_instance

private theorem invariant_fits {m i : Nat} {z : State P R B} (h : liveInvariant m i z) :
    SizeOK (envelope.eval m i) z := by
  change SizeOK (2*m+2+i) z
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨h.1.widen (by omega),h.2.1.widen (by omega)⟩,
    SizeOK.nat_iff.mpr (by have hi := h.2.2; omega)⟩

def bound (hf : FieldBound field) (ho : ObservationBound observe) (hd : DefaultBound (R := R)) :
    IterationBound (body nt nr field observe) where
  cap := envelope
  inv := liveInvariant
  start := invariant_start
  step := by
    intro m i x y j hi hr
    obtain ⟨rfl,rfl⟩ := hr
    exact invariant_step nt nr field observe hf ho hd hi
  fits _ := invariant_fits

noncomputable def nextTree : InvariantProgram (nextPlan nt nr field observe).kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _) (.infer _)) (.infer _))
    (Registers.cachedTree.first (SavedRun P R B))) (.infer _)

noncomputable def tree (hf : FieldBound field) (ho : ObservationBound observe) (hd : DefaultBound (R := R)) :
    InvariantProgram (controller nt nr field observe) :=
  .thenDo (.thenDo (.infer _) (.loop (fun z => z.2 < z.1.1.1.2.2.1)
    (bound nt nr field observe hf ho hd) (.expand (expansion nt nr field observe)
      (nextTree nt nr field observe)))) (.infer _)

variable [Inhabited B] (instrAt : Nat → Registers.Instruction)

noncomputable def buildTree (hf : FieldBound field) (ho : ObservationBound observe)
    (hd : DefaultBound (R := R)) : InvariantProgram (buildPlan nt nr field observe instrAt).kernel :=
  .thenDo (.infer _) (tree nt nr field observe hf ho hd)

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 1000000 in
-- Infer growth through the cap and count projections of the nested frame.
/-- The public work expression is polynomial in the represented cap
and explicit row count. It is independent of source field values. -/
theorem buildGrowth [Formalgo.Code P Nat] [Formalgo.Code R Nat] :
    Growth (buildWork (P := P) (R := R) nt nr) := by
  unfold buildWork Guard.work Guard.cap
  dsimp only
  infer_instance

end Engine.RationalWords.RegisterBatch
