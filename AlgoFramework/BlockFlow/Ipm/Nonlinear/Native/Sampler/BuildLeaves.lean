import BlockFlow.Ipm.Nonlinear.Native.Sampler.BuildAbove
import Engine.NativeRealCopy
import Engine.NativeRealFill

/-!
# Linear materialization of physical leaf values

Copy the actual contiguous weight array into the padded heap's
leaf region, then fill its unused suffix with zero. Both
runtime-sized scans are previously verified native loops and
preserve all other arrays and the persistent build controls.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Build
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl

/-- Slots 0,1,3,4 contain tree base, padded count, leaf count and
source base. Slots 8 through 12 are the reusable copy controls. -/
def copyPrepare : Lines :=
  [.move 8 4, .binary 9 .add 0 1, .binary 10 .add 4 3, .literal 11 1]

/-- The destination cursor retained by Copy becomes the start
of the zero padding scan. The end is base plus twice leaf count. -/
def fillPrepare : Lines :=
  [.move 8 9, .binary 9 .add 0 1, .binary 9 .add 9 1, .literal 10 1, .literal 11 0]

def leaves (r : Nat) : Engine.NativeReal.Code :=
  (((emit copyPrepare r).thenDo (Copy.code (r+8))).thenDo (emit fillPrepare r)).thenDo
    (Fill.code (r+8))

/-- The physical leaf region, including its unused zero padding. -/
def leafCell (B n a : Nat) : Prop :=
  B+STLeafStart n≤a ∧ a<B+2*STLeafStart n

-- Sketch: The weights are copied with the actual indexed native
-- copy loop. Its returned destination cursor begins the padding
-- region. A second actual scan fills precisely that suffix with
-- zero, retaining original weights and every unrelated cell.
theorem leaves_runs (r B n S : Nat) (w : Fin n → ℝ) (s : State) (t : Memory)
    (hb : s 0=(B:ℝ)) (hl : s 1=(STLeafStart n:ℝ)) (hn : s 3=(n:ℝ)) (hs : s 4=(S:ℝ))
    (hB : r+16≤B) (hS : r+16≤S)
    (hdis : S+n≤B ∨ B+treeSpan n≤S)
    (ht : (registers r).Rep s t) (hweights : ∀ j : Fin n, t.read (S+j.val)=w j) :
    ∃ u, (leaves r).Runs sem t u (5*n+3*(STLeafStart n-n)+11) ∧
      (∀ j<STLeafStart n, u.read (nodeAddr B (STLevels n) j)=STLeafVal n w j) ∧
      u.read r=(B:ℝ) ∧ u.read (r+1)=(STLeafStart n:ℝ) ∧
      PreservesOutside t u (fun a => (registers r).contains a ∨ leafCell B n a) := by
  let L := STLeafStart n
  let D := B+L
  have hnL : n<L := n_lt_STLeafStart n
  obtain ⟨v,hv,hprep,hframe⟩ := emit_runs copyPrepare s r t ht
  have h8 : v.read (r+8)=(S:ℝ) := (hprep (8:Fin 16)).trans (by
    simp +decide [copyPrepare,Descend.read_step,Step.target,Step.value,hs])
  have h9 : v.read (r+9)=(D:ℝ) := (hprep (9:Fin 16)).trans (by
    simp +decide [copyPrepare,Descend.read_step,Step.target,Step.value,evalOp,hb,hl,D,L,Nat.cast_add])
  have h10 : v.read (r+10)=((S+n:Nat):ℝ) := (hprep (10:Fin 16)).trans (by
    simp +decide [copyPrepare,Descend.read_step,Step.target,Step.value,evalOp,hs,hn,Nat.cast_add])
  have h11 : v.read (r+11)=1 := (hprep (11:Fin 16)).trans (by
    simp +decide [copyPrepare,Descend.read_step,Step.target,Step.value])
  have hS' : ∀ a, S≤a → a<S+n → ¬Copy.reserved (r+8) a := by
    intro a ha _
    unfold Copy.reserved
    omega
  have hD' : ∀ a, D≤a → a<D+n → ¬Copy.reserved (r+8) a := by
    intro a ha _
    unfold Copy.reserved D at *
    omega
  have hdis' : S+n≤D ∨ D+n≤S := by
    unfold treeSpan at hdis
    unfold D L
    omega
  obtain ⟨q,hq,_,hdone,_,_,hcopy,hcopyframe⟩ :=
    Copy.runs (r+8) S D n v h8 h9 h10 h11 hS' hD' hdis'
  have hbaseQ : q.read r=(B:ℝ) := by
    rw [hcopyframe _ (by
      unfold Copy.reserved D
      omega)]
    exact (hprep (0:Fin 16)).trans (by
      simp +decide [copyPrepare,Descend.read_step,Step.target,Step.value,hb])
  have hlQ : q.read (r+1)=(L:ℝ) := by
    rw [hcopyframe _ (by
      unfold Copy.reserved D
      omega)]
    exact (hprep (1:Fin 16)).trans (by
      simp +decide [copyPrepare,Descend.read_step,Step.target,Step.value,hl,L])
  let sQ : State := fun j => q.read (r+j.val)
  have hQ : (registers r).Rep sQ q := fun _ => rfl
  obtain ⟨z,hz,hzstate,hrest⟩ := emit_runs fillPrepare sQ r q hQ
  have hcursor : z.read (r+8)=((D+n:Nat):ℝ) := (hzstate (8:Fin 16)).trans (by
    simp +decide [fillPrepare,Descend.read_step,Step.target,Step.value,sQ,hdone])
  have hend : z.read (r+9)=(((D+n)+(L-n):Nat):ℝ) := (hzstate (9:Fin 16)).trans (by
    have hh : D+n+(L-n)=B+L+L := by unfold D; omega
    rw [hh]
    simp +decide [fillPrepare,Descend.read_step,Step.target,Step.value,evalOp,sQ,hbaseQ,hlQ,Nat.cast_add])
  have hone : z.read (r+10)=1 := (hzstate (10:Fin 16)).trans (by
    simp +decide [fillPrepare,Descend.read_step,Step.target,Step.value])
  have hzero : z.read (r+11)=0 := (hzstate (11:Fin 16)).trans (by
    simp +decide [fillPrepare,Descend.read_step,Step.target,Step.value])
  obtain ⟨u,hu,_,_,_,_,hfill,hfillframe⟩ := Fill.runs (r+8) (D+n) (L-n) z hcursor hend hone
    (by intro a ha _; unfold Fill.reserved D at *; omega)
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · simpa only [leaves,show copyPrepare.length=4 by rfl,show fillPrepare.length=5 by rfl,L,
      show 4+(5*n+1)+5+(3*(STLeafStart n-n)+1)=5*n+3*(STLeafStart n-n)+11 by omega]
      using ((hv.thenDo hq).thenDo hz).thenDo hu
  · intro j hj
    have haj : nodeAddr B (STLevels n) j=D+j := by unfold nodeAddr D L STLeafStart; omega
    rw [haj]
    by_cases hjn : j<n
    · rw [STLeafVal,dif_pos hjn,hfillframe _ (by unfold Fill.reserved D; omega),
        hrest _ (bank_outside r _ (by unfold D; omega)),hcopy j hjn,
        hframe _ (bank_outside r _ (by omega))]
      exact hweights ⟨j,hjn⟩
    · have hpad := hfill (j-n) (by omega)
      rw [show D+n+(j-n)=D+j by omega,hzero] at hpad
      rwa [STLeafVal,dif_neg hjn]
  · rw [hfillframe _ (by unfold Fill.reserved D; omega)]
    exact (hzstate (0:Fin 16)).trans (by
      simp +decide [fillPrepare,Descend.read_step,Step.target,Step.value,sQ,hbaseQ])
  · rw [hfillframe _ (by unfold Fill.reserved D; omega)]
    exact (hzstate (1:Fin 16)).trans (by
      simp +decide [fillPrepare,Descend.read_step,Step.target,Step.value,sQ,hlQ,L])
  · intro a ha
    have hbank : ¬(registers r).contains a := fun h => ha (.inl h)
    have hl' : ¬leafCell B n a := fun h => ha (.inr h)
    apply (hfillframe a ?_).trans ((hrest a hbank).trans ((hcopyframe a ?_).trans (hframe a hbank)))
    · rintro (h | h)
      · apply hbank
        change r≤a ∧ a<r+16
        unfold Fill.reserved at h
        omega
      · apply hl'
        unfold leafCell
        unfold D L at *
        omega
    · rintro (h | h)
      · apply hbank
        change r≤a ∧ a<r+16
        unfold Copy.reserved at h
        omega
      · apply hl'
        unfold leafCell
        unfold D L at *
        omega

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Build
