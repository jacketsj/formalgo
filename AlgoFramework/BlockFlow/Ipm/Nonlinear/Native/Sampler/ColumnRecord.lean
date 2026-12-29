import BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnHeap
import Engine.NativeRealCopy

/-!
# Physical compact-column metadata publication

The compact heap has already been built. Read its actual root
to obtain the column total, assemble the six natural/real
descriptor words in a contiguous scratch segment, and copy
that segment to the actual descriptor row.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBuild
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl
open Selection (Control workspace outside)

/-- Stored output descriptor, with a real total and five exact
natural-valued geometry/address fields. -/
def RecordRep (R B K n : Nat) (T : ℝ) (t : Memory) : Prop :=
  t.read R=(B:ℝ) ∧ t.read (R+1)=(STLeafStart n:ℝ) ∧
  t.read (R+2)=(STLevels n:ℝ) ∧ t.read (R+3)=(n:ℝ) ∧
  t.read (R+4)=T ∧ t.read (R+5)=(K:ℝ)

def prepareRecord : Selection.Lines :=
  [.move 16 0, .move 17 5, .move 18 6, .move 19 3,
   .literal 10 1, .binary 20 .add 0 10, .move 21 1]

def copyControls (r : Nat) : Selection.Lines :=
  [.literal 22 ((r+16:Nat):ℝ), .move 23 4,
   .literal 24 ((r+22:Nat):ℝ), .literal 25 1]

/-- Read the actual tree total and copy the complete record. -/
def record (r : Nat) : Engine.NativeReal.Code :=
  (((emit prepareRecord r).thenDo (load (r+20) (r+20))).thenDo (emit (copyControls r) r)).thenDo
    (Copy.code (r+22))

-- Sketch: The first seven instructions collect retained metadata
-- and the root address. The native load supplies the actual total.
-- Four further instructions initialize a six-word native copy.
-- Thus the destination receives exactly the six represented
-- descriptor fields without any uncharged assembly.
theorem record_runs (r : Nat) {B K W n R : Nat} {T : ℝ} (s : Control) (t : Memory)
    (h : Inputs s B K W n R) (hL : s 5=(STLeafStart n:ℝ)) (hk : s 6=(STLevels n:ℝ))
    (hroot : t.read (B+1)=T) (hB : r+32≤B) (hR : r+32≤R)
    (ht : (workspace r).Rep s t) :
    ∃ u, (record r).Runs sem t u 43 ∧ RecordRep R B K n T u ∧
      PreservesOutside t u (fun a => (workspace r).contains a ∨ (R≤a ∧ a<R+6)) := by
  obtain ⟨v,hv,hstate,hframe⟩ := emit_runs prepareRecord s r t ht
  have hp : v.read (r+20)=((B+1:Nat):ℝ) := (hstate (20:Fin 32)).trans (by
    simp +decide [prepareRecord,Selection.read_step,Step.target,Step.value,evalOp,h.tree,Nat.cast_add])
  have htotal : v.read (B+1)=T := (hframe _ (outside r _ (by omega))).trans hroot
  let w := v.write (r+20) T
  have hw : (load (r+20) (r+20)).Runs sem v w 1 := by
    simpa only [w,htotal] using load_runs v (r+20) (r+20) (B+1) hp
  have hwframe : PreservesOutside v w (fun a => a=r+20) := PreservesOutside.write v (r+20) T
  let sw : Control := fun j => w.read (r+j.val)
  have hsw : (workspace r).Rep sw w := fun _ => rfl
  have hR' : sw 4=(R:ℝ) := by
    change w.read (r+4)=(R:ℝ)
    exact (hwframe _ (by omega)).trans ((hstate (4:Fin 32)).trans (by
      simp +decide [prepareRecord,Selection.read_step,Step.target,Step.value,h.row]))
  obtain ⟨q,hq,hqstate,hqframe⟩ := emit_runs (copyControls r) sw r w hsw
  have h22 : q.read (r+22)=((r+16:Nat):ℝ) := (hqstate (22:Fin 32)).trans (by
    simp +decide [copyControls,Selection.read_step,Step.target,Step.value])
  have h23 : q.read (r+23)=(R:ℝ) := (hqstate (23:Fin 32)).trans (by
    simp +decide [copyControls,Selection.read_step,Step.target,Step.value,hR'])
  have h24 : q.read (r+24)=((r+16+6:Nat):ℝ) := (hqstate (24:Fin 32)).trans (by
    simp +decide [copyControls,Selection.read_step,Step.target,Step.value]
    ring)
  have h25 : q.read (r+25)=1 := (hqstate (25:Fin 32)).trans (by
    simp +decide [copyControls,Selection.read_step,Step.target,Step.value])
  obtain ⟨u,hu,_,_,_,_,hvals,hrest⟩ := Copy.runs (r+22) (r+16) R 6 q h22 h23 h24 h25
    (by intro a ha hb; unfold Copy.reserved; omega)
    (by intro a ha hb; unfold Copy.reserved; omega) (.inl (by omega))
  have hkeep (j : Nat) (hj : j<6) : q.read (r+16+j)=w.read (r+16+j) := by
    let idx : Fin 32 := ⟨16+j,by omega⟩
    have hv₁ : idx≠22 := by intro he; have := congrArg Fin.val he; simp [idx] at this; omega
    have hv₂ : idx≠23 := by intro he; have := congrArg Fin.val he; simp [idx] at this; omega
    have hv₃ : idx≠24 := by intro he; have := congrArg Fin.val he; simp [idx] at this; omega
    have hv₄ : idx≠25 := by intro he; have := congrArg Fin.val he; simp [idx] at this; omega
    have he : q.read (r+idx.val)=w.read (r+idx.val) := (hqstate idx).trans (by
      simp [copyControls,Selection.read_step,Step.target,hv₁,hv₂,hv₃,hv₄,sw])
    simpa [idx,Nat.add_assoc] using he
  have hc (j : Nat) (hj : j<6) : u.read (R+j)=w.read (r+16+j) := (hvals j hj).trans (hkeep j hj)
  refine ⟨u,((hv.thenDo hw).thenDo hq).thenDo hu,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · have hh := hc 0 (by decide)
      rw [Nat.add_zero,Nat.add_zero] at hh
      exact hh.trans (by
        exact (hwframe _ (by omega)).trans ((hstate (16:Fin 32)).trans (by
          simp +decide [prepareRecord,Selection.read_step,Step.target,Step.value,h.tree])))
    · exact (hc 1 (by decide)).trans (by
        exact (hwframe _ (by omega)).trans ((hstate (17:Fin 32)).trans (by
          simp +decide [prepareRecord,Selection.read_step,Step.target,Step.value,hL])))
    · exact (hc 2 (by decide)).trans (by
        exact (hwframe _ (by omega)).trans ((hstate (18:Fin 32)).trans (by
          simp +decide [prepareRecord,Selection.read_step,Step.target,Step.value,hk])))
    · exact (hc 3 (by decide)).trans (by
        exact (hwframe _ (by omega)).trans ((hstate (19:Fin 32)).trans (by
          simp +decide [prepareRecord,Selection.read_step,Step.target,Step.value,h.count])))
    · exact (hc 4 (by decide)).trans (by simp [w,Tape.write])
    · exact (hc 5 (by decide)).trans (by
        exact (hwframe _ (by omega)).trans ((hstate (21:Fin 32)).trans (by
          simp +decide [prepareRecord,Selection.read_step,Step.target,Step.value,h.keys])))
  · intro a ha
    have hn : ¬(workspace r).contains a := fun h => ha (.inl h)
    have hno : ¬Copy.reserved (r+22) a := by
      intro hh
      apply hn
      change r≤a ∧ a<r+32
      unfold Copy.reserved at hh
      omega
    have hne : a≠r+20 := by intro he; apply hn; change r≤a ∧ a<r+32; omega
    exact (hrest a (fun h => h.elim hno (fun h => ha (.inr h)))).trans
      ((hqframe a hn).trans (((PreservesOutside.write v (r+20) T) a hne).trans (hframe a hn)))

end BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBuild
