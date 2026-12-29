import BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatchPrep

/-!
# Advance the physical sparse column allocation cursor

Read the new descriptor's actual padded leaf count, double it
to obtain the next heap reservation, and increment the source
and output row cursors. The retained end offset becomes the
next column's starting offset.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl BlockFlow.Ipm.Nonlinear.Cache

def advanceLines : Sampler.Lines :=
  [.binary 12 .mul 12 9, .binary 5 .add 5 12, .binary 1 .add 1 7,
   .literal 13 6, .binary 4 .add 4 13, .move 6 10, .binary 0 .sub 0 7]

/-- The two preparatory instructions physically read the padded
leaf count from the just-built metadata row. -/
def advance (r : Nat) : Engine.NativeReal.Code :=
  ((binary .add (r+11) (r+4) (r+7)).thenDo (load (r+12) (r+11))).thenDo
    (emit advanceLines r)

-- Sketch: The actual row's leaf-count word determines its
-- reserved heap span. Two preparatory operations read that
-- scalar, and seven local operations advance every cursor.
theorem advance_runs (r : Nat) {p q : Nat} (a : Layout) (cols : Fin p → ColumnTree ℝ q)
    (j : Fin p) (t : Memory) (h : Ready r a cols j.val t)
    (he : t.read (r+10)=(volume cols (j.val+1):ℝ))
    (hwidth : t.read (a.table+6*j.val+1)=(STLeafStart (cols j).len:ℝ))
    (hR : r+48 ≤ a.table) :
    ∃ u, (advance r).Runs sem t u 9 ∧ Ready r a cols (j.val+1) u ∧
      PreservesOutside t u (registers r).contains := by
  let R := a.table+6*j.val+1
  have hsum : evalOp .add (t.read (r+4)) (t.read (r+7))=(R:ℝ) := by
    simp [evalOp,h.row,h.one,R,Nat.cast_add]
  let v := t.write (r+11) (R:ℝ)
  have hv : (binary .add (r+11) (r+4) (r+7)).Runs sem t v 1 := by
    simpa only [v,hsum] using binary_runs t .add (r+11) (r+4) (r+7)
  have hp : v.read (r+11)=(R:ℝ) := by simp [v,Tape.write]
  have hw : v.read R=(STLeafStart (cols j).len:ℝ) :=
    (PreservesOutside.write t (r+11) _ R (by unfold R; omega)).trans hwidth
  let w := v.write (r+12) (STLeafStart (cols j).len:ℝ)
  have hload : (load (r+12) (r+11)).Runs sem v w 1 := by
    simpa only [w,hw] using load_runs v (r+12) (r+11) R hp
  have hframe : ∀ a, a≠r+11 → a≠r+12 → w.read a=t.read a := fun k h₁ h₂ =>
    (PreservesOutside.write v (r+12) _ _ h₂).trans (PreservesOutside.write t (r+11) _ _ h₁)
  have hready := h.keep (fun k hk => hframe _ (by omega) (by omega))
  let s : State := fun k => w.read (r+k.val)
  have hs : (registers r).Rep s w := fun _ => rfl
  obtain ⟨u,hu,hstate,hrest⟩ := emit_runs advanceLines s r w hs
  have h₀ : s 0=((p-j.val:Nat):ℝ) := hready.remaining
  have h₁ : s 1=((a.ends+j.val:Nat):ℝ) := hready.endPtr
  have h₂ : s 2=(a.keys:ℝ) := hready.keys
  have h₃ : s 3=(a.weights:ℝ) := hready.weights
  have h₄ : s 4=((a.table+6*j.val:Nat):ℝ) := hready.row
  have h₅ : s 5=((a.heaps+span cols j.val:Nat):ℝ) := hready.heap
  have h₇ : s 7=1 := hready.one
  have h₈ : s 8=0 := hready.zero
  have h₉ : s 9=2 := hready.two
  have h₁₀ : s 10=(volume cols (j.val+1):ℝ) := (hframe _ (by omega) (by omega)).trans he
  have h₁₂ : s 12=(STLeafStart (cols j).len:ℝ) := by simp [s,w,Tape.write]
  have hspan : span cols (j.val+1)=span cols j.val+treeSpan (cols j).len :=
    prefix_succ (fun j => treeSpan (cols j).len) j
  have hrem : p-j.val=p-(j.val+1)+1 := by have := j.isLt; omega
  have hnew : Ready r a cols (j.val+1) u := by
    refine ⟨(hstate (0:Fin 16)).trans ?_,(hstate (1:Fin 16)).trans ?_,
      (hstate (2:Fin 16)).trans ?_,(hstate (3:Fin 16)).trans ?_,
      (hstate (4:Fin 16)).trans ?_,(hstate (5:Fin 16)).trans ?_,
      (hstate (6:Fin 16)).trans ?_,(hstate (7:Fin 16)).trans ?_,
      (hstate (8:Fin 16)).trans ?_,(hstate (9:Fin 16)).trans ?_⟩ <;>
      simp +decide [advanceLines,Descend.read_step,Step.target,Step.value,evalOp,
        h₀,h₁,h₂,h₃,h₄,h₅,h₇,h₈,h₉,h₁₀,h₁₂,hspan,hrem,treeSpan,
        Nat.cast_add,Nat.cast_mul] <;> ring
  exact ⟨u,(hv.thenDo hload).thenDo hu,hnew,fun k hk =>
    (hrest k hk).trans (hframe k
      (by intro he; apply hk; change r ≤ k ∧ k<r+16; omega)
      (by intro he; apply hk; change r ≤ k ∧ k<r+16; omega))⟩

end BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
