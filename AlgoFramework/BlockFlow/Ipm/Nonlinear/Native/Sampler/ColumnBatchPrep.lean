import BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatchLayout

/-!
# Actual source cursor and column input preparation

The outer sixteen cells retain the cumulative source offset,
descriptor cursor and heap allocation cursor. A single end-table
load and five local instructions form the selected compact
column's actual input bank.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Ipm.Nonlinear.Cache

abbrev WideState := Bank 48
def workspace (r : Nat) : Segment := LocalCode.segment r 48

/-- Runtime cursor at the beginning of the j-th sparse column. -/
structure Ready {p q : Nat} (r : Nat) (a : Layout) (cols : Fin p → ColumnTree ℝ q)
    (j : Nat) (t : Memory) : Prop where
  remaining : t.read r=((p-j:Nat):ℝ)
  endPtr : t.read (r+1)=((a.ends+j:Nat):ℝ)
  keys : t.read (r+2)=(a.keys:ℝ)
  weights : t.read (r+3)=(a.weights:ℝ)
  row : t.read (r+4)=((a.table+6*j:Nat):ℝ)
  heap : t.read (r+5)=((a.heaps+span cols j:Nat):ℝ)
  offset : t.read (r+6)=(volume cols j:ℝ)
  one : t.read (r+7)=1
  zero : t.read (r+8)=0
  two : t.read (r+9)=2

-- Sketch: The ten persistent outer cells retain their cursor
-- interpretation when a fragment changes only other addresses.
theorem Ready.keep {p q r j : Nat} {a : Layout} {cols : Fin p → ColumnTree ℝ q}
    {t u : Memory} (h : Ready r a cols j t)
    (hf : ∀ k<10, u.read (r+k)=t.read (r+k)) : Ready r a cols j u :=
  ⟨(by simpa only [Nat.add_zero] using (hf 0 (by decide)).trans h.remaining),
    (hf 1 (by decide)).trans h.endPtr,(hf 2 (by decide)).trans h.keys,
    (hf 3 (by decide)).trans h.weights,(hf 4 (by decide)).trans h.row,
    (hf 5 (by decide)).trans h.heap,(hf 6 (by decide)).trans h.offset,
    (hf 7 (by decide)).trans h.one,(hf 8 (by decide)).trans h.zero,
    (hf 9 (by decide)).trans h.two⟩

def prepareLines : Program 48 :=
  [.move 16 5, .binary 17 .add 2 6, .binary 18 .add 3 6,
   .binary 19 .sub 10 6, .move 20 4]

/-- End offset read, then actual compact input pointer/count computation. -/
def prepare (r : Nat) : Engine.NativeReal.Code :=
  (load (r+10) (r+1)).thenDo (emit prepareLines r)

-- Sketch: A local update reads through the original indexed
-- register value, with exactly one target per native instruction.
theorem read_step (i : Step 48) (s : WideState) (j : Fin 48) :
    i.run s j=if j=i.target then i.value s else s j := by simp [Step.run,Function.update_apply]

-- Sketch: The compact input pointer calculations change only
-- the five inner interface slots, leaving the outer ten cursor
-- controls and just-read end offset intact.
theorem prep_keeps (s : WideState) (j : Fin 48) (hj : j.val<16) :
    run prepareLines s j=s j := by
  have hn₁ : j≠16 := by intro he; have := congrArg Fin.val he; omega
  have hn₂ : j≠17 := by intro he; have := congrArg Fin.val he; omega
  have hn₃ : j≠18 := by intro he; have := congrArg Fin.val he; omega
  have hn₄ : j≠19 := by intro he; have := congrArg Fin.val he; omega
  have hn₅ : j≠20 := by intro he; have := congrArg Fin.val he; omega
  simp [prepareLines,read_step,Step.target,hn₁,hn₂,hn₃,hn₄,hn₅]

-- Sketch: Read the actual next end offset, subtract the retained
-- previous end, and add the previous end to both source array
-- bases. The prefix identity proves the runtime length matches
-- precisely this column's compact cardinality.
theorem prepare_runs (r : Nat) {p q : Nat} (a : Layout) (cols : Fin p → ColumnTree ℝ q)
    (j : Fin p) (t : Memory) (h : Ready r a cols j.val t) (hsrc : SourceRep a cols t) :
    ∃ (u : Memory) (s : Selection.Control), (prepare r).Runs sem t u 6 ∧
      (Selection.workspace (r+16)).Rep s u ∧
      ColumnBuild.Inputs s (a.heaps+span cols j.val) (a.keys+volume cols j.val)
        (a.weights+volume cols j.val) (cols j).len (a.table+6*j.val) ∧
      Ready r a cols j.val u ∧ u.read (r+10)=(volume cols (j.val+1):ℝ) ∧
      PreservesOutside t u (workspace r).contains := by
  let e := volume cols (j.val+1)
  let v := t.write (r+10) (e:ℝ)
  have hv : (load (r+10) (r+1)).Runs sem t v 1 := by
    simpa only [v,e,hsrc.ends j] using load_runs t (r+10) (r+1) (a.ends+j.val) h.endPtr
  have hframe : PreservesOutside t v (fun a => a=r+10) := PreservesOutside.write t (r+10) _
  have hready := h.keep (fun k hk => hframe _ (by omega))
  let s : WideState := fun k => v.read (r+k.val)
  have hs : (workspace r).Rep s v := fun _ => rfl
  obtain ⟨u,hu,hstate,hrest⟩ := emit_runs prepareLines s r v hs
  let su : Selection.Control := fun k => u.read (r+16+k.val)
  have hsu : (Selection.workspace (r+16)).Rep su u := fun _ => rfl
  have h₅ : s 5=((a.heaps+span cols j.val:Nat):ℝ) := hready.heap
  have h₂ : s 2=(a.keys:ℝ) := hready.keys
  have h₃ : s 3=(a.weights:ℝ) := hready.weights
  have h₆ : s 6=(volume cols j.val:ℝ) := hready.offset
  have h₄ : s 4=((a.table+6*j.val:Nat):ℝ) := hready.row
  have h₁₀ : s 10=(e:ℝ) := by simp [s,v,Tape.write]
  have hstep : e=volume cols j.val+(cols j).len := prefix_succ (fun j => (cols j).len) j
  have hinput : ColumnBuild.Inputs su (a.heaps+span cols j.val) (a.keys+volume cols j.val)
      (a.weights+volume cols j.val) (cols j).len (a.table+6*j.val) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact (hstate (16:Fin 48)).trans (by simp +decide [prepareLines,read_step,Step.target,Step.value,h₅])
    · exact (hstate (17:Fin 48)).trans (by
        simp +decide [prepareLines,read_step,Step.target,Step.value,evalOp,h₂,h₆,Nat.cast_add])
    · exact (hstate (18:Fin 48)).trans (by
        simp +decide [prepareLines,read_step,Step.target,Step.value,evalOp,h₃,h₆,Nat.cast_add])
    · exact (hstate (19:Fin 48)).trans (by
        simp +decide [prepareLines,read_step,Step.target,Step.value,evalOp,h₁₀,h₆,hstep,Nat.cast_add])
    · exact (hstate (20:Fin 48)).trans (by simp +decide [prepareLines,read_step,Step.target,Step.value,h₄])
  have hkeep (k : Nat) (hk : k<16) : u.read (r+k)=v.read (r+k) :=
    (hstate (⟨k,by omega⟩:Fin 48)).trans (prep_keeps s _ hk)
  refine ⟨u,su,hv.thenDo hu,hsu,hinput,hready.keep (fun k hk => hkeep k (by omega)),
    (hkeep 10 (by decide)).trans h₁₀,?_⟩
  intro k hk
  exact (hrest k hk).trans (hframe k (by intro he; apply hk; change r ≤ k ∧ k<r+48; omega))

end BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
