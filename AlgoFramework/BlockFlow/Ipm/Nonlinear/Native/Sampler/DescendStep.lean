import BlockFlow.Ipm.Nonlinear.Native.Sampler.Layout

/-!
# One physical sampler descent step

Heap indices double to find the left child. The left sum is
read from the actual tree, and a native comparison produces an
exact zero-or-one flag. Multiplying this flag by the left sum
and adding it to the child index advances the residual and
pointer without a data-dependent instruction count.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Descend
open Formalgo Engine Engine.NativeReal
open NativeReal.LocalCode NativeReal.RegisterProgram BlockFlow.Impl

/-- The reusable descent registers, with the two tree dimensions
and heap base retained for the final leaf check. -/
structure Ready (s : State) (B n k h : Nat) (u : ℝ) : Prop where
  base : s 0=(B:ℝ)
  leaves : s 1=(STLeafStart n:ℝ)
  index : s 2=(h:ℝ)
  residual : s 3=u
  fuel : s 4=(k:ℝ)
  one : s 5=1
  two : s 6=2
  zero : s 7=0
  count : s 11=(n:ℝ)

/-- One step computes a physical pointer to the left child. -/
def prepare : Lines := [.binary 2 .mul 2 6, .binary 8 .add 0 2]

/-- The branch flag controls both index and residual. Slot 9
is the actually loaded left sum. -/
def advance : Lines :=
  [.binary 10 .less 9 3, .binary 2 .add 2 10, .binary 13 .mul 9 10,
   .binary 3 .sub 3 13, .binary 4 .sub 4 5]

/-- A fixed eight-instruction body, including the indirect load. -/
def step : LocalCode.Block :=
  LocalCode.seq (LocalCode.seq (emit prepare) (readCell 9 8)) (emit advance)

noncomputable def nextIndex (h : Nat) (u v : ℝ) : Nat := if u≤v then 2*h else 2*h+1
noncomputable def nextResidual (u v : ℝ) : ℝ := if u≤v then u else u-v

-- Sketch: A register write is interpreted by the usual indexed
-- update. This identity enables constant-size bank computations.
theorem read_step (i : Step 16) (s : State) (j : Fin 16) :
    i.run s j = if j=i.target then i.value s else s j := by
  simp [Step.run,Function.update_apply]

-- Sketch: Exact casts of natural indices are closed under doubling
-- and addition, so the indirect load observes the left child.
theorem prepared {s : State} {B n k h : Nat} {u : ℝ}
    (hs : Ready s B n k h u) :
    (run prepare s) 8=((B+2*h:Nat):ℝ) := by
  simp +decide [prepare,read_step,Step.target,Step.value,evalOp,hs.base,hs.index,
    hs.two,Nat.cast_add,Nat.cast_mul,mul_comm]

-- Sketch: The strict comparison produces one exactly when the
-- right branch is selected; otherwise both residual and left
-- child index remain unchanged. One fuel cell is decremented.
theorem advanced {s : State} {B n k h : Nat} {u : ℝ}
    (hs : Ready s B n (k+1) h u) (v : ℝ) :
    Ready (run advance (Function.update (run prepare s) (9:Fin 16) v)) B n k
      (nextIndex h u v) (nextResidual u v) := by
  by_cases hv : u≤v
  · have hnv : ¬v<u := not_lt.mpr hv
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [prepare,advance,read_step,Step.target,Step.value,evalOp,
        Function.update_apply,hs.base,hs.leaves,hs.index,hs.residual,hs.fuel,
        hs.one,hs.two,hs.zero,hs.count,nextIndex,nextResidual,hv,hnv,
        Nat.cast_add,Nat.cast_mul,mul_comm]
  · have hlt : v<u := lt_of_not_ge hv
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [prepare,advance,read_step,Step.target,Step.value,evalOp,
        Function.update_apply,hs.base,hs.leaves,hs.index,hs.residual,hs.fuel,
        hs.one,hs.two,hs.zero,hs.count,nextIndex,nextResidual,hv,hlt,
        Nat.cast_add,Nat.cast_mul,mul_comm]

-- Sketch: Two native instructions compute the left address; one
-- load reads exactly the original stored sum. Five instructions
-- advance the bank. All writes lie in the fixed register segment.
theorem step_runs (r : Nat) {s : State} {B n k h : Nat} {u : ℝ}
    (hs : Ready s B n (k+1) h u) (hB : r+16≤B) (t : Memory)
    (ht : (registers r).Rep s t) :
    ∃ z q, (step r).Runs sem t q 8 ∧ (registers r).Rep z q ∧
      Ready z B n k (nextIndex h u (t.read (B+2*h))) (nextResidual u (t.read (B+2*h))) ∧
      PreservesOutside t q (registers r).contains := by
  obtain ⟨v,hv,hprep,hframe⟩ := emit_runs prepare s r t ht
  obtain ⟨w,hw,hread,hframe'⟩ := readCell_runs r (B+2*h) (run prepare s) v hprep 9 8 (prepared hs)
  have hleft : v.read (B+2*h)=t.read (B+2*h) :=
    hframe _ (bank_outside r _ (by omega))
  rw [hleft] at hread
  obtain ⟨q,hq,hstate,hframe''⟩ := emit_runs advance
    (Function.update (run prepare s) (9:Fin 16) (t.read (B+2*h))) r w hread
  exact ⟨_,q,(hv.thenDo hw).thenDo hq,hstate,advanced hs _,fun a ha =>
    (hframe'' a ha).trans ((hframe' a ha).trans (hframe a ha))⟩

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Descend
