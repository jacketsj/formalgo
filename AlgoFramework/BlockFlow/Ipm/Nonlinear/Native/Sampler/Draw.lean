import BlockFlow.Ipm.Nonlinear.Native.Sampler.DescendLoop

/-!
# Complete native sampler draw

The final leaf check handles thresholds outside the total and
padded leaves. The physical result is zero for none and one plus
the selected leaf index otherwise. The entire tree is unchanged.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Descend
open Formalgo Engine Engine.NativeReal
open NativeReal.LocalCode NativeReal.RegisterProgram BlockFlow.Impl BlockFlow.Spec

/-- Natural result encoding for a possibly absent selected leaf. -/
def pickWord {n : Nat} (p : Option (Fin n)) : Nat :=
  p.elim 0 (fun j => j.val+1)

/-- Convert the terminal heap index to the original leaf position
and retain its physical address for the final actual load. -/
def finishPrepare : Lines := [.binary 8 .add 0 2, .binary 2 .sub 2 1]

/-- Check residual positivity, the inclusive upper endpoint and
the declared leaf count using actual native comparisons. -/
def finishCalc : Lines :=
  [.binary 10 .less 7 3, .binary 13 .less 9 3, .binary 13 .sub 5 13,
   .binary 10 .mul 10 13, .binary 13 .less 2 11, .binary 10 .mul 10 13,
   .binary 12 .add 2 5, .binary 12 .mul 12 10]

def finish : LocalCode.Block :=
  LocalCode.seq (LocalCode.seq (emit finishPrepare) (readCell 9 8)) (emit finishCalc)

-- Sketch: The original padded leaf offset is a natural number.
-- Subtracting it recovers the declared leaf index exactly.
theorem finish_prepared {s : State} {B n pos : Nat} {u : ℝ}
    (hs : Ready s B n 0 (STLeafStart n+pos) u) :
    (run finishPrepare s) 8=((nodeAddr B (STLevels n) pos):ℝ) := by
  simp +decide [finishPrepare,read_step,Step.target,Step.value,NativeReal.evalOp,
    hs.base,hs.index,nodeAddr,STLeafStart,Nat.cast_add,add_assoc]

-- Sketch: Each comparison flag is zero or one. Their product is
-- one precisely in the mathematical sampler's accepted interval.
theorem finish_value {s : State} {B n pos : Nat} {u : ℝ}
    (hs : Ready s B n 0 (STLeafStart n+pos) u) (v : ℝ) :
    (run finishCalc (Function.update (run finishPrepare s) (9:Fin 16) v)) 12 =
      (if u≤0 then 0 else if u≤v then if pos<n then (pos+1:Nat) else 0 else 0 : Nat) := by
  by_cases hu : u≤0 <;> by_cases hv : u≤v <;> by_cases hp : pos<n
  all_goals
    have hul : 0<u ↔ ¬u≤0 := lt_iff_not_ge
    have hvl : v<u ↔ ¬u≤v := lt_iff_not_ge
    have hpl : (pos:ℝ)<n ↔ pos<n := by exact_mod_cast Iff.rfl
    simp +decide [finishCalc,finishPrepare,read_step,Step.target,Step.value,NativeReal.evalOp,
      Function.update_apply,hs.base,hs.leaves,hs.index,hs.residual,
      hs.one,hs.zero,hs.count,Nat.cast_add,hul,hvl,hpl,hu,hv,hp]

-- Sketch: The exact terminal pointer reads the actual leaf sum.
-- Its check materializes the encoded result in physical slot 12.
theorem finish_runs (r : Nat) {s : State} {B n pos : Nat} {u : ℝ}
    {tree : Nat → Nat → ℝ} {t : Memory}
    (hs : Ready s B n 0 (STLeafStart n+pos) u) (hp : pos<STLeafStart n)
    (hB : r+16≤B) (ht : (registers r).Rep s t) (hrep : HeapRep B n tree t) :
    ∃ q, (finish r).Runs sem t q 11 ∧
      q.read (r+12)=(if u≤0 then 0 else if u≤tree (STLevels n) pos then
        if pos<n then (pos+1:Nat) else 0 else 0 : Nat) ∧
      PreservesOutside t q (registers r).contains := by
  obtain ⟨v,hv,hprep,hframe⟩ := emit_runs finishPrepare s r t ht
  let a := nodeAddr B (STLevels n) pos
  obtain ⟨w,hw,hread,hframe'⟩ := readCell_runs r a (run finishPrepare s) v hprep 9 8
    (finish_prepared hs)
  have hv' : v.read a=tree (STLevels n) pos :=
    (hframe _ (bank_outside r _ (by have ha := (node_bound B n (STLevels n) pos le_rfl hp).1; unfold a; omega))).trans
      (hrep _ le_rfl _ hp)
  rw [hv'] at hread
  obtain ⟨q,hq,hstate,hframe''⟩ := emit_runs finishCalc
    (Function.update (run finishPrepare s) (9:Fin 16) (tree (STLevels n) pos)) r w hread
  exact ⟨q,(hv.thenDo hw).thenDo hq,(hstate (12:Fin 16)).trans (finish_value hs _),
    fun a ha => (hframe'' a ha).trans ((hframe' a ha).trans (hframe a ha))⟩

/-- Initialize only the constant per-draw controls. The caller
provides base, padded leaf count, true leaf count, fuel and threshold. -/
def initDraw : Lines :=
  [.literal 2 1, .literal 5 1, .literal 6 2, .literal 7 0]

def draw : LocalCode.Block :=
  LocalCode.seq (LocalCode.seq (emit initDraw) code) finish

-- Sketch: Four constant writes establish the root cursor. They
-- leave all runtime tree and threshold inputs unchanged.
theorem initialized (s : State) (B n : Nat) (u : ℝ)
    (hb : s 0=(B:ℝ)) (hl : s 1=(STLeafStart n:ℝ)) (hu : s 3=u)
    (hk : s 4=(STLevels n:ℝ)) (hn : s 11=(n:ℝ)) :
    Ready (run initDraw s) B n (STLevels n) (2^(STLevels n-STLevels n)+0) u := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [initDraw,read_step,Step.target,Step.value,hb,hl,hu,hk,hn]

-- Sketch: The physical root-to-leaf traversal realizes the original
-- modelDescend on the actual heap. The final encoded flag is the
-- prescribed drawSpec for all nonnegative leaf weights.
theorem draw_runs (r B n : Nat) (u : ℝ) (s : State) (t : Memory)
    (tree : Nat → Nat → ℝ) (w : Fin n → ℝ)
    (hb : s 0=(B:ℝ)) (hl : s 1=(STLeafStart n:ℝ)) (hu : s 3=u)
    (hk : s 4=(STLevels n:ℝ)) (hn : s 11=(n:ℝ))
    (hB : r+16≤B) (ht : (registers r).Rep s t) (hrep : HeapRep B n tree t)
    (hi : STTreeInv n w tree) (hw : ∀ i, 0≤w i) :
    ∃ q, (draw r).Runs sem t q (9*STLevels n+16) ∧
      q.read (r+12)=(pickWord (drawSpec w u):ℝ) ∧ HeapRep B n tree q ∧
      PreservesOutside t q (registers r).contains := by
  obtain ⟨v,hv,hprep,hframe⟩ := emit_runs initDraw s r t ht
  obtain ⟨z,zmem,hz,hstate,hready,hpos,hrep',hrest⟩ :=
    runs r (STLevels n) 0 u (run initDraw s) v le_rfl (by simp)
      hB (initialized s B n u hb hl hu hk hn) hprep (hrep.frame hframe hB)
  let res := modelDescend tree (STLevels n) (STLevels n) 0 u
  obtain ⟨q,hq,hout,hfinal⟩ := finish_runs r hready hpos hB hstate hrep'
  refine ⟨q,?_,?_,hrep'.frame hfinal hB,fun a ha => (hfinal a ha).trans
    ((hrest a ha).trans (hframe a ha))⟩
  · simpa only [draw,LocalCode.seq,show initDraw.length=4 by rfl,show 4+(9*STLevels n+1)+11=9*STLevels n+16 by omega]
      using (hv.thenDo hz).thenDo hq
  · have he := modelDescend_draw_eq w hw hi u
    rw [he]
    change q.read (r+12)=(pickWord (if decide (res.2≤0) then none else
      if decide (res.2≤tree (STLevels n) res.1) then
        if h : res.1<n then some ⟨res.1,h⟩ else none else none):ℝ)
    change q.read (r+12)=(if res.2≤0 then 0 else if res.2≤tree (STLevels n) res.1 then
      if res.1<n then (res.1+1:Nat) else 0 else 0 : Nat) at hout
    rw [hout]
    by_cases h₁ : res.2≤0 <;> by_cases h₂ : res.2≤tree (STLevels n) res.1 <;>
      by_cases h₃ : res.1<n <;> simp [h₁,h₂,h₃,pickWord]

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Descend
