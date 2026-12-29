import Engine.Library.ShortcutReverse

/-! Install the reverse cursor without recompiling the
unchanged heap merge or ordinary local-pairing regions. -/

namespace Engine.Library.ShortcutControlWords

open Engine Engine.Library MachineKit.Control

def reversePushPlan : Algorithm reversePush := ((HeapWords.pushPlan.first Meta).prepare reversePrepare).map pushFinish

def reverseFrame (x : State) : StepFrame := (x,if reversePushNeeded x then 1 else 0,if needPop x then 1 else 0)

def reversePlan : Algorithm reverseStep :=
  ((Algorithm.branch (fun z : StepFrame => z.2.1=1) (reversePushPlan.prepare (fun z : StepFrame => z.1))
    (Algorithm.branch (fun z : StepFrame => z.2.2=1) (popPlan.prepare (fun z : StepFrame => z.1))
      (plainPlan.prepare (fun z : StepFrame => z.1)))).prepare reverseFrame).congr
      (by
        intro x
        by_cases hp : reversePushNeeded x
        · simp only [reverseFrame,hp,if_true,reverseStep]
        · by_cases hq : needPop x
          · simp only [reverseFrame,hp,hq,if_false,if_true,reverseStep,Nat.zero_ne_one]
          · simp only [reverseFrame,hp,hq,if_false,reverseStep,Nat.zero_ne_one])

-- Sketch: Reverse index arithmetic is a fixed primitive
-- action and has the same framing and merge charge.
theorem reverse_cost (x : State) : reversePlan.cost x ≤ fee x := by
  have hbound (z : HeapWords.Input) : HeapWords.countedPlan.cost z ≤ HeapWords.countedWork z := by
    change (1+(2*HeapWords.depth z+3+1))+(1+(1+(2*HeapWords.depth (HeapWords.descended z).1+3+1)))+1 ≤ _
    rw [HeapWords.descended_depth]
    unfold HeapWords.countedWork
    omega
  have hpush : reversePushPlan.cost x ≤ 4*x.1.1+16 := by
    change 1+(1+HeapWords.countedPlan.cost (HeapWords.pushPrepare (reversePrepare x).1)+1)+1 ≤ _
    have h := hbound (HeapWords.pushPrepare (reversePrepare x).1)
    change HeapWords.countedPlan.cost (HeapWords.pushPrepare (reversePrepare x).1) ≤ 4*x.1.1+12 at h
    omega
  have hpop : popPlan.cost x ≤ 4*x.1.1+16 := by
    change 1+(1+HeapWords.countedPlan.cost (HeapWords.popPrepare x.1).1+1)+1 ≤ _
    have h := hbound (HeapWords.popPrepare x.1).1
    change HeapWords.countedPlan.cost (HeapWords.popPrepare x.1).1 ≤ 4*x.1.1+12 at h
    omega
  have hplain : plainPlan.cost x ≤ 62 := by
    change 1+max 1 (1+max 1 (1+max (pairPlan.cost x) (1+max 1 1))) ≤ _
    have h := pair_cost x; omega
  change 1+(1+max (1+reversePushPlan.cost x) (1+max (1+popPlan.cost x) (1+plainPlan.cost x))) ≤ _
  unfold fee
  omega

def reverseBound : IterationBound (Kernel.call reverseStep fee) where
  cap := extent
  inv := live
  start := bound.start
  step := by
    intro m k x y j h hr
    obtain ⟨rfl,rfl⟩ := hr
    refine ⟨by rw [reverse_depth]; exact h.1,?_⟩
    have hm : 1 < extent.eval m k := by change 1 < m+2+k*(2*m+5); omega
    exact (reverse_live x hm h.2).widen (by
      have hd := h.1
      change m+2+k*(2*m+5)+2*x.1.1+5 ≤ m+2+(k+1)*(2*m+5)
      rw [Nat.add_mul]; omega)
  fits := bound.fits

noncomputable def reversePushTree : InvariantProgram reversePushPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain HeapWords.pushCode HeapWords.pushTree Meta)) (.infer _)

noncomputable def reverseStepTree : InvariantProgram reversePlan.kernel :=
  .thenDo (.infer _) (.branch _ (.thenDo (.infer _) reversePushTree)
    (.branch _ (.thenDo (.infer _) popTree) (.thenDo (.infer _) plainTree)))

noncomputable def reverseTree : InvariantProgram reverseController :=
  .loop (Countdown.more fuel flag) reverseBound (.expand (Countdown.expand reversePlan reverse_cost) reverseStepTree)

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxSize 32768 in
-- Reuse the unchanged compiled heap and pairing regions.
noncomputable def reverseCode := compile_invariant_region(reverseTree)

build_word reverseCompiled from (Mobile.certificate reverseCode reverse_solves)

end Engine.Library.ShortcutControlWords
