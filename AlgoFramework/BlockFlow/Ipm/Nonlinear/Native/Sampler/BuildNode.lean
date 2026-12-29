import BlockFlow.Ipm.Nonlinear.Native.Sampler.DescendStep

/-!
# Bottom-up initialization of one internal heap node

The native body reads both children from their actual disjoint
heap addresses and writes their sum into the selected parent.
A descending parent index makes every child available before
its parent is built.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Build
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram

structure Ready (s : State) (B h : Nat) : Prop where
  base : s 0=(B:ℝ)
  index : s 2=(h:ℝ)
  one : s 5=1
  two : s 6=2
  zero : s 7=0

def leftAddress : Lines := [.binary 8 .mul 2 6, .binary 8 .add 0 8]
def rightAddress : Lines := [.binary 8 .add 8 5]
def parentValue : Lines := [.binary 9 .add 9 10, .binary 8 .add 0 2]
def advance : Lines := [.binary 2 .sub 2 5]

/-- Nine actual native instructions compute and write a parent.
The next iteration uses the preceding heap index. -/
def step : LocalCode.Block :=
  LocalCode.seq (LocalCode.seq (LocalCode.seq (LocalCode.seq (LocalCode.seq
    (LocalCode.seq (emit leftAddress) (readCell 9 8)) (emit rightAddress))
    (readCell 10 8)) (emit parentValue)) (writeCell 8 9)) (emit advance)

-- Sketch: Exact natural pointer arithmetic gives both child
-- addresses. The two native loads supply their actual sums,
-- which are added and written to the parent. Scratch-only
-- arithmetic preserves every other heap or caller cell.
theorem step_runs (r : Nat) {s : State} {B h : Nat} {t : Memory}
    (hs : Ready s B (h+1)) (hB : r+16≤B) (ht : (registers r).Rep s t) :
    ∃ v u, (step r).Runs sem t u 9 ∧ (registers r).Rep v u ∧ Ready v B h ∧
      u.read (B+(h+1))=t.read (B+2*(h+1))+t.read (B+2*(h+1)+1) ∧
      PreservesOutside t u (fun a => (registers r).contains a ∨ a=B+(h+1)) := by
  let l := B+2*(h+1)
  let p := B+(h+1)
  obtain ⟨t₁,hr₁,hs₁,hf₁⟩ := emit_runs leftAddress s r t ht
  have hl : (run leftAddress s) 8=(l:ℝ) := by
    simp +decide [l,leftAddress,Descend.read_step,Step.target,Step.value,evalOp,
      hs.base,hs.index,hs.two,Nat.cast_add,Nat.cast_mul,mul_comm]
  obtain ⟨t₂,hr₂,hs₂,hf₂⟩ := readCell_runs r l (run leftAddress s) t₁ hs₁ 9 8 hl
  have hleft : t₁.read l=t.read l := hf₁ _ (bank_outside r _ (by unfold l; omega))
  rw [hleft] at hs₂
  let s₂ := Function.update (run leftAddress s) (9:Fin 16) (t.read l)
  obtain ⟨t₃,hr₃,hs₃,hf₃⟩ := emit_runs rightAddress s₂ r t₂ hs₂
  let s₃ := run rightAddress s₂
  have hr : s₃ 8=((l+1:Nat):ℝ) := by
    simp +decide [s₃,s₂,rightAddress,leftAddress,Descend.read_step,Step.target,Step.value,
      Function.update_apply,evalOp,l,hs.base,hs.index,hs.one,hs.two,Nat.cast_add,Nat.cast_mul,mul_comm]
  obtain ⟨t₄,hr₄,hs₄,hf₄⟩ := readCell_runs r (l+1) s₃ t₃ hs₃ 10 8 hr
  have hright : t₃.read (l+1)=t.read (l+1) := by
    have h := bank_outside r (l+1) (by unfold l; omega)
    exact (hf₃ _ h).trans ((hf₂ _ h).trans (hf₁ _ h))
  rw [hright] at hs₄
  let s₄ := Function.update s₃ (10:Fin 16) (t.read (l+1))
  obtain ⟨t₅,hr₅,hs₅,hf₅⟩ := emit_runs parentValue s₄ r t₄ hs₄
  let s₅ := run parentValue s₄
  have hp : s₅ 8=(p:ℝ) := by
    simp +decide [s₅,s₄,s₃,s₂,parentValue,rightAddress,leftAddress,
      Descend.read_step,Step.target,Step.value,Function.update_apply,evalOp,p,
      hs.base,hs.index,Nat.cast_add]
  have hsum : s₅ 9=t.read l+t.read (l+1) := by
    simp +decide [s₅,s₄,s₃,s₂,parentValue,rightAddress,leftAddress,
      Descend.read_step,Step.target,Step.value,Function.update_apply,evalOp]
  obtain ⟨t₆,hr₆,hs₆,hout,hf₆⟩ := writeCell_runs r p s₅ t₅ hs₅ 8 9 hp (bank_outside r _ (by unfold p; omega))
  obtain ⟨u,hu,hstate,hrest⟩ := emit_runs advance s₅ r t₆ hs₆
  have hready : Ready (run advance s₅) B h := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      simp +decide [advance,s₅,s₄,s₃,s₂,parentValue,rightAddress,leftAddress,
        Descend.read_step,Step.target,Step.value,Function.update_apply,evalOp,
        hs.base,hs.index,hs.one,hs.two,hs.zero,Nat.cast_add]
  refine ⟨_,u,((((((hr₁.thenDo hr₂).thenDo hr₃).thenDo hr₄).thenDo hr₅).thenDo hr₆).thenDo hu),
    hstate,hready,?_,?_⟩
  · exact (hrest _ (bank_outside r _ (by omega))).trans (hout.trans hsum)
  · intro a ha
    have hbank : ¬(registers r).contains a := fun hh => ha (.inl hh)
    exact (hrest a hbank).trans ((hf₆ a (fun hh => ha (.inr hh))).trans
      ((hf₅ a hbank).trans ((hf₄ a hbank).trans ((hf₃ a hbank).trans
        ((hf₂ a hbank).trans (hf₁ a hbank))))))

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Build
