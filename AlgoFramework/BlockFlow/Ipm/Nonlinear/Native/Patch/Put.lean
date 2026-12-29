import BlockFlow.Ipm.Nonlinear.Native.Patch.Heap

/-! # One verified price or column update -/

namespace BlockFlow.Ipm.Nonlinear.Native.Patch

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer Cache

open Impl Sampler

variable {r B n : ℕ} {t : Memory} {st : SumTreeState ℝ n}

def putCost (n : ℕ) := 5 + (13*STLevels n+14)

-- Sketch: setup affects only the low registers. The path writer
-- then updates the heap and the same registers. In particular the
-- high registers still contain the other weight and heap controls.
theorem Live.put_runs (h : Live r B st t) (slot : Slot) (i : Fin n) (x : ℝ)
    (hi : key slot (readBank r t) = i.val) (hx : weight slot (readBank r t) = x) :
    ∃ u, (put slot r).Runs sem t u (putCost n) ∧
      Live r B (setLeafModel st i x) u ∧ PreservesOutside t u (writes r B n) := by
  let s := readBank r t
  let w := run (setup slot) s
  obtain ⟨h0,h1,h3,h4,h15,hk⟩ := prepared slot s
  obtain ⟨v,hv,hr,hf⟩ := emit_runs (setup slot) s r t (fun _ => rfl)
  have hh := h.after
  have hlow : PreservesOutside t v (registers r).contains := by
    intro a ha
    by_cases he : (LocalCode.segment r 32).contains a
    · change r ≤ a ∧ a < r+32 at he
      change ¬(r ≤ a ∧ a < r+16) at ha
      let j : Fin 32 := ⟨a-r,by omega⟩
      have hj : r+j.val = a := by dsimp [j]; omega
      have hval : v.read (r+j.val) = t.read (r+j.val) :=
        (hr j).trans (hk j (by dsimp [j]; omega))
      rwa [hj] at hval
    exact hf _ he
  have hB : r+16 ≤ B := by omega
  obtain ⟨u,hu,hnew,hout⟩ := Sampler.Set.set_runs r B n
    (prefixBank (show 16 ≤ 32 by decide) w) v st i x
    (h0.trans h.base) (h1.trans h.start) (h3.trans hi) (h4.trans h.depth) (h15.trans hx)
    hB (fun j => hr (j.castLE (show 16 ≤ 32 by decide))) (h.heap.frame hlow hB) h.valid
  have hframe : PreservesOutside t u (writes r B n) := by
    apply (hlow.trans hout).mono
    rintro a (ha | ha | ha)
    · exact Or.inl ha
    · exact Or.inl ha
    · exact Or.inr (path_in_span i ha)
  have hk' := above hh hframe
  have hn := (setLeafM_spec st i x h.valid).2
  rw [setLeafM_eval] at hn hnew
  exact ⟨u,hv.thenDo hu,⟨hh,hnew,hn,(hk' 26 (by decide)).trans h.base,
    (hk' 27 (by decide)).trans h.start,(hk' 28 (by decide)).trans h.depth⟩,hframe⟩

end BlockFlow.Ipm.Nonlinear.Native.Patch
