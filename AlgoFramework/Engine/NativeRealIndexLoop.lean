import Engine.CodeFragmentUntil
import Engine.NativeRealIndexedStorage

/-! # Native real RAM scan over a runtime-sized index set

Two extra instructions per element test and advance a cursor.
The final test also handles an empty index set. -/
namespace Engine.NativeReal

open Formalgo

namespace IndexLoop

def code (r : ℕ) (body : Code) : Code :=
  CodeFragment.repeatUntil (equal r (r+1))
    (body.thenDo (binary .add r r (r+2)))

structure Cursor (r m i : ℕ) (t : Memory) : Prop where
  index : t.read r = i
  limit : t.read (r+1) = m
  one : t.read (r+2) = 1

theorem Cursor.step {r m i : ℕ} {t : Memory} (h : Cursor r m i t) :
    (binary .add r r (r+2)).Runs sem t (t.write r ((i+1:ℕ):ℝ)) 1 ∧
    Cursor r m (i+1) (t.write r ((i+1:ℕ):ℝ)) := by
  constructor
  · simpa [evalOp,h.index,h.one] using binary_runs t .add r r (r+2)
  exact ⟨by simp [Tape.write],by simp [Tape.write,h.limit],by simp [Tape.write,h.one]⟩

variable {S : Type} {m r c : ℕ} {body : Code} {rep : S → Memory → Prop}
    {step : S → Fin m → S}

/-- A scan body meets this contract without changing the three
cursor cells. The external state invariant ignores the cursor. -/
structure Scan (r c : ℕ) (body : Code) (rep : S → Memory → Prop)
    (step : S → Fin m → S) : Prop where
  stable : ∀ s t i, rep s t → rep s (t.write r i)
  advance : ∀ s t (e : Fin m), rep s t → Cursor r m e.val t →
    ∃ u, body.Runs sem t u c ∧ rep (step s e) u ∧ Cursor r m e.val u

-- Sketch: The remaining list is a consecutive suffix of finRange.
-- Apply the body contract, advance the cursor and scan the tail.
theorem Scan.suffix (h : Scan r c body rep step) (s : S) (t : Memory) (i : ℕ)
    (es : List (Fin m)) (hs : rep s t) (hi : Cursor r m i t) (hm : i + es.length = m)
    (he : ∀ j hj, (es[j]'hj).val = i+j) :
    ∃ u, (code r body).Runs sem t u ((c+2)*es.length + 1) ∧
      rep (es.foldl step s) u ∧ Cursor r m m u := by
  induction es generalizing i s t with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hm
    subst i
    have ht := equal_true t r (r+1) (hi.index.trans hi.limit.symm)
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact ⟨t,CodeFragment.until_stop ht,hs,hi⟩
  | cons e es ih =>
    rw [List.length_cons] at hm
    have h₀ : e.val = i := he 0 (by simp)
    subst i
    have ht := equal_false t r (r+1) (by rw [hi.index,hi.limit]; exact_mod_cast e.isLt.ne)
    obtain ⟨v,hv,hs',hi'⟩ := h.advance s t e hs hi
    obtain ⟨ha,hc⟩ := hi'.step
    obtain ⟨u,hu,hr,hd⟩ := ih (step s e) _ (e.val+1)
      (h.stable _ _ _ hs') hc (by omega)
      (fun j hj => by
        rw [show e.val+1+j = e.val+(j+1) by omega]
        exact he (j+1) (by simpa using hj))
    refine ⟨u,?_,hr,hd⟩
    rw [List.length_cons, show (c+2)*(es.length+1)+1 =
      c+1+((c+2)*es.length+1)+1 by ring]
    exact CodeFragment.until_step ht (hv.thenDo ha) hu

theorem Scan.runs (h : Scan r c body rep step) (s : S) (t : Memory)
    (hs : rep s t) (hi : Cursor r m 0 t) :
    ∃ u, (code r body).Runs sem t u ((c+2)*m+1) ∧
      rep ((List.finRange m).foldl step s) u ∧ Cursor r m m u := by
  simpa only [List.length_finRange] using
    h.suffix s t 0 (List.finRange m) hs hi (by simp) (by intros; simp)

end IndexLoop
end Engine.NativeReal
