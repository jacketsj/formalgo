import Engine.NativeRealFill

/-! # Runtime-sized zero initialization from an array descriptor -/
namespace Engine.NativeReal

open Formalgo

namespace Clear

def init (r base len : ℕ) : Code :=
  (((copy r base).thenDo (binary .add (r+1) base len)).thenDo
    (constant (r+2) 1)).thenDo (constant (r+3) 0)

def code (r base len : ℕ) : Code := (init r base len).thenDo (Fill.code r)

variable {r base len : ℕ} {s : Segment} {t : Memory}

-- Sketch: Compute the one-past-end pointer in memory. The copy
-- of the base does not overwrite either input register.
theorem init_runs (hb : t.read base = s.base) (hl : t.read len = s.length)
    (h₁ : base ≠ r) (h₂ : len ≠ r) :
    ∃ u, (init r base len).Runs sem t u 4 ∧ u.read r = s.base ∧
      u.read (r+1) = ((s.base+s.length:ℕ):ℝ) ∧ u.read (r+2) = 1 ∧ u.read (r+3) = 0 ∧
      PreservesOutside t u (Fill.reserved r) := by
  have hcopy := copy_runs t r base
  let t₁ := t.write r (t.read base)
  let t₂ := t₁.write (r+1) ((s.base+s.length:ℕ):ℝ)
  have hadd : (binary .add (r+1) base len).Runs sem t₁ t₂ 1 := by
    simpa [t₁,t₂,evalOp,Tape.write,h₁,h₂,hb,hl] using binary_runs t₁ .add (r+1) base len
  let t₃ := t₂.write (r+2) 1
  have hone := constant_runs t₂ (r+2) 1
  have hzero := constant_runs t₃ (r+3) 0
  refine ⟨_,((hcopy.thenDo hadd).thenDo hone).thenDo hzero,?_,?_,?_,?_,?_⟩
  · simp [t₃,t₂,t₁,Tape.write,hb]
  · simp [t₃,t₂,Tape.write]
  · simp [t₃,Tape.write]
  · simp [Tape.write]
  · intro j hj
    unfold Fill.reserved at hj
    simp [t₃,t₂,t₁,Tape.write,show j ≠ r by omega, show j ≠ r+1 by omega,
      show j ≠ r+2 by omega,show j ≠ r+3 by omega]

theorem runs (hb : t.read base = s.base) (hl : t.read len = s.length)
    (h₁ : base ≠ r) (h₂ : len ≠ r)
    (hd : ∀ j, s.contains j → ¬Fill.reserved r j) :
    ∃ u, (code r base len).Runs sem t u (3*s.length+5) ∧ s.Rep (fun _ => 0) u ∧
      PreservesOutside t u (fun a => Fill.reserved r a ∨ s.contains a) := by
  obtain ⟨v,hv,hc,he,h1,h0,hp⟩ := init_runs hb hl h₁ h₂
  obtain ⟨u,hu,hz,hq⟩ := Fill.segment_runs r s v hc he h1 hd
  rw [h0] at hz
  refine ⟨u,?_,hz,(hp.trans hq).mono (fun _ h => h.elim Or.inl id)⟩
  rw [show 3*s.length+5 = 4+(3*s.length+1) by omega]
  exact hv.thenDo hu

end Clear
end Engine.NativeReal
