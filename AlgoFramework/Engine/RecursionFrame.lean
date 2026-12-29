import Engine.RecursivePlan

/-! Carry a fixed datum through an entire recursion, preserving the
existing frame stack, result and work. -/

namespace Engine.Recursion

variable {A F B : Type}

/-- Retain an additional field unchanged during descent and unwind. -/
def carry (r : Recursion A F B) (T : Type) : Recursion (A × T) F (B × T) where
  done x := r.done x.1
  base x := (r.base x.1, x.2)
  child x := (r.child x.1, x.2)
  save x := r.save x.1
  combine f y := (r.combine f y.1, y.2)

private theorem repeat_carry {S T : Type} (g : S × List F → Prop)
    (f : S × List F → S × List F) (t : T) {x y : S × List F} {k : Nat}
    (hr : Kernel.Repeat g (Kernel.act f) x y k) :
    Kernel.Repeat (fun u : (S × T) × List F => g (u.1.1, u.2))
      (Kernel.act (fun u : (S × T) × List F =>
        let v := f (u.1.1, u.2)
        ((v.1, u.1.2), v.2))) ((x.1, t), x.2) ((y.1, t), y.2) k := by
  induction hr with
  | stop hg => exact .stop hg
  | step hg hb _ ih =>
    obtain ⟨rfl, rfl⟩ := hb
    exact .step hg ⟨rfl, rfl⟩ ih

/-- Lift an entire run with its original work, carrying the unchanged
datum and retaining the same input and output frame stacks. -/
theorem carry_run (r : Recursion A F B) [Inhabited F] {T : Type} (t : T)
    {x : A × List F} {y : B × List F} {k : Nat}
    (hr : r.planWithFrames.run x y k) :
    (r.carry T).planWithFrames.run ((x.1, t), x.2) ((y.1, t), y.2) k := by
  obtain ⟨mid, i, _, hd, ⟨base, _, j, hb, hu, rfl⟩, rfl⟩ := hr
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨((mid.1, t), mid.2), i, 1 + j, ?_, ?_, rfl⟩
  · exact repeat_carry (fun s => ¬ r.done s.1)
      (fun s => (r.child s.1, r.save s.1 :: s.2)) t hd
  · refine ⟨((r.base mid.1, t), mid.2), 1, j, ⟨rfl, rfl⟩, ?_, rfl⟩
    exact repeat_carry (fun s => s.2 ≠ [])
      (fun s => (r.combine (s.2.headD default) s.1, s.2.tail)) t hu

end Engine.Recursion

namespace Engine.Kernel.Meets

variable {A F B : Type}

/-- Retain a fixed additional datum throughout an existing bounded
recursive run, without increasing its work allowance. -/
theorem carry {r : Recursion A F B} [Inhabited F] {x : A × List F}
    {P : B × List F → Prop} {n : Nat} (h : r.planWithFrames.Meets x P n)
    {T : Type} (t : T) :
    (r.carry T).planWithFrames.Meets ((x.1, t), x.2)
      (fun z => P (z.1.1, z.2) ∧ z.1.2 = t) n := by
  obtain ⟨y, k, hr, hy, hk⟩ := h
  exact ⟨((y.1, t), y.2), k, r.carry_run t hr, ⟨hy, rfl⟩, hk⟩

end Engine.Kernel.Meets
