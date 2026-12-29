import Engine.CapturedLoop

/-! An input view reuses an existing bounded run when a supplied kernel
simulates it at the viewed input, with exactly the same output and work. -/

namespace Engine.Kernel

variable {I Z W B : Type}

/-- A kernel on the new inputs realizes every run of the source kernel
at the corresponding old input, preserving exact work. -/
def Pullback (p : Kernel I B) (f : Z → I) (q : Kernel Z B) : Prop :=
  ∀ z b k, p.run (f z) b k → q.run z b k

namespace Pullback

variable {p : Kernel I B} {f : Z → I} {q : Kernel Z B}

theorem refl (p : Kernel I B) : p.Pullback id p :=
  fun _ _ _ hr => hr

theorem trans {g : W → Z} {r : Kernel W B}
    (h : p.Pullback f q) (j : q.Pullback g r) : p.Pullback (f ∘ g) r :=
  fun w b k hr => j w b k (h (g w) b k hr)

variable {spec : I → B → Prop} {time : I → Nat}

theorem solves (h : p.Pullback f q) (source : p.Solves spec time) :
    q.Solves (fun z => spec (f z)) (fun z => time (f z)) := by
  intro z
  obtain ⟨b, k, hr, hb, hk⟩ := source (f z)
  exact ⟨b, k, h z b k hr, hb, hk⟩

theorem runsIn (h : p.Pullback f q) (source : p.RunsIn spec time) :
    q.RunsIn (fun z => spec (f z)) (fun z => time (f z)) := by
  obtain ⟨C, hc⟩ := source
  exact ⟨C, h.solves hc⟩

/-- Retain the source's selected output and its work budget using the
supplied kernel on new inputs. -/
noncomputable def resultPlan (h : p.Pullback f q) (source : p.Solves spec time) :
    Algorithm (fun z => source.result (f z)) where
  kernel := q
  cost z := source.resultPlan.cost (f z)
  correct := h.solves source.resultPlan.correct

/-- Reuse the original running-time witness and its selected output. -/
noncomputable def resultPlanIn (h : p.Pullback f q) (source : p.RunsIn spec time) :
    Algorithm (fun z => source.result (f z)) :=
  h.resultPlan source.choose_spec

end Pullback
end Engine.Kernel

namespace Engine.repeatWhile

variable {I Z S B : Type}

/-- Substitution into both priced calls preserves the state trajectory
and the charge for every call and control test. -/
theorem pullback (start : I → Charged S) (more : S → Prop)
    (step : I → S → Charged S) (finish : S → B) (f : Z → I) :
    (repeatWhile start more step finish).Pullback f
      (repeatWhile (fun z => start (f z)) more (fun z => step (f z)) finish) := by
  intro z b k hr
  exact (capture_run_iff (fun (_ : Unit) => start) more (fun _ => step)
    finish (fun _ => ()) f z b k).mpr hr

end Engine.repeatWhile

namespace Engine.consume

variable {I Z S A B : Type} [Inhabited A]

/-- Substitution into a consuming recurrence preserves its exact work. -/
theorem pullback (start : I → Charged (S × List A))
    (step : I → S → A → List A → Charged (S × List A)) (finish : S → B) (f : Z → I) :
    (consume start step finish).Pullback f
      (consume (fun z => start (f z)) (fun z => step (f z)) finish) := by
  intro z b k hr
  exact (capture_run_iff (fun (_ : Unit) => start) (fun _ => step)
    finish (fun _ => ()) f z b k).mpr hr

end Engine.consume
