import Engine.Functional
import Engine.RelationalResult

/-! Capturing an environment from the input preserves the exact run of a
priced recurrence at that input. Independent correctness and work proofs
can therefore be used to select the same mathematical answer. -/

namespace Engine.repeatWhile

variable {I S B X Z : Type}

private theorem projectLoop (more : S → Prop) (step : I → S → Charged S)
    {p q : I × S} {k : Nat}
    (h : Kernel.Repeat (fun p : I × S => more p.2)
      (Kernel.call (fun p => (p.1, (step p.1 p.2).value))
        (fun p => (step p.1 p.2).cost)) p q k) :
    q.1 = p.1 ∧
      Kernel.Repeat more
        (Kernel.call (fun s => (step p.1 s).value) (fun s => (step p.1 s).cost))
        p.2 q.2 k := by
  induction h with
  | stop hg => exact ⟨rfl, .stop hg⟩
  | @step p q r i j hg hb ht ih =>
    have hp := congrArg Prod.fst hb.1
    change q.1 = p.1 at hp
    have hs := congrArg Prod.snd hb.1
    change q.2 = (step p.1 p.2).value at hs
    have next := ih.2
    rw [hp] at next
    exact ⟨ih.1.trans hp, .step hg ⟨hs, hb.2⟩ next⟩

private theorem liftLoop (more : S → Prop) (step : I → S → Charged S)
    (i : I) {s t : S} {k : Nat}
    (h : Kernel.Repeat more
      (Kernel.call (fun s => (step i s).value) (fun s => (step i s).cost)) s t k) :
    Kernel.Repeat (fun p : I × S => more p.2)
      (Kernel.call (fun p => (p.1, (step p.1 p.2).value))
        (fun p => (step p.1 p.2).cost)) (i, s) (i, t) k := by
  induction h with
  | stop hg => exact .stop hg
  | @step s t u a b hg hb ht ih =>
    exact .step (y := (i, t)) hg ⟨Prod.ext rfl hb.1, hb.2⟩ ih

/-- Describe a complete run entirely by its state trajectory, with the
input fixed and every call and control test still charged. -/
theorem run_iff (start : I → Charged S) (more : S → Prop)
    (step : I → S → Charged S) (finish : S → B) (i : I) (b : B) (k : Nat) :
    (repeatWhile start more step finish).run i b k ↔
      ∃ t j, Kernel.Repeat more
        (Kernel.call (fun s => (step i s).value) (fun s => (step i s).cost))
        (start i).value t j ∧
        b = finish t ∧ k = (start i).cost + 1 + j + 1 := by
  constructor
  · rintro ⟨p, _, _, ⟨u, _, j, hinit, hloop, rfl⟩, hresult, rfl⟩
    obtain ⟨rfl, rfl⟩ := hinit
    obtain ⟨rfl, rfl⟩ := hresult
    exact ⟨p.2, j, (projectLoop more step hloop).2, rfl, rfl⟩
  · rintro ⟨t, j, hloop, rfl, rfl⟩
    exact ⟨(i, t), (start i).cost + 1 + j, 1,
      ⟨(i, (start i).value), (start i).cost + 1, j, ⟨rfl, rfl⟩,
        liftLoop more step i hloop, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-- Capture the environment and argument from a single input. Every
terminating run agrees with the specialized family's run, in both its
output and its exact abstract work. -/
theorem capture_run_iff (start : X → I → Charged S) (more : S → Prop)
    (step : X → I → S → Charged S) (finish : S → B)
    (env : Z → X) (arg : Z → I) (z : Z) (b : B) (k : Nat) :
    (repeatWhile (fun z => start (env z) (arg z)) more
      (fun z => step (env z) (arg z)) finish).run z b k ↔
    (repeatWhile (start (env z)) more (step (env z)) finish).run (arg z) b k := by
  rw [run_iff, run_iff]

/-- A priced recurrence is functional for every input on which it
terminates. No global termination assumption is needed. -/
theorem functional (start : I → Charged S) (more : S → Prop)
    (step : I → S → Charged S) (finish : S → B) :
    Kernel.Functional (repeatWhile start more step finish) := by
  apply Kernel.Functional.recurrenceFrom
  · intro x y z i j hy hz
    exact hy.1.trans hz.1.symm
  · intro x y z i j hy hz
    exact hy.1.trans hz.1.symm

private theorem result_run {A B : Type} {p : Kernel A B} {goal : A → B → Prop}
    {time : A → Nat} (h : p.RunsIn goal time) (a : A) :
    ∃ k, p.run a (h.result a) k := by
  obtain ⟨b, k, hr, rfl, _⟩ := h.resultPlan.correct a
  exact ⟨k, hr⟩

/-- A uniform bound for the captured recurrence and separate bounds for
the specialized family select the same answer. The two bounds and
postconditions may be proved independently. -/
theorem capture_result (start : X → I → Charged S) (more : S → Prop)
    (step : X → I → S → Charged S) (finish : S → B)
    (env : Z → X) (arg : Z → I)
    {goal : Z → B → Prop} {time : Z → Nat}
    {spec : X → I → B → Prop} {cost : X → I → Nat}
    (captured : (repeatWhile (fun z => start (env z) (arg z)) more
      (fun z => step (env z) (arg z)) finish).RunsIn goal time)
    (family : ∀ x, (repeatWhile (start x) more (step x) finish).RunsIn (spec x) (cost x))
    (z : Z) : captured.result z = (family (env z)).result (arg z) := by
  obtain ⟨k, hc⟩ := result_run captured z
  obtain ⟨j, hf⟩ := result_run (family (env z)) (arg z)
  exact functional (start (env z)) more (step (env z)) finish
    ((capture_run_iff start more step finish env arg z _ k).mp hc) hf

end Engine.repeatWhile

namespace Engine.consume

variable {I S A B X Z : Type} [Inhabited A]

/-- Capturing the input environment of a consuming recurrence preserves
its exact work, including any work charged for newly inserted items. -/
theorem capture_run_iff (start : X → I → Charged (S × List A))
    (step : X → I → S → A → List A → Charged (S × List A)) (finish : S → B)
    (env : Z → X) (arg : Z → I) (z : Z) (b : B) (k : Nat) :
    (consume (fun z => start (env z) (arg z))
      (fun z => step (env z) (arg z)) finish).run z b k ↔
    (consume (start (env z)) (step (env z)) finish).run (arg z) b k :=
  repeatWhile.capture_run_iff start (fun p => p.2.length ≠ 0)
    (fun x i p => step x i p.1 (p.2.headD default) p.2.tail)
    (fun p => finish p.1) env arg z b k

theorem functional (start : I → Charged (S × List A))
    (step : I → S → A → List A → Charged (S × List A)) (finish : S → B) :
    Kernel.Functional (consume start step finish) :=
  repeatWhile.functional start (fun p => p.2.length ≠ 0)
    (fun i p => step i p.1 (p.2.headD default) p.2.tail) (fun p => finish p.1)

/-- The captured consumer and the family of specialized consumers can
use their own invariants and time estimates to establish a common answer. -/
theorem capture_result (start : X → I → Charged (S × List A))
    (step : X → I → S → A → List A → Charged (S × List A)) (finish : S → B)
    (env : Z → X) (arg : Z → I)
    {goal : Z → B → Prop} {time : Z → Nat}
    {spec : X → I → B → Prop} {cost : X → I → Nat}
    (captured : (consume (fun z => start (env z) (arg z))
      (fun z => step (env z) (arg z)) finish).RunsIn goal time)
    (family : ∀ x, (consume (start x) (step x) finish).RunsIn (spec x) (cost x))
    (z : Z) : captured.result z = (family (env z)).result (arg z) :=
  repeatWhile.capture_result start (fun p => p.2.length ≠ 0)
    (fun x i p => step x i p.1 (p.2.headD default) p.2.tail)
    (fun p => finish p.1) env arg captured family z

end Engine.consume
