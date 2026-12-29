import Engine.KernelLaws
import Engine.Nesting
import Engine.Completion

/-! Bounded runs can be exposed to the existing observation language, and
an analyzed transition system can supply the correctness and duration of a
kernel loop. -/
namespace Engine

namespace Dynamics

/-- The mathematical transition system of an ordinary guarded recurrence. -/
def guarded {S O : Type} (g : S → Prop) (next : S → S) (result : S → O) : Dynamics S O where
  step s t := g s ∧ t = next s
  returns s o := ¬ g s ∧ o = result s

end Dynamics

namespace Kernel
variable {A B C : Type} {p q : Kernel A B} {x : A} {P : B → Prop} {n : Nat}

/-- Present exactly the kernel's outputs and work to an observing caller. -/
def counted (p : Kernel A B) (x : A) : Counted B :=
  WriterT.mk (satisfying fun r => p.run x r.1 r.2.toAdd)

def ofCounted (f : A → Counted B) : Kernel A B where
  run x y k := (y, Multiplicative.ofAdd k) ∈ (f x).run.run

@[simp] theorem ofCounted_counted (p : Kernel A B) : ofCounted p.counted = p := by
  cases p
  rfl

@[simp] theorem counted_ofCounted (f : A → Counted B) (x : A) : (ofCounted f).counted x = f x := by
  apply WriterT.ext
  apply Set.ext
  rintro ⟨y, w⟩
  rfl

@[simp] theorem mem_counted {y : B} {k : Nat} :
    (y, Multiplicative.ofAdd k) ∈ (p.counted x).run.run ↔ p.run x y k := Iff.rfl

/-- Sequencing agrees with the caller's additive recording semantics. -/
@[simp] theorem counted_thenDo (p : Kernel A B) (q : Kernel B C) (x : A) :
    (p.thenDo q).counted x = (p.counted x >>= q.counted) := by
  apply WriterT.ext
  rw [WriterT.run_bind 1 (· * ·)]
  apply Set.ext
  rintro ⟨z, w⟩
  change (z, w) ∈ ((p.thenDo q).counted x).run.run ↔
    (z, w) ∈ ((p.counted x).run >>= fun u =>
      (fun v => (v.1, u.2 * v.2)) <$> (q.counted u.1).run).run
  rw [mem_bind]
  change (∃ y i j, p.run x y i ∧ q.run y z j ∧ w.toAdd = i + j) ↔
    ∃ u : B × Multiplicative Nat, p.run x u.1 u.2.toAdd ∧
      ∃ v : C × Multiplicative Nat, q.run u.1 v.1 v.2.toAdd ∧ (v.1, u.2 * v.2) = (z, w)
  constructor
  · rintro ⟨y, i, j, hp, hq, he⟩
    exact ⟨(y, Multiplicative.ofAdd i), hp, (z, Multiplicative.ofAdd j), hq,
      Prod.ext rfl (congrArg Multiplicative.ofAdd he.symm)⟩
  · rintro ⟨⟨y, i⟩, hp, ⟨v, j⟩, hq, he⟩
    cases he
    exact ⟨y, i.toAdd, j.toAdd, hp, hq, rfl⟩

theorem Meets.possible (h : p.Meets x P n) : Possible (p.counted x).outputs := by
  obtain ⟨y, k, hr, _, _⟩ := h
  exact ⟨y, Recording.mem_outputs.mpr ⟨Multiplicative.ofAdd k, hr⟩⟩

/-- A universal result and work guarantee becomes a bounded run certificate
once the computation is known to have an outcome. -/
theorem meets_of_records (live : Possible (p.counted x).outputs)
    (h : Records (p.counted x) (fun y w => P y ∧ w.toAdd ≤ n)) : p.Meets x P n := by
  obtain ⟨y, hy⟩ := live
  obtain ⟨w, hw⟩ := Recording.mem_outputs.mp hy
  exact ⟨y, w.toAdd, hw, (h _ hw).1, (h _ hw).2⟩

/-- Reuse an observation proof after replacing a component, keeping its
reported result and paying at most its observed work. -/
theorem meets_of_matches {spec : Counted B} (live : Possible (p.counted x).outputs)
    (sub : Matches (p.counted x).run spec.run (fun u v => u.1 = v.1 ∧ u.2.toAdd ≤ v.2.toAdd))
    (h : Records spec (fun y w => P y ∧ w.toAdd ≤ n)) : p.Meets x P n := by
  apply meets_of_records live
  exact sub.transfer h (by
    rintro ⟨y, k⟩ ⟨z, l⟩ ⟨eq, le⟩ ⟨hz, hl⟩
    change y = z at eq
    subst z
    exact ⟨hz, Nat.le_trans le hl⟩)

/-- Implementation supplies concrete witnesses for the abstract observations. -/
theorem implements_iff_matches : p.Implements q ↔ ∀ x,
    Matches (q.counted x).run (p.counted x).run (fun u v => u.1 = v.1 ∧ v.2.toAdd ≤ u.2.toAdd) := by
  constructor
  · intro h x u hu
    obtain ⟨j, hr, hj⟩ := h x u.1 u.2.toAdd hu
    exact ⟨(u.1, Multiplicative.ofAdd j), hr, rfl, hj⟩
  · intro h x y k hr
    obtain ⟨⟨z, w⟩, hs, eq, hw⟩ := h x (y, Multiplicative.ofAdd k) hr
    change y = z at eq
    subst z
    exact ⟨w.toAdd, hs, hw⟩

/-- A guarded loop followed by a unit-work projection of its final state. -/
def loopResult (g : A → Prop) (body : Kernel A A) (result : A → B) : Kernel A B :=
  (loop g body).thenDo (act result)

/-- Reuse a mathematical correctness proof and a bound on the number of
moves. Each active state must have a bounded body run implementing a legal
move, and stopping must return the mathematical result. -/
theorem solves_loop_of_dynamics {a : Dynamics A B} {goal : A → B → Prop}
    {cap : A → Nat} {work : Nat} {g : A → Prop} {body : Kernel A A} {result : A → B}
    (correct : a.Correct goal) (duration : a.Duration cap)
    (step : ∀ s, g s → body.Meets s (a.step s) work)
    (done : ∀ s, ¬ g s → a.returns s (result s)) :
    (loopResult g body result).Solves goal (fun s => (1 + work) * cap s + 2) := by
  let b : Dynamics A B := {
    step := fun s t => g s ∧ a.step s t ∧ ∃ k, body.run s t k ∧ k ≤ work
    returns := fun s o => ¬ g s ∧ o = result s }
  have sub : b.Refines a := {
    step := by intro s t h; exact h.2.1
    returns := by
      intro s o h
      obtain ⟨hg, rfl⟩ := h
      exact done s hg }
  have progress (s : A) : (∃ o, b.returns s o) ∨ ∃ t, b.step s t := by
    by_cases hg : g s
    · obtain ⟨t, k, hr, hm, hk⟩ := step s hg
      exact .inr ⟨t, hg, hm, k, hr, hk⟩
    · exact .inl ⟨result s, hg, rfl⟩
  have toRepeat {s t : A} {n : Nat} (path : b.Steps s t n) (stop : ¬ g t) :
      ∃ k, Repeat g body s t k ∧ k ≤ (1 + work) * n + 1 := by
    induction path with
    | nil => exact ⟨1, Repeat.stop stop, by simp⟩
    | @cons s t u n move _ ih =>
      obtain ⟨hg, _, i, hi, hw⟩ := move
      obtain ⟨j, hj, htail⟩ := ih stop
      refine ⟨1 + i + j, Repeat.step hg hi hj, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      omega
  intro s
  obtain ⟨t, m, o, path, finish, hm⟩ := Dynamics.Duration.complete (duration.refine sub)
    (Dynamics.Path.nil (a := b) (fee := fun _ _ => 1) s) (fun u _ => progress u)
  obtain ⟨k, hr, hk⟩ := toRepeat path finish.1
  have hbound := Nat.mul_le_mul_left (1 + work) (show m ≤ cap s by simpa using hm)
  exact ⟨o, k + 1, ⟨t, k, 1, hr, ⟨finish.2, rfl⟩, rfl⟩,
    correct (path.refine sub).reach (sub.returns finish), by
      change k + 1 ≤ (1 + work) * cap s + 2
      omega⟩

/-- For a unit-work update, the duration proof also bounds the kernel's
work, with a guard per iteration and a final projection. -/
theorem solves_action_loop {a : Dynamics A B} {goal : A → B → Prop} {cap : A → Nat}
    {g : A → Prop} {next : A → A} {result : A → B}
    (correct : a.Correct goal) (duration : a.Duration cap)
    (step : ∀ s, g s → a.step s (next s)) (done : ∀ s, ¬ g s → a.returns s (result s)) :
    (loopResult g (act next) result).Solves goal (fun s => 2 * cap s + 2) := by
  apply solves_loop_of_dynamics (work := 1) correct duration _ done
  intro s hg
  exact ⟨next s, 1, ⟨rfl, rfl⟩, step s hg, Nat.le_refl _⟩

/-- The canonical guarded model needs no further correspondence lemmas. -/
theorem solves_guarded_loop {goal : A → B → Prop} {cap : A → Nat} {g : A → Prop}
    {next : A → A} {result : A → B}
    (correct : (Dynamics.guarded g next result).Correct goal)
    (duration : (Dynamics.guarded g next result).Duration cap) :
    (loopResult g (act next) result).Solves goal (fun s => 2 * cap s + 2) :=
  solves_action_loop correct duration (fun _ hg => ⟨hg, rfl⟩) (fun _ hg => ⟨hg, rfl⟩)

end Kernel
end Engine
