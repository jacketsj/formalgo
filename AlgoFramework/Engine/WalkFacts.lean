import Engine.AccessFacts
import Engine.Traversal

namespace Engine.Access

theorem walk_run_zero_fuel (f : Request) (n x i : ℕ) (a : Array ℕ) :
    (walk f n x 0 i).run a = (i, a) := rfl

theorem walk_run_zero_cursor (f : Request) (n x fuel : ℕ) (a : Array ℕ) :
    (walk f n x fuel 0).run a = (0, a) := by
  cases fuel with
  | zero => rfl
  | succ k => rw [walk, if_pos rfl]; rfl

theorem walk_run_succ (f : Request) (n x fuel i : ℕ) (a : Array ℕ) (hi : i ≠ 0) :
    (walk f n x (fuel+1) i).run a =
      let r := (f n i x).run a
      (walk f n x fuel r.1).run r.2 := by
  rw [walk, if_neg hi]
  rfl

theorem Traversal.request_run (p : Traversal) (n i x : ℕ) (a : Array ℕ) :
    (p.request n i x).run a =
      let r := (p.start n i x).run a
      let last := (walk p.step n x n r.1).run r.2
      (p.finish n last.1 x).run last.2 := rfl

/-- Induct on the available visits, exposing only the result of each request. -/
theorem walk_induction (f : Request) (n x : ℕ)
    (P : ℕ → ℕ → Array ℕ → ℕ × Array ℕ → Prop)
    (zeroFuel : ∀ i a, P 0 i a (i, a))
    (zeroCursor : ∀ fuel a, P (fuel+1) 0 a (0, a))
    (step : ∀ fuel i a, i ≠ 0 →
      let r := (f n i x).run a
      let out := (walk f n x fuel r.1).run r.2
      P fuel r.1 r.2 out → P (fuel+1) i a out) :
    ∀ fuel i a, P fuel i a ((walk f n x fuel i).run a) := by
  intro fuel
  induction fuel with
  | zero => exact zeroFuel
  | succ fuel ih =>
    intro i a
    by_cases hi : i = 0
    · subst i
      rw [walk_run_zero_cursor]
      exact zeroCursor fuel a
    · rw [walk_run_succ _ _ _ _ _ _ hi]
      exact step fuel i a hi (ih _ _)

end Engine.Access

macro "walk_step" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := assumption) only [Engine.Access.walk_run_zero_fuel, Engine.Access.walk_run_zero_cursor,
    Engine.Access.walk_run_succ, Engine.Access.Traversal.request_run, Engine.Access.read_bind,
    Engine.Access.write_bind, Engine.Access.read_end, Engine.Access.pure_end,
    Engine.Access.cell_write, Engine.Access.cell_empty, Array.size_setIfInBounds,
    Array.size_replicate, Prod.fst, Prod.snd, if_pos, if_neg, if_true, if_false, $ds,*])
