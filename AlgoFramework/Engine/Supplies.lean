import Engine.Supply

/-! Independent constants introduced at different points in a composition
can all be provided by one initialization. Each use of `Supply` preserves
the work of the original run. Only the final preparation costs a step. -/
namespace Engine.Kernel

structure Supplies {A X B : Type} (init : A → X) (p : Kernel A B) (q : Kernel X B) : Prop where
  run : ∀ {a b k}, p.run a b k → q.run (init a) b k

namespace Supplies

variable {A X B V E : Type} {v : V} {init : A → X}
  {p : Kernel A B} {q : Kernel X B} {r : Kernel (X × V) B}

theorem start (p : Kernel A B) : Supplies id p p where
  run h := h

theorem extend (h : Supplies init p q) (next : Supply v q r) :
    Supplies (fun a => (init a, v)) p r where
  run step := next.run (h.run step)

private theorem meets (h : Supplies init p q) {a : A} {goal : B → Prop} {n : Nat}
    (source : p.Meets a goal n) : (q.prepare init).Meets a goal (n + 1) := by
  obtain ⟨b, k, hr, hb, hk⟩ := source
  exact ⟨b, 1 + k, ⟨init a, 1, k, ⟨rfl, rfl⟩, h.run hr, rfl⟩, hb, by omega⟩

theorem solves (h : Supplies init p q) {goal : A → B → Prop} {time : A → Nat}
    (source : p.Solves goal time) : (q.prepare init).Solves goal (fun x => time x + 1) :=
  fun x => h.meets (source x)

theorem solvesOn (h : Supplies init p q) {d : Domain E A} {goal : E → B → Prop}
    {time : A → Nat} (source : p.SolvesOn d goal time) :
    (q.prepare init).SolvesOn d goal (fun x => time x + 1) :=
  fun x => h.meets (source x)

end Supplies
end Engine.Kernel
