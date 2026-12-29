import Engine.Call
import Engine.Algorithm

/-! A certified mathematical operation can become a reusable deterministic
plan without changing its kernel. A uniform time estimate supplies the
plan's single abstract cost function. -/
namespace Engine.Kernel

variable {A B X : Type} {p : Kernel A B} {f : A → B} {time : A → Nat}
  {goal : A → B → Prop}

/-- An exact functional specification already supplies all parts of a
reusable algorithm. -/
def Solves.algorithm (h : p.Solves (fun x y => y = f x) time) : Algorithm f :=
  ⟨p, time, h⟩

/-- A result specification determining a function can be reused as a
functional plan at the same cost. -/
def Solves.asFunction (h : p.Solves goal time) (unique : ∀ x y, goal x y → y = f x) :
    Algorithm f :=
  (h.refine unique).algorithm

/-- Select the uniform coefficient of a time theorem once, for every
future invocation of its algorithm. -/
noncomputable def RunsIn.algorithm (h : p.RunsIn (fun x y => y = f x) time) : Algorithm f :=
  h.choose_spec.algorithm

theorem RunsIn.algorithm_dominated (h : p.RunsIn (fun x y => y = f x) time) :
    Dominated h.algorithm.cost time :=
  ⟨h.choose, fun _ => le_rfl⟩

/-- Keep the original coefficient when a relational specification
determines a unique mathematical result. -/
noncomputable def RunsIn.asFunction (h : p.RunsIn goal time)
    (unique : ∀ x y, goal x y → y = f x) : Algorithm f :=
  h.choose_spec.asFunction unique

theorem RunsIn.asFunction_dominated (h : p.RunsIn goal time)
    (unique : ∀ x y, goal x y → y = f x) :
    Dominated (h.asFunction unique).cost time :=
  ⟨h.choose, fun _ => le_rfl⟩

/-- A caller may use a result theorem under its own precondition and
price estimate, without re-establishing the operation's correctness. -/
theorem RunsIn.tripleUse (h : p.RunsIn goal time)
    {P : X → A → Prop} {Q : X → B → Prop} {cost : X → Nat}
    (post : ∀ x a b, P x a → goal a b → Q x b)
    (price : ∀ x a, P x a → time a ≤ cost x) :
    p.Triple P Q cost :=
  h.triple.use (fun x a hp => ⟨a, rfl, price x a hp, fun b hb => post x a b hp hb⟩)

end Engine.Kernel

namespace Engine.Algorithm

variable {A B : Type} {f : A → B}

/-- An algorithm already proves its own functional time theorem. -/
theorem runsIn (a : Algorithm f) : a.kernel.RunsIn (fun x y => y = f x) a.cost :=
  a.correct.runsIn

end Engine.Algorithm
