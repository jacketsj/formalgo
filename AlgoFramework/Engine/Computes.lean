import Engine.Expansion

/-! A pure description of the result of a kernel. The description need not be
efficient or even computable. It tells callers what to substitute for a result
once they have a run. Termination and the price of a run are separate facts. -/
namespace Engine.Kernel

variable {A B C : Type}

structure Computes (p : Kernel A B) (f : A → B) : Prop where
  eq : ∀ {x y k}, p.run x y k → y = f x

namespace Computes
variable {p q : Kernel A B} {f h : A → B} {r : Kernel B C} {g : B → C}

theorem action (f : A → B) : (act f).Computes f := ⟨fun h => h.1⟩

theorem thenDo (hp : p.Computes f) (hr : r.Computes g) :
    (p.thenDo r).Computes (fun x => g (f x)) := by
  constructor
  rintro x z k ⟨y, _, _, left, right, _⟩
  exact (hr.eq right).trans (congrArg g (hp.eq left))

theorem first (hp : p.Computes f) (C : Type) :
    (p.first C).Computes (fun x => (f x.1, x.2)) :=
  ⟨fun h => Prod.ext (hp.eq h.1) h.2⟩

theorem second (hp : p.Computes f) (C : Type) :
    (p.second C).Computes (fun x => (x.1, f x.2)) :=
  ⟨fun h => Prod.ext h.2 (hp.eq h.1)⟩

theorem branch (test : A → Prop) [DecidablePred test] (hp : p.Computes f)
    (hq : q.Computes h) :
    (Kernel.branch test p q).Computes (fun x => if test x then f x else h x) := by
  constructor
  rintro x y k (⟨ht, _, left, _⟩ | ⟨ht, _, right, _⟩)
  · exact (hp.eq left).trans (if_pos ht).symm
  · exact (hq.eq right).trans (if_neg ht).symm

theorem of_expansion {n : Nat} (e : Expansion p q n) (hq : q.Computes f) :
    p.Computes f := by
  constructor
  intro x y k h
  obtain ⟨j, hr, _⟩ := e.run _ _ _ h
  exact hq.eq hr

theorem value {x : A} {P : B → Prop} {n : Nat} (hp : p.Computes f) (h : p.Meets x P n) :
    P (f x) := by
  obtain ⟨y, k, run, post, _⟩ := h
  exact hp.eq run ▸ post

end Computes
end Engine.Kernel
