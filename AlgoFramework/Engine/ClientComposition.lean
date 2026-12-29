import Engine.Device

/-! Make a dependency choice once, before running on any input.
Independent implementations can be selected separately. For paired
implementations, the second requirement may depend on the first. -/
namespace Engine.Client

universe u v w

variable {D : Type u} {E : Type v} {P : D → Prop} {Q : E → Prop}
  {A B C : Type} {p : Client P A B} {q : Client Q B C}
  {goal : A → B → Prop} {time : A → Nat} {result : B → C → Prop}
  {cost : B → Nat} {estimate : A → Nat}

def thenBuild {F : D → Type w} {admit : ∀ d, F d → Prop}
    (first : Client P A B) (second : ∀ d, Client (admit d) B C) :
    Client (fun d : Sigma F => P d.1 ∧ admit d.1 d.2) A C :=
  ⟨fun d => (first.link d.1).thenDo ((second d.1).link d.2)⟩

namespace RunsIn

theorem link (h : p.RunsIn goal time) {d : D} (implements : P d) :
    (p.link d).RunsIn goal time := h d implements

theorem via (h : p.RunsIn goal time) (f : E → D) (sat : ∀ e, Q e → P (f e)) :
    (p.via f sat).RunsIn goal time :=
  fun e he => h (f e) (sat e he)

theorem thenDo (h : p.RunsIn goal time) (next : q.RunsIn result cost)
    (price : ∀ x y, goal x y → cost y ≤ estimate x) :
    (p.thenDo q).RunsIn (fun x z => ∃ y, goal x y ∧ result y z)
      (fun x => time x + estimate x) :=
  fun d hd => (h d.1 hd.1).thenDo (next d.2 hd.2) price

theorem after {first : Kernel A B} (next : q.RunsIn result cost)
    (h : first.RunsIn goal time)
    (price : ∀ x y, goal x y → cost y ≤ estimate x) :
    (q.after first).RunsIn (fun x z => ∃ y, goal x y ∧ result y z)
      (fun x => time x + estimate x) :=
  fun e he => h.thenDo (next e he) price

theorem before {last : Kernel B C} (h : p.RunsIn goal time)
    (next : last.RunsIn result cost)
    (price : ∀ x y, goal x y → cost y ≤ estimate x) :
    (p.before last).RunsIn (fun x z => ∃ y, goal x y ∧ result y z)
      (fun x => time x + estimate x) :=
  fun d hd => (h d hd).thenDo next price

theorem map {target : A → C → Prop} (h : p.RunsIn goal time) (f : B → C)
    (post : ∀ x y, goal x y → target x (f y)) : (p.map f).RunsIn target time :=
  fun d hd => (h d hd).map f post

theorem refine {target : A → B → Prop} (h : p.RunsIn goal time)
    (post : ∀ x y, goal x y → target x y) : p.RunsIn target time :=
  fun d hd => (h d hd).refine post

theorem thenBuild {F : D → Type w} {admit : ∀ d, F d → Prop}
    {second : ∀ d, Client (admit d) B C}
    (h : p.RunsIn goal time) (next : ∀ d, P d → (second d).RunsIn result cost)
    (price : ∀ x y, goal x y → cost y ≤ estimate x) :
    (p.thenBuild second).RunsIn (fun x z => ∃ y, goal x y ∧ result y z)
      (fun x => time x + estimate x) :=
  fun d hd => (h d.1 hd.1).thenDo (next d.1 hd.1 d.2 hd.2) price

end RunsIn
end Engine.Client
