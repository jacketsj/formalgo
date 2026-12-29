import Engine.Promise

/-! Composition before selecting implementations. A client describes a
family of computations indexed by a supplier. A client theorem quantifies
over *every* supplier satisfying the specified laws. Constants in a time
bound may depend on a supplier, never on the input. -/

namespace Engine
universe u v

structure Client {D : Type u} (requires : D → Prop) (A B : Type) where
  link : D → Kernel A B

namespace Client
variable {D : Type u} {E : Type v} {P : D → Prop} {Q : E → Prop}
    {A B C : Type}

/-- Independent clients keep their own, possibly unrelated, requirements. -/
def both (P : D → Prop) (Q : E → Prop) (d : D × E) : Prop := P d.1 ∧ Q d.2

def thenDo (p : Client P A B) (q : Client Q B C) : Client (both P Q) A C :=
  ⟨fun d => (p.link d.1).thenDo (q.link d.2)⟩

def map (p : Client P A B) (f : B → C) : Client P A C :=
  ⟨fun d => (p.link d).map f⟩

/-- Supply some dependencies or assemble them from a different interface. -/
def via (p : Client P A B) (f : E → D) (_satisfies : ∀ e, Q e → P (f e)) :
    Client Q A B :=
  ⟨fun e => p.link (f e)⟩

def after (q : Client Q B C) (p : Kernel A B) : Client Q A C :=
  ⟨fun e => p.thenDo (q.link e)⟩

def before (p : Client P A B) (q : Kernel B C) : Client P A C :=
  ⟨fun d => (p.link d).thenDo q⟩

def RunsFor (p : Client P A B) (valid : A → Prop) (goal : A → B → Prop)
    (time : A → Nat) : Prop :=
  ∀ d, P d → (p.link d).RunsFor valid goal time

def RunsIn (p : Client P A B) (goal : A → B → Prop) (time : A → Nat) : Prop :=
  ∀ d, P d → (p.link d).RunsIn goal time

namespace RunsFor
variable {p : Client P A B} {q : Client Q B C} {valid : A → Prop} {goal : A → B → Prop}
    {time : A → Nat} {allowed : B → Prop} {result : B → C → Prop}
    {cost : B → Nat} {estimate : A → Nat}

theorem link (h : p.RunsFor valid goal time) {d : D} (implements : P d) :
    (p.link d).RunsFor valid goal time := h d implements

theorem via (h : p.RunsFor valid goal time) (f : E → D) (sat : ∀ e, Q e → P (f e)) :
    (p.via f sat).RunsFor valid goal time :=
  fun e he => h (f e) (sat e he)

theorem thenDo (h : p.RunsFor valid goal time) (next : q.RunsFor allowed result cost)
    (legal : ∀ x y, valid x → goal x y → allowed y)
    (price : ∀ x y, valid x → goal x y → cost y ≤ estimate x) :
    (p.thenDo q).RunsFor valid (fun x z => ∃ y, goal x y ∧ result y z)
      (fun x => time x + estimate x) :=
  fun d hd => (h d.1 hd.1).thenDo (next d.2 hd.2) legal price

theorem after {first : Kernel A B} (next : q.RunsFor allowed result cost)
    (h : first.RunsFor valid goal time)
    (legal : ∀ x y, valid x → goal x y → allowed y)
    (price : ∀ x y, valid x → goal x y → cost y ≤ estimate x) :
    (q.after first).RunsFor valid (fun x z => ∃ y, goal x y ∧ result y z)
      (fun x => time x + estimate x) :=
  fun e he => h.thenDo (next e he) legal price

theorem before {last : Kernel B C} (h : p.RunsFor valid goal time)
    (next : last.RunsFor allowed result cost)
    (legal : ∀ x y, valid x → goal x y → allowed y)
    (price : ∀ x y, valid x → goal x y → cost y ≤ estimate x) :
    (p.before last).RunsFor valid (fun x z => ∃ y, goal x y ∧ result y z)
      (fun x => time x + estimate x) :=
  fun d hd => (h d hd).thenDo next legal price

theorem map {target : A → C → Prop} (h : p.RunsFor valid goal time) (f : B → C)
    (post : ∀ x y, valid x → goal x y → target x (f y)) :
    (p.map f).RunsFor valid target time :=
  fun d hd => (h d hd).map f post

theorem refine {target : A → B → Prop} (h : p.RunsFor valid goal time)
    (post : ∀ x y, valid x → goal x y → target x y) : p.RunsFor valid target time :=
  fun d hd => (h d hd).refine post

theorem bound {larger : A → Nat} (h : p.RunsFor valid goal time)
    (le : ∀ x, valid x → time x ≤ larger x) : p.RunsFor valid goal larger :=
  fun d hd => (h d hd).bound le

theorem total (h : p.RunsFor (fun _ => True) goal time) : p.RunsIn goal time := by
  intro d hd
  obtain ⟨k,hk⟩ := h d hd
  exact ⟨k, fun x => hk x x ⟨rfl,trivial⟩⟩

end RunsFor

theorem RunsIn.assuming {p : Client P A B} {goal : A → B → Prop} {time : A → Nat}
    (h : p.RunsIn goal time) (valid : A → Prop) : p.RunsFor valid goal time := by
  intro d hd
  obtain ⟨k,hk⟩ := h d hd
  refine ⟨k, ?_⟩
  rintro x _ ⟨rfl,_⟩
  exact hk x

end Client
end Engine
