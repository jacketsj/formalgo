import Engine.Composition
import Engine.MethodIteration
import Engine.Protocol

/-! Expose just the returning outcomes of an argument. The component
theorems stay in their own vocabulary. No encoding of data or operations
is needed to combine them. -/
namespace Engine

/-- Admit any witness satisfying a mathematical specification. -/
def satisfying {A : Type*} (P : A → Prop) : SetM A := {a | P a}

@[simp] theorem guarantees_satisfying {A : Type*} {P Q : A → Prop} :
    Guarantees (satisfying P) Q ↔ ∀ a, P a → Q a := Iff.rfl

theorem satisfies {A : Type*} (P : A → Prop) : Guarantees (satisfying P) P := fun _ => id

theorem Guarantees.matches {A : Type*} {p : SetM A} {P : A → Prop}
    (h : Guarantees p P) : Matches p (satisfying P) Eq := fun a ha => ⟨a,h a ha,rfl⟩

namespace Dynamics
variable {S T O : Type*} {a : Dynamics S O} {b : Dynamics T O} {P : S → O → Prop}

def results (a : Dynamics S O) (s : S) : SetM O :=
  satisfying fun o => ∃ t, a.Reach s t ∧ a.returns t o

theorem Correct.results (h : a.Correct P) (s : S) : Guarantees (a.results s) (P s) := by
  rintro _ ⟨_,p,e⟩
  exact h p e

theorem Simulates.results {rep : T → S → Prop} (h : b.Simulates a rep)
    {t : T} {s : S} (init : rep t s) : Matches (b.results t) (a.results s) Eq := by
  rintro o ⟨_,p,e⟩
  obtain ⟨v,path,hv⟩ := h.path init p
  exact ⟨o,⟨v,path,h.returns _ _ _ hv e⟩,rfl⟩

/-- A finite prefix bound precludes getting stuck only with a progress law. -/
theorem Duration.possible {cap : S → Nat} (h : a.Duration cap)
    (s : S) (progress : ∀ t, a.Reach s t → (∃ o, a.returns t o) ∨ ∃ u, a.step t u) :
    Possible (a.results s) := by
  suffices go : ∀ n t k, a.Steps s t k → cap s < k + n → Possible (a.results s) from
    go (cap s + 1) s 0 (.nil _) (by omega)
  intro n
  induction n with
  | zero => exact fun _ _ p hl => (Nat.not_lt_of_ge (h p) hl).elim
  | succ n ih =>
    intro t k p hl
    rcases progress t p.reach with ⟨o,e⟩ | ⟨u,step⟩
    · exact ⟨o,t,p.reach,e⟩
    · exact ih u (k + 1) (p.append (.cons step (.nil _))) (by omega)

end Dynamics

namespace Method
variable {Q A B S T : Type} {R : Q → Type} {p : Method R A}

def results (p : Method R A) : SetM A := satisfying p.Returns

theorem Ensures.results {P : A → Prop} (h : p.Ensures P) : Guarantees p.results P :=
  (ensures_iff _ _).mp h

theorem possible (p : Method R A) (answer : ∀ q, Nonempty (R q)) : Possible p.results := by
  induction p with
  | done a => exact ⟨a,.done a⟩
  | call q k ih =>
    obtain ⟨x⟩ := answer q
    obtain ⟨a,ha⟩ := ih x
    exact ⟨a,.call x ha⟩

/-- Interpret a client's requests with a shared, possibly nondeterministic
state. The response type can depend on the question. -/
def interact (p : Method R A) (handle : ∀ q, S → SetM (R q × S)) (s : S) : SetM (A × S) :=
  (p.interpret (M := StateT S SetM) handle).run s

theorem interact_call (q : Q) (k : R q → Method R A)
    (handle : ∀ q, S → SetM (R q × S)) (s : S) :
    (call q k).interact handle s = (handle q s >>= fun x => (k x.1).interact handle x.2) := rfl

@[simp] theorem interact_pure (a : A) (handle : ∀ q, S → SetM (R q × S)) (s : S) :
    (pure a : Method R A).interact handle s = pure (a,s) := rfl

@[simp] theorem interact_ask (q : Q) (handle : ∀ q, S → SetM (R q × S)) (s : S) :
    (ask q).interact handle s = handle q s := bind_pure (handle q s)

@[simp] theorem interact_bind (p : Method R A) (f : A → Method R B)
    (handle : ∀ q, S → SetM (R q × S)) (s : S) :
    (p >>= f).interact handle s =
      (p.interact handle s >>= fun x => (f x.1).interact handle x.2) := by
  unfold interact
  rw [interpret_bind]
  rfl

/-- A local representation change works for every adaptive caller. -/
theorem interact_matches {left : ∀ q, S → SetM (R q × S)}
    {right : ∀ q, T → SetM (R q × T)} (rep : S → T → Prop)
    (step : ∀ q s t, rep s t → Matches (left q s) (right q t)
      (fun x y => x.1 = y.1 ∧ rep x.2 y.2))
    (p : Method R A) {s t} (init : rep s t) :
    Matches (p.interact left s) (p.interact right t) (fun x y => x.1 = y.1 ∧ rep x.2 y.2) := by
  induction p generalizing s t with
  | done a => exact .pure ⟨rfl,init⟩
  | call q k ih =>
    simp only [interact_call]
    apply (step q s t init).bind
    rintro ⟨x,s'⟩ ⟨y,t'⟩ ⟨e,h⟩
    cases e
    exact ih _ h

end Method

theorem OpenIteration.possible {Q S O : Type} {R : Q → Type} {a : OpenIteration R S O}
    {cap : S → Nat} (bound : a.model.Duration cap) (reply : ∀ q, Nonempty (R q)) (s : S) :
    Possible (a.model.results s) := by
  apply bound.possible
  intro t _
  by_cases stop : a.test t = 0
  · exact .inl ⟨a.result t,stop,rfl⟩
  · obtain ⟨u,hu⟩ := (a.next t).possible reply
    exact .inr ⟨u,stop,hu⟩

namespace Protocol
variable {I O A B X : Type} {p : Protocol I O A} {q : Protocol I O B}

def handle (p : Protocol I O A) (i : I) (s : A) : SetM (O × A) :=
  satisfying fun x => p.step i s x.1 x.2

@[simp] theorem guarantees_handle {i : I} {s : A} {P : O × A → Prop} :
    Guarantees (p.handle i s) P ↔ ∀ o t, p.step i s o t → P (o,t) :=
  ⟨fun h o t => h (o,t),fun h ⟨o,t⟩ => h o t⟩

/-- Private state persists across calls and disappears at the client boundary. -/
def observe (p : Protocol I O A) (client : Method (fun _ : I => O) X) : SetM X :=
  Prod.fst <$> client.interact p.handle p.initial

theorem possible (live : ∀ i s, ∃ o t, p.step i s o t)
    (client : Method (fun _ : I => O) X) : Possible (p.observe client) := by
  apply Possible.map
  suffices go : ∀ s, Possible (client.interact p.handle s) from go _
  induction client with
  | done => exact fun _ => possible_pure _
  | call i k ih =>
    intro s
    obtain ⟨o,t,step⟩ := live i s
    obtain ⟨x,hx⟩ := ih o t
    exact ⟨x,mem_bind.mpr ⟨(o,t),step,hx⟩⟩

theorem Refines.observe (h : p.Refines q) (client : Method (fun _ : I => O) X) :
    Matches (p.observe client) (q.observe client) Eq := by
  obtain ⟨rep,init,step⟩ := h
  apply (Method.interact_matches (left := p.handle) (right := q.handle) rep ?_ client init).map
  · exact fun _ _ rel => rel.1
  · rintro i s t hst ⟨o,s'⟩ ho
    obtain ⟨t',out,next⟩ := step i s t o s' hst ho
    exact ⟨(o,t'),out,rfl,next⟩

end Protocol
end Engine
