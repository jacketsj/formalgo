import Engine.ServiceKernel

/-! An adaptive caller chooses requests and decides when to stop using its
own client state. Its correctness, progress and work argument refer to the
logical protocol state. A local service certificate supplies the private
implementation state independently of that argument. -/
namespace Engine.Kernel
variable {A B C I O S M : Type}

/-- A mathematical witness can change throughout a loop without becoming
part of the state that its kernel implements. -/
theorem meets_loop_with_witness {g : A → Prop} {body : Kernel A A}
    (I : A → M → Prop) (credit : A → M → Nat)
    (step : ∀ x m, I x m → g x → ∃ y n k,
      body.run x y k ∧ I y n ∧ 1 + k + credit y n ≤ credit x m)
    {x : A} {m : M} (initial : I x m) :
    (loop g body).Meets x (fun y => ¬ g y ∧ ∃ n, I y n) (credit x m + 1) := by
  let lift : Kernel (A × M) (A × M) := ⟨fun x y k => body.run x.1 y.1 k⟩
  have erase {u v : A × M} {k : Nat} (h : Repeat (fun z => g z.1) lift u v k) :
      Repeat g body u.1 v.1 k := by
    induction h with
    | stop hg => exact .stop hg
    | step hg hb _ ih => exact .step hg hb ih
  have progress (z : A × M) (hi : I z.1 z.2) (hg : g z.1) :
      ∃ u k, lift.run z u k ∧ I u.1 u.2 ∧ 1 + k + credit u.1 u.2 ≤ credit z.1 z.2 := by
    obtain ⟨y, n, k, hr, hn, hc⟩ := step z.1 z.2 hi hg
    exact ⟨(y, n), k, hr, hn, hc⟩
  obtain ⟨⟨y, n⟩, k, hr, ⟨hi, hg⟩, hk⟩ :=
    meets_loop (g := fun z => g z.1) (body := lift) (fun z => I z.1 z.2)
      (fun z => credit z.1 z.2) progress (x := (x, m)) initial
  exact ⟨y, k, erase hr, ⟨hg, n, hi⟩, hk⟩

/-- One request-response step. The service state is the first component and
is preserved in that position when preparing and consuming the request. -/
def interactStep (p : Kernel (S × I) (S × O)) (ask : C → I) (respond : C → O → C) :
    Kernel (S × C) (S × C) :=
  ((p.first C).prepare (fun x => ((x.1, ask x.2), x.2))).map
    (fun y => (y.1.1, respond y.2 y.1.2))

theorem interactStep_run {p : Kernel (S × I) (S × O)} {ask : C → I} {respond : C → O → C}
    {s t : S} {c : C} {o : O} {k : Nat} (h : p.run (s, ask c) (t, o) k) :
    (interactStep p ask respond).run (s, c) (t, respond c o) (1 + k + 1) :=
  ⟨((t, o), c), 1 + k, 1, ⟨((s, ask c), c), 1, k, ⟨rfl, rfl⟩, ⟨h, rfl⟩, rfl⟩,
    ⟨rfl, rfl⟩, rfl⟩

/-- Repeat the interaction while the client is active. -/
def interact (p : Kernel (S × I) (S × O)) (g : C → Prop) (ask : C → I) (respond : C → O → C) :
    Kernel (S × C) (S × C) :=
  loop (fun x => g x.2) (interactStep p ask respond)

namespace Serves
variable {p : Kernel (S × I) (S × O)} {spec : Protocol I O M}
    {rep : S → M → Prop} {credit : S → Nat} {fee : I → Nat}

/-- Substitute any implementation of the service into an abstract client
argument. Every allowed reply must preserve the client invariant and pay
for its request, a guard, and the two actions that exchange it. -/
theorem interact (h : p.Serves spec rep credit fee) (g : C → Prop)
    (ask : C → I) (respond : C → O → C) (inv : C → M → Prop) (potential : C → M → Nat)
    (advance : ∀ c m o n, inv c m → g c → spec.step (ask c) m o n →
      inv (respond c o) n ∧ fee (ask c) + 3 + potential (respond c o) n ≤ potential c m)
    {s : S} {c : C} {m : M} (related : rep s m) (initial : inv c m) :
    (Kernel.interact p g ask respond).Meets (s, c)
      (fun y => ¬ g y.2 ∧ ∃ n, rep y.1 n ∧ inv y.2 n) (credit s + potential c m + 1) := by
  refine meets_loop_with_witness (g := fun x : S × C => g x.2)
    (body := interactStep p ask respond) (fun x m => rep x.1 m ∧ inv x.2 m)
    (fun x m => credit x.1 + potential x.2 m) ?_ (x := (s, c)) (m := m) ⟨related, initial⟩
  rintro ⟨s, c⟩ m ⟨hr, hi⟩ hg
  obtain ⟨t, o, k, n, hrun, hlegal, hrep, hpaid⟩ := h (ask c) s m hr
  obtain ⟨hnext, hpot⟩ := advance c m o n hi hg hlegal
  refine ⟨(t, respond c o), n, 1 + k + 1, interactStep_run hrun, ⟨hrep, hnext⟩, ?_⟩
  change 1 + (1 + k + 1) + (credit t + potential (respond c o) n) ≤ credit s + potential c m
  omega

/-- With a constant fee, the caller need only supply an invariant and a
strictly decreasing natural-valued rank. All loop and exchange overhead is
included in the resulting bound. -/
theorem interact_rank {f : Nat} (h : p.Serves spec rep credit (fun _ => f)) (g : C → Prop)
    (ask : C → I) (respond : C → O → C) (inv : C → M → Prop) (rank : C → M → Nat)
    (advance : ∀ c m o n, inv c m → g c → spec.step (ask c) m o n →
      inv (respond c o) n ∧ rank (respond c o) n < rank c m)
    {s : S} {c : C} {m : M} (related : rep s m) (initial : inv c m) :
    (Kernel.interact p g ask respond).Meets (s, c)
      (fun y => ¬ g y.2 ∧ ∃ n, rep y.1 n ∧ inv y.2 n) (credit s + (f + 3) * rank c m + 1) := by
  apply h.interact g ask respond inv (fun c m => (f + 3) * rank c m) _ related initial
  intro c m o n hi hg move
  obtain ⟨hnext, hdrop⟩ := advance c m o n hi hg move
  have hpay := Nat.mul_le_mul_left (f + 3) (Nat.succ_le_of_lt hdrop)
  rw [Nat.mul_succ] at hpay
  exact ⟨hnext, by omega⟩

end Serves

/-- Initialize the private service and the client, then return a projection
of the stopped client's state. -/
def interactFrom (p : Kernel (S × I) (S × O)) (start : S) (init : A → C)
    (g : C → Prop) (ask : C → I) (respond : C → O → C) (result : C → B) : Kernel A B :=
  ((interact p g ask respond).prepare (fun x => (start, init x))).map (fun y => result y.2)

/-- The complete caller proof may remember the original input. The only
implementation-specific facts are the service certificate and its initial
representation. -/
theorem Serves.interact_solves {p : Kernel (S × I) (S × O)} {spec : Protocol I O M}
    {rep : S → M → Prop} {credit : S → Nat} {fee : I → Nat}
    (h : p.Serves spec rep credit fee) {start : S} (related : rep start spec.initial)
    (init : A → C) (g : C → Prop) (ask : C → I) (respond : C → O → C) (result : C → B)
    (inv : A → C → M → Prop) (potential : A → C → M → Nat)
    (initial : ∀ x, inv x (init x) spec.initial)
    (advance : ∀ x c m o n, inv x c m → g c → spec.step (ask c) m o n →
      inv x (respond c o) n ∧ fee (ask c) + 3 + potential x (respond c o) n ≤ potential x c m)
    {goal : A → B → Prop} (finish : ∀ x c m, inv x c m → ¬ g c → goal x (result c)) :
    (interactFrom p start init g ask respond result).Solves goal
      (fun x => credit start + potential x (init x) spec.initial + 3) := by
  intro x
  have hloop := h.interact g ask respond (inv x) (potential x) (advance x) related (initial x)
  have hinit := Meets.prepare (fun x => (start, init x)) hloop
  exact (hinit.map (fun y => result y.2) (fun y ⟨hg, n, _, hi⟩ => finish x y.2 n hi hg)).weaken
    (fun _ hy => hy) (by
      change 1 + (credit start + potential x (init x) spec.initial + 1) + 1 ≤
        credit start + potential x (init x) spec.initial + 3
      omega)

end Engine.Kernel
