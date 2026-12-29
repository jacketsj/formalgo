import Engine.TraceLoop

/-! Lift a proof for one representation to a simultaneous guarantee
over all representations of the same input. -/
namespace Engine.Kernel
variable {A B C S X : Type}

/-- All terminating runs at a given input have the same result. -/
def Functional (p : Kernel A B) : Prop :=
  ∀ {x y z i j}, p.run x y i → p.run x z j → y = z

namespace Functional

theorem act (f : A → B) : Functional (Kernel.act f) := by
  intro x y z i j hy hz
  exact hy.1.trans hz.1.symm

theorem thenDo {p : Kernel A B} {q : Kernel B C}
    (hp : Functional p) (hq : Functional q) : Functional (p.thenDo q) := by
  rintro x y z i j ⟨a, _, _, ha, hy, _⟩ ⟨b, _, _, hb, hz, _⟩
  have eq := hp ha hb
  subst b
  exact hq hy hz

theorem loop {p : Kernel S S} (h : Functional p) (g : S → Prop) :
    Functional (Kernel.loop g p) := by
  intro x y z i j hy hz
  change Repeat g p x y i at hy
  change Repeat g p x z j at hz
  induction hy generalizing z j with
  | stop hg =>
    cases hz with
    | stop => rfl
    | step ht _ _ => exact False.elim (hg ht)
  | step hg hb _ ih =>
    cases hz with
    | stop ht => exact False.elim (ht hg)
    | step _ hb' ht =>
      have eq := h hb hb'
      cases eq
      exact ih ht

theorem recurrenceFrom {setup : Kernel A S} {body : Kernel S S}
    (hs : Functional setup) (hb : Functional body) (g : S → Prop) (finish : S → B) :
    Functional (Kernel.recurrenceFrom setup g body finish) :=
  thenDo (thenDo hs (loop hb g)) (act finish)

theorem recurrence {body : Kernel S S} (h : Functional body)
    (init : A → S) (g : S → Prop) (finish : S → B) :
    Functional (Kernel.recurrence init g body finish) :=
  recurrenceFrom (act init) h g finish

/-- A successful bounded run establishes the postcondition for every
terminating run with the same input. -/
theorem ofMeets {p : Kernel A B} (h : Functional p) {a : A} {b : B} {k n : Nat}
    {P : B → Prop} (run : p.run a b k) (meets : p.Meets a P n) : P b := by
  obtain ⟨z, j, hz, hp, _⟩ := meets
  exact (h run hz).symm ▸ hp

/-- The witness may determine the private work estimate. -/
theorem allWithBound {p : Kernel A B} (hp : Functional p)
    {pre : X → A → Prop} {post : X → B → Prop} {time : X → Nat} {work : A → Nat}
    (h : p.Triple pre post time) (bound : ∀ w a, pre w a → time w ≤ work a) :
    p.RunsFor (fun a => ∃ w, pre w a) (fun a b => ∀ w, pre w a → post w b) work := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K, ?_⟩
  rintro a _ ⟨rfl, w, hw⟩
  obtain ⟨y, k, hr, _, hc⟩ := hk w a hw
  refine ⟨y, k, hr, fun v hv => hp.ofMeets hr (hk v a hv), ?_⟩
  exact Nat.le_trans hc (Nat.mul_le_mul_left K (Nat.add_le_add_right (bound w a hw) 1))

/-- Discharge the input promise using any compatible ghost witness
and establish the postcondition for all such witnesses. -/
theorem all {p : Kernel A B} (hp : Functional p)
    {R : A → X → Prop} {post : A → X → B → Prop} {work : A → Nat}
    (h : p.Triple (fun u : A × X => fun a => u.1 = a ∧ R u.1 u.2)
      (fun u => post u.1 u.2) (fun u => work u.1)) :
    p.RunsFor (fun a => ∃ w, R a w) (fun a b => ∀ w, R a w → post a w b) work := by
  have run := hp.allWithBound h (work := work) (by rintro ⟨a,w⟩ b ⟨rfl,_⟩; exact le_rfl)
  exact (run.weaken (fun a ⟨w,hw⟩ => ⟨(a,w), rfl, hw⟩)).refine
    (fun a b _ allPost w hw => allPost (a,w) ⟨rfl, hw⟩)

end Functional
end Engine.Kernel
