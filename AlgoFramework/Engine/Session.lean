import Engine.PartialService
import Engine.Pays

/-! A component session exposes its construction and individual calls as
composable cost assertions. The evolving logical model and accounted
credit can be used in proofs without appearing in the executable state. -/
namespace Engine.Component

variable {P I O M X : Type}

/-- The session assertion describes the private state and stored credit for
any logical model. A call preserves such an assertion at its successor. -/
structure Session (d : Component P I O) (spec : P → Protocol I O M)
    (legal : P → M → I → Prop) (build : P → Nat) (fee : P → M → I → Nat)
    (view : P → M → d.State → Nat → Prop) : Prop where
  init : d.setup.Pays (fun x a k => a = x ∧ k = 0)
    (fun x s k => view x (spec x).initial s k) build
  step : d.call.Pays (fun x : P × M × I => fun a k =>
    legal x.1 x.2.1 x.2.2 ∧ a.2 = x.2.2 ∧ view x.1 x.2.1 a.1 k)
    (fun x b k => ∃ n, (spec x.1).step x.2.2 x.2.1 b.2 n ∧ view x.1 n b.1 k)
    (fun x => fee x.1 x.2.1 x.2.2)

/-- A private service representation supplies a session. The existential
view remembers its local certificate, so no particular representation or
stored-credit function needs to be chosen by the client. -/
theorem ProvidesOn.session {d : Component P I O} {spec : P → Protocol I O M}
    {legal : P → M → I → Prop} {build : P → Nat} {fee : P → M → I → Nat}
    (h : d.ProvidesOn spec legal build fee) : ∃ view, d.Session spec legal build fee view := by
  let view (x : P) (m : M) (s : d.State) (k : Nat) : Prop :=
    ∃ rep credit, d.call.ServesOn (spec x) (legal x) rep credit (fee x) ∧
      rep s m ∧ credit s m = k
  refine ⟨view, ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩⟩
  · intro x a k ha
    obtain ⟨ha, hk⟩ := ha
    subst a
    subst k
    obtain ⟨rep, credit, s, j, call, setup, related, paid⟩ := h x
    refine ⟨s, j, credit s (spec x).initial, setup, ⟨rep, credit, call, related, rfl⟩, ?_⟩
    simp only [Nat.one_mul, Nat.zero_add]
    omega
  · rintro ⟨x, m, i⟩ ⟨s, request⟩ k ⟨allowed, he, hv⟩
    change request = i at he
    subst request
    obtain ⟨rep, credit, call, related, hcredit⟩ := hv
    obtain ⟨t, o, j, n, run, legalStep, related', paid⟩ := call i s m related allowed
    refine ⟨(t, o), j, credit t n, run, ⟨n, legalStep, rep, credit, call, related', rfl⟩, ?_⟩
    change credit s m = k at hcredit
    change j + credit t n ≤ fee x m i + credit s m at paid
    change j + credit t n ≤ k + 1 * (fee x m i + 1)
    simp only [Nat.one_mul]
    omega

namespace Session
variable {d : Component P I O} {spec : P → Protocol I O M} {legal : P → M → I → Prop}
    {build : P → Nat} {fee : P → M → I → Nat} {view : P → M → d.State → Nat → Prop}

/-- Use a session inside a larger logical context. The caller selects the
seed, model and request from that context, makes the required credit
available, and transforms the postcondition for every permitted response.
Any credit unused by the session remains available to the caller. -/
theorem call (h : d.Session spec legal build fee view)
    (seed : X → P) (model : X → M) (request : X → I)
    {U : X → (d.State × I) → Nat → Prop} {V : X → (d.State × O) → Nat → Prop}
    (link : ∀ x a k, U x a k →
      legal (seed x) (model x) (request x) ∧ a.2 = request x ∧
      ∃ i, view (seed x) (model x) a.1 i ∧ i ≤ k ∧
        ∀ b n j, (spec (seed x)).step (request x) (model x) b.2 n →
          view (seed x) n b.1 j → ∃ l, V x b l ∧ l ≤ j + (k - i)) :
    d.call.Pays U V (fun x => fee (seed x) (model x) (request x)) := by
  apply h.step.use
  intro x a k ha
  obtain ⟨admitted, he, i, hv, hi, post⟩ := link x a k ha
  refine ⟨(seed x, model x, request x), i, ⟨admitted, he, hv⟩, hi, le_rfl, ?_⟩
  intro b j hb
  obtain ⟨n, hs, hr⟩ := hb
  exact post b n j hs hr

end Session
end Engine.Component
