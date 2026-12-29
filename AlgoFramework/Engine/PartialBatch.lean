import Engine.PartialService

/-! A stream of requests is admitted with an allowance for the total public
fees on every possible logical response path. Private service credit cancels
through the particular execution supplied by its local certificate. -/
namespace Engine

namespace Protocol
variable {I O M : Type}

/-- Each request is legal and affordable in the current model, and every
permitted response leaves the remainder of the stream admitted. -/
def Allowed (spec : Protocol I O M) (legal : M → I → Prop) (fee : M → I → Nat) :
    M → List I → Nat → Prop
  | _, [], _ => True
  | m, i :: rest, allowance =>
    legal m i ∧ fee m i ≤ allowance ∧
      ∀ o n, spec.step i m o n → Allowed spec legal fee n rest (allowance - fee m i)

namespace Allowed
variable {spec : Protocol I O M} {legal : M → I → Prop} {fee : M → I → Nat}

theorem nil (m : M) (allowance : Nat) : spec.Allowed legal fee m [] allowance := trivial

theorem cons {m : M} {i : I} {rest : List I} {allowance : Nat}
    (admitted : legal m i) (paid : fee m i ≤ allowance)
    (next : ∀ o n, spec.step i m o n → spec.Allowed legal fee n rest (allowance - fee m i)) :
    spec.Allowed legal fee m (i :: rest) allowance := ⟨admitted, paid, next⟩

/-- An admitted stream remains admitted with any larger allowance. -/
theorem weaken {m : M} {xs : List I} {a b : Nat}
    (h : spec.Allowed legal fee m xs a) (le : a ≤ b) : spec.Allowed legal fee m xs b := by
  induction xs generalizing m a b with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨ha, hp, hn⟩ := h
    exact ⟨ha, Nat.le_trans hp le, fun o n hs => ih (hn o n hs) (by omega)⟩

/-- Prove admission and a per-request fee bound using a logical invariant
for just the given stream. The invariant must survive every permitted reply. -/
theorem of_invariant (inv : M → Prop) (charge : I → Nat) {m : M} {xs : List I}
    (initial : inv m)
    (admitted : ∀ n i, inv n → i ∈ xs → legal n i ∧ fee n i ≤ charge i)
    (preserved : ∀ n i o r, inv n → i ∈ xs → spec.step i n o r → inv r) :
    spec.Allowed legal fee m xs (xs.map charge).sum := by
  have aux : ∀ rest : List I, (∀ i ∈ rest, i ∈ xs) → ∀ n, inv n →
      spec.Allowed legal fee n rest (rest.map charge).sum := by
    intro rest
    induction rest with
    | nil => intro _ _ _; trivial
    | cons i rest ih =>
      intro contained n hn
      have hi := contained i List.mem_cons_self
      obtain ⟨ha, hp⟩ := admitted n i hn hi
      simp only [List.map_cons, List.sum_cons]
      refine Allowed.cons ha (by omega) ?_
      intro o r hs
      have htail := ih (fun j hj => contained j (List.mem_cons_of_mem _ hj)) r
        (preserved n i o r hn hi hs)
      exact htail.weaken (by omega)
  exact aux xs (fun _ hi => hi) m initial

/-- A uniform fee bound suffices when all admitted requests cost at most the
same allowance and preserve the client's logical invariant. -/
theorem uniform (inv : M → Prop) (c : Nat) {m : M} {xs : List I}
    (initial : inv m)
    (admitted : ∀ n i, inv n → i ∈ xs → legal n i ∧ fee n i ≤ c)
    (preserved : ∀ n i o r, inv n → i ∈ xs → spec.step i n o r → inv r) :
    spec.Allowed legal fee m xs (c * xs.length) := by
  have h := of_invariant inv (fun _ => c) initial admitted preserved
  have heq : ∀ ys : List I, (ys.map (fun _ => c)).sum = c * ys.length := by
    intro ys
    induction ys with
    | nil => simp
    | cons i ys ih => simp [Nat.mul_succ, ih, Nat.add_comm]
  rwa [heq xs] at h

end Allowed
end Protocol

namespace Kernel.ServesOn
variable {S I O M : Type} {p : Kernel (S × I) (S × O)} {spec : Protocol I O M}
    {legal : M → I → Prop} {rep : S → M → Prop} {credit : S → M → Nat}
    {fee : M → I → Nat}

/-- Execute an admitted conversation, paying the actual fees from the given
allowance. The final private credit is retained in the work bound. -/
theorem conversation (h : p.ServesOn spec legal rep credit fee)
    {s : S} {m : M} {xs : List I} {allowance : Nat} (initial : rep s m)
    (allowed : spec.Allowed legal fee m xs allowance) :
    ∃ t os k n, Conversation p s xs t os k ∧ spec.TraceTo m xs n os ∧ rep t n ∧
      k + credit t n ≤ allowance + credit s m + xs.length + 1 := by
  induction xs generalizing s m allowance with
  | nil => exact ⟨s, [], 1, m, .nil s, .nil m, initial, by simp; omega⟩
  | cons i xs ih =>
    obtain ⟨ha, hf, hn⟩ := allowed
    obtain ⟨t, o, k, n, hm, hs, hr, hp⟩ := h i s m initial ha
    obtain ⟨u, os, j, r, htail, htrace, hrep, hbound⟩ := ih hr (hn o n hs)
    refine ⟨u, o :: os, 1 + k + j, r, .cons hm htail, .cons hs htrace, hrep, ?_⟩
    simp only [List.length_cons]
    omega

/-- The batch kernel terminates on an admitted input and produces a valid
logical trace and related final implementation state. -/
theorem batch (h : p.ServesOn spec legal rep credit fee)
    {s : S} {m : M} {xs : List I} {allowance : Nat} (initial : rep s m)
    (allowed : spec.Allowed legal fee m xs allowance) :
    (Kernel.batch p).Meets (xs, s) (fun y => ∃ n, spec.TraceTo m xs n y.1 ∧ rep y.2 n)
      (allowance + credit s m + xs.length + 1) := by
  obtain ⟨t, os, k, n, hr, ht, hrep, hbound⟩ := h.conversation initial allowed
  exact ⟨(os, t), k, hr, ⟨n, ht, hrep⟩, by omega⟩

end Kernel.ServesOn

namespace Component.ProvidesOn
variable {P I O M : Type} {d : Component P I O} {spec : P → Protocol I O M}
    {legal : P → M → I → Prop} {build : P → Nat} {fee : P → M → I → Nat}

/-- A particular admitted input can be processed without any assumption
about the existence of a run on other, potentially illegal inputs. -/
theorem batch (h : d.ProvidesOn spec legal build fee) {x : List I × P} {allowance : Nat}
    (allowed : (spec x.2).Allowed (legal x.2) (fee x.2) (spec x.2).initial x.1 allowance) :
    d.batch.Meets x ((spec x.2).accepts x.1) (build x.2 + allowance + x.1.length + 2) := by
  obtain ⟨rep, credit, s, k, call, setup, initial, paid⟩ := h x.2
  obtain ⟨z, j, run, ⟨n, trace, related⟩, cost⟩ := call.batch initial allowed
  exact ⟨z.1, k + j + 1, ⟨z, k + j, 1, ⟨(x.1, s), k, j, ⟨setup, rfl⟩, run, rfl⟩,
    ⟨rfl, rfl⟩, rfl⟩, trace.trace, by omega⟩

/-- A total client specification follows if its allowance admits every
input. The allowance may itself depend on the entire seed and request stream. -/
theorem batch_solves (h : d.ProvidesOn spec legal build fee) (allowance : List I × P → Nat)
    (allowed : ∀ x, (spec x.2).Allowed (legal x.2) (fee x.2) (spec x.2).initial x.1 (allowance x)) :
    d.batch.Solves (fun x y => (spec x.2).accepts x.1 y)
      (fun x => build x.2 + allowance x + x.1.length + 2) :=
  fun x => h.batch (allowed x)

end Component.ProvidesOn
end Engine
