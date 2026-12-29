import Engine.ChargedService
import Engine.PartialBatch
import Engine.Promise

/-! A proof may use facts about the whole request stream such as a
bound on the timestamps. Neither setup nor the individual transitions
receive the stream as an extra argument. -/

namespace Engine.service

variable {P S I O M : Type} {start : P → Charged S} {step : S → I → Charged (S × O)}
    {spec : P → Protocol I O M} {valid : List I × P → Prop}
    {setup : List I × P → Nat}

/-- Use the input to choose an invariant and a private potential.
The request can be any member of the stream. -/
theorem batchFor (fee : Nat) (view : S → M) (inv : List I × P → S → Prop)
    (credit : List I × P → S → Nat)
    (init : ∀ x, valid x → let t := start x.2
      inv x t.value ∧ view t.value = (spec x.2).initial ∧
      t.cost + credit x t.value ≤ setup x)
    (move : ∀ x, valid x → ∀ s i, inv x s → i ∈ x.1 → let t := step s i
      inv x t.value.1 ∧ (spec x.2).step i (view s) t.value.2 (view t.value.1) ∧
      t.cost + credit x t.value.1 ≤ fee + credit x s) :
    (service start step).batch.RunsFor valid
      (fun x ys => (spec x.2).accepts x.1 ys) (fun x => setup x + x.1.length) := by
  refine ⟨fee + 3, ?_⟩
  rintro x _ ⟨rfl, hx⟩
  obtain ⟨ho, hv, hc⟩ := init x hx
  let rep := fun s m => inv x s ∧ view s = m
  have one : (service start step).call.ServesOn (spec x.2) (fun _ i => i ∈ x.1)
      rep (fun s _ => credit x s) (fun _ _ => fee + 1) := by
    apply Kernel.ServesOn.of_call (fee := fun _ _ => fee)
    rintro i s _ ⟨hs, rfl⟩ hi
    obtain ⟨hn, ha, hp⟩ := move x hx s i hs hi
    exact ⟨_, ha, ⟨hn, rfl⟩, hp⟩
  have allowed : (spec x.2).Allowed (fun _ i => i ∈ x.1) (fun _ _ => fee + 1)
      (spec x.2).initial x.1 ((fee + 1) * x.1.length) :=
    Protocol.Allowed.uniform (fun _ => True) (fee + 1) trivial
      (fun _ _ _ hi => ⟨hi, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)
  obtain ⟨z, j, run, ⟨n, trace, _⟩, paid⟩ := one.batch
    (s := (start x.2).value) ⟨ho, hv⟩ allowed
  let k := (start x.2).cost + 1
  refine ⟨z.1, k + j + 1, ⟨z, k + j, 1, ⟨(x.1, (start x.2).value), k, j,
    ⟨⟨rfl, rfl⟩, rfl⟩, run, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, trace.trace, ?_⟩
  dsimp only [k]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at paid ⊢
  omega

/-- Charge work to a quantity that increases. Its ceiling is needed
only on reachable states, and the service does not have to know it. -/
theorem progressFor (fee : Nat) (view : S → M) (inv : List I × P → S → Prop)
    (mark : S → Nat)
    (cap : ∀ x s, valid x → inv x s → (start x.2).cost + mark s ≤ setup x)
    (init : ∀ x, valid x → let t := start x.2
      inv x t.value ∧ view t.value = (spec x.2).initial)
    (move : ∀ x, valid x → ∀ s i, inv x s → i ∈ x.1 → let t := step s i
      inv x t.value.1 ∧ (spec x.2).step i (view s) t.value.2 (view t.value.1) ∧
      mark s + t.cost ≤ mark t.value.1 + fee) :
    (service start step).batch.RunsFor valid
      (fun x ys => (spec x.2).accepts x.1 ys) (fun x => setup x + x.1.length) := by
  apply batchFor fee view inv (fun x s => setup x - ((start x.2).cost + mark s))
  · intro x hx
    obtain ⟨h, hv⟩ := init x hx
    have := cap _ _ hx h
    exact ⟨h, hv, by omega⟩
  · intro x hx s i hs hi
    obtain ⟨h, hv, hc⟩ := move x hx s i hs hi
    have := cap _ _ hx h
    exact ⟨h, hv, by omega⟩

end Engine.service
