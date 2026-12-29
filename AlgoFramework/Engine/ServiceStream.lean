import Engine.ChargedService
import Engine.WorkEstimate

/-! A uniform fee and a construction bound suffice to export a stream
theorem. Keep the per-operation contract available to adaptive clients. -/
namespace Engine

variable {P I O M S : Type} {d : Component P I O} {spec : P → Protocol I O M}
  {size : P → Nat} {fee : Nat}

theorem Component.Provides.linear
    (h : d.Provides spec (fun p => size p + 1) (fun _ _ => fee)) :
    d.batch.RunsIn (fun x ys => (spec x.2).accepts x.1 ys)
      (fun x => size x.2 + x.1.length) := by
  apply h.uniform.within
  refine ⟨fee + 3, fun x => ?_⟩
  dsimp
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

/-- For a direct batch proof it suffices to give a view, an invariant
and local credit, independently of the number of requests. -/
theorem service.linear {start : P → Charged S} {step : S → I → Charged (S × O)}
    (fee : Nat) (view : P → S → M) (inv : P → S → Prop) (credit : P → S → Nat)
    (init : ∀ p, inv p (start p).value ∧ view p (start p).value = (spec p).initial ∧
      (start p).cost + credit p (start p).value ≤ size p)
    (move : ∀ p s i, inv p s → let t := step s i; inv p t.value.1 ∧
      (spec p).step i (view p s) t.value.2 (view p t.value.1) ∧
        t.cost + credit p t.value.1 ≤ fee + credit p s) :
    (service start step).batch.RunsIn (fun x ys => (spec x.2).accepts x.1 ys)
      (fun x => size x.2 + x.1.length) :=
  (service.amortized (spec := spec) (build := size) (fee := fun _ => fee)
    view inv credit init move).linear

end Engine
