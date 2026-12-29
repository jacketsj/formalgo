import Engine.Interface
import Engine.ClientComposition

/-! Adaptive clients. Prove the loop once using a mathematical interface.
A legal response can depend on the whole conversation. Replacing a
component preserves the resulting answer and asymptotic bound. -/
namespace Engine.Interface
variable {A B C P I O M : Type}

/-- Set up the component, repeatedly exchange requests and replies,
then return a result computed from the final client state. -/
def drive (a : Interface P I O M) (configure : A → P) (init : A → C)
    (more : C → Prop) (ask : C → I) (update : C → O → C) (finish : C → B) :
    Client a.Accepts A B :=
  ⟨fun d => (d.interact more ask update finish).prepare (fun x => (configure x, init x))⟩

variable {a : Interface P I O M} {configure : A → P} {init : A → C}
    {more : C → Prop} {ask : C → I} {update : C → O → C} {finish : C → B}
    {goal : A → B → Prop} {time : A → Nat} {valid : A → Prop}

namespace drive

/-- Pay the advertised setup price once. Each legal request costs its
advertised price plus one unit of progress. The client can use a
different potential and invariant for each input. -/
theorem fundedFor (inv : A → C → M → Prop) (left : A → C → M → Nat)
    (start : ∀ x, valid x → let m := (a.spec (configure x)).initial
      inv x (init x) m ∧ a.build (configure x) + left x (init x) m ≤ time x)
    (legal : ∀ x c m, inv x c m → more c → a.legal (configure x) m (ask c))
    (move : ∀ x c m o n, inv x c m → more c → (a.spec (configure x)).step (ask c) m o n →
      inv x (update c o) n ∧
      a.fee (configure x) m (ask c) + 1 + left x (update c o) n ≤ left x c m)
    (stop : ∀ x c m, inv x c m → ¬ more c → goal x (finish c)) :
    (a.drive configure init more ask update finish).RunsFor valid goal time := by
  rintro d ⟨K, h⟩
  refine ⟨K + 3, ?_⟩
  rintro x _ ⟨rfl, hx⟩
  obtain ⟨rep, credit, s, j, op, setup, related, paid⟩ := h (configure x)
  obtain ⟨hi, bound⟩ := start x hx
  let reserve (y : d.State × C) (m : M) := credit y.1 m + (K + 3) * left x y.2 m
  have looped := Kernel.meets_loop_with_witness
    (g := fun y : d.State × C => more y.2) (body := Kernel.interactStep d.call ask update)
    (fun y m => rep y.1 m ∧ inv x y.2 m) reserve
    (x := (s, init x)) (m := (a.spec (configure x)).initial) (initial := ⟨related, hi⟩)
  have step : ∀ y m, rep y.1 m ∧ inv x y.2 m → more y.2 → ∃ z n k,
      (Kernel.interactStep d.call ask update).run y z k ∧ (rep z.1 n ∧ inv x z.2 n) ∧
        1 + k + reserve z n ≤ reserve y m := by
    rintro ⟨t, c⟩ m ⟨ht, hc⟩ active
    obtain ⟨u, o, k, n, run, allowed, next, price⟩ := op (ask c) t m ht (legal x c m hc active)
    obtain ⟨ok, drop⟩ := move x c m o n hc active allowed
    refine ⟨(u, update c o), n, 1 + k + 1, Kernel.interactStep_run run, ⟨next, ok⟩, ?_⟩
    have le := Nat.mul_le_mul_left (K + 3) drop
    rw [Nat.mul_add, Nat.add_mul K 3] at le
    dsimp only [reserve] at price ⊢
    omega
  obtain ⟨z, k, run, ⟨done, n, _, hz⟩, cost⟩ := looped step
  refine ⟨finish z.2, 1 + (j + k + 1), ?_, stop x z.2 n hz done, ?_⟩
  · exact ⟨(configure x, init x), 1, j + k + 1, ⟨rfl, rfl⟩,
      ⟨z, j + k, 1, ⟨(s, init x), j, k, ⟨setup, rfl⟩, run, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · have le := Nat.mul_le_mul_left (K + 3) bound
    rw [Nat.mul_add, Nat.add_mul K 3] at le
    dsimp only [reserve] at cost paid
    rw [Nat.mul_add, Nat.mul_one] at paid
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem funded (inv : A → C → M → Prop) (left : A → C → M → Nat)
    (start : ∀ x, let m := (a.spec (configure x)).initial
      inv x (init x) m ∧ a.build (configure x) + left x (init x) m ≤ time x)
    (legal : ∀ x c m, inv x c m → more c → a.legal (configure x) m (ask c))
    (move : ∀ x c m o n, inv x c m → more c → (a.spec (configure x)).step (ask c) m o n →
      inv x (update c o) n ∧
      a.fee (configure x) m (ask c) + 1 + left x (update c o) n ≤ left x c m)
    (stop : ∀ x c m, inv x c m → ¬ more c → goal x (finish c)) :
    (a.drive configure init more ask update finish).RunsIn goal time :=
  (fundedFor inv left (fun x _ => start x) legal move stop).total

/-- At a constant price per request a decreasing natural rank suffices. -/
theorem ranked {spec : P → Protocol I O M}
    (inv : A → C → M → Prop) (rank : A → C → M → Nat)
    (start : ∀ x, let m := (spec (configure x)).initial
      inv x (init x) m ∧ rank x (init x) m ≤ time x)
    (move : ∀ x c m o n, inv x c m → more c → (spec (configure x)).step (ask c) m o n →
      inv x (update c o) n ∧ rank x (update c o) n < rank x c m)
    (stop : ∀ x c m, inv x c m → ¬ more c → goal x (finish c)) :
    ((flat spec).drive configure init more ask update finish).RunsIn goal time := by
  refine funded inv rank ?_ (fun _ _ _ _ _ => trivial) ?_ stop
  · intro x
    simpa only [flat, Nat.zero_add] using start x
  · intro x c m o n hi hg hs
    obtain ⟨ok, lt⟩ := move x c m o n hi hg hs
    exact ⟨ok, by simp only [flat, Nat.zero_add]; omega⟩

end drive
end Engine.Interface
