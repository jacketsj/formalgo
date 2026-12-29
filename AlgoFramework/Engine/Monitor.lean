import Engine.Realization

namespace Engine.Routing

variable {K V E Q : Type}

/-- A derivation records its rules in the order they were fired. -/
inductive Trace (r : Routing K V E) : K → V → List E → Prop
  | seed {k v} : (k, v) ∈ r.seeds → Trace r k v []
  | step {k v xs e} : Trace r k v xs → e ∈ r.rules k →
      Trace r (r.fire v e).1 (r.fire v e).2 (xs ++ [e])

/-- Attach a monitor to each slot and advance it once for every fired rule. -/
def track (r : Routing K V E) (init : Q) (advance : Q → E → Q) :
    Routing (K × Q) V (Q × E) where
  seeds := r.seeds.map fun (k, v) => ((k, init), v)
  rules := fun (k, q) => (r.rules k).map fun e => (q, e)
  fire := fun v (q, e) => (((r.fire v e).1, advance q e), (r.fire v e).2)

/-- The monitor state is the fold of the recorded rules from its initial state. -/
def Tracked (r : Routing K V E) (init : Q) (advance : Q → E → Q)
    (kq : K × Q) (v : V) : Prop :=
  ∃ xs, r.Trace kq.1 v xs ∧ xs.foldl advance init = kq.2

variable {r : Routing K V E} {score : V → Nat} {R : K → V → Prop}

/-- Generation and the existence of a trace coincide before any ranking
or choice of implementation. -/
theorem generated_iff_trace {k : K} {v : V} :
    r.events.Generated (k,v) ↔ ∃ xs, r.Trace k v xs := by
  apply r.generated_iff
  · intro k v hs
    exact ⟨[], .seed hs⟩
  · intro k v e ht he
    obtain ⟨xs, hx⟩ := ht
    exact ⟨xs ++ [e], hx.step he⟩
  · intro P seed step k v ht
    obtain ⟨xs, hx⟩ := ht
    induction hx with
    | seed hs => exact seed hs
    | step _ he ih => exact step ih he

/-- A realized fact has a source derivation with some rule trace. -/
theorem Realizes.traces (h : r.Realizes score R) {k : K} {v : V} :
    R k v ↔ ∃ xs, r.Trace k v xs :=
  (h.model k v).symm.trans generated_iff_trace

/-- Monitoring preserves the score laws and realizes the source traces
indexed by their final monitor states. -/
theorem Realizes.track (h : r.Realizes score R) (init : Q) (advance : Q → E → Q) :
    (r.track init advance).Realizes score (r.Tracked init advance) := by
  apply Realizes.of_induction
  · intro a b e le
    obtain ⟨dest, bound⟩ := h.monotone a b e.2 le
    exact ⟨congrArg (fun k => (k, advance e.1 e.2)) dest, bound⟩
  · intro v e
    exact h.inflationary v e.2
  · intro kq v hs
    change (kq, v) ∈ r.seeds.map (fun (k, w) => ((k, init), w)) at hs
    obtain ⟨⟨k, w⟩, hw, eq⟩ := List.mem_map.mp hs
    cases eq
    exact ⟨[], .seed hw, rfl⟩
  · intro kq v qe ht he
    change qe ∈ (r.rules kq.1).map (fun e => (kq.2, e)) at he
    obtain ⟨e, rule, rfl⟩ := List.mem_map.mp he
    obtain ⟨xs, hx, eq⟩ := ht
    refine ⟨xs ++ [e], hx.step rule, ?_⟩
    change (xs ++ [e]).foldl advance init = advance kq.2 e
    simp [List.foldl_append, eq]
  · intro P seed step kq v ht
    obtain ⟨xs, hx, eq⟩ := ht
    have derive {k v xs} (ht : r.Trace k v xs) : P (k, xs.foldl advance init) v := by
      induction ht with
      | seed hs => exact seed (List.mem_map.mpr ⟨_, hs, rfl⟩)
      | @step k v xs e _ he ih =>
        have membership : (xs.foldl advance init, e) ∈
            (r.track init advance).rules (k, xs.foldl advance init) :=
          List.mem_map.mpr ⟨e, he, rfl⟩
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact step ih membership
    simpa [eq] using derive hx

end Engine.Routing
