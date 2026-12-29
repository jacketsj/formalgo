import BlockFlow.MaxFlow.ResidualReach

/-!
# L7: augmentation along a simple residual path

The signed unit adjustment on a forward residual arc adds one;
on a backward residual arc it subtracts one. A simple path
prepends a fresh vertex, so its first original edge is unused
by the suffix. Summing the signed adjustments respects the
remaining capacities and sends one unit from path start to end.
For a source/sink path this contradicts maximum flow.
-/

namespace BlockFlow.MaxFlow.Input

open Finset

variable (P : Input)

/-- Inflow of the signed adjustment on one edge. -/
-- Sketch: In the inflow sum all terms except the indexed edge vanish.
theorem inflow_single (e : Fin P.m) (v : Fin P.n) (a : ℤ) :
    P.G.inflow (Pi.single e a) v =
      (if P.G.head e = v then a else 0) - (if P.G.tail e = v then a else 0) := by
  unfold Digraph.inflow
  rw [sum_eq_single e]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- A residual arc supplies a signed unit adjustment with the
endpoint balance and the original edge's remaining capacity bounds. -/
-- Sketch: For the forward orientation use +1 and for the reverse
-- orientation use −1; integrality supplies the one-unit slack.
theorem residual_unit {f : Fin P.m → ℕ} (hf : ∀ e, f e ≤ P.cap e)
    {u v : Fin P.n} (h : P.ResidualAdj f u v) :
    ∃ (e : Fin P.m) (a : ℤ),
      ((P.G.tail e = u ∧ P.G.head e = v) ∨ (P.G.head e = u ∧ P.G.tail e = v)) ∧
      (-(f e : ℤ) ≤ a ∧ a ≤ (P.cap e : ℤ) - f e) ∧
      ∀ x, P.G.inflow (Pi.single e a) x =
        (if x = v then 1 else 0) - (if x = u then 1 else 0) := by
  obtain ⟨e, h | h⟩ := h
  · obtain ⟨ht, hh, hslack⟩ := h
    refine ⟨e, 1, Or.inl ⟨ht, hh⟩, ?_, ?_⟩
    · have hslack' : (f e : ℤ) < P.cap e := by exact_mod_cast hslack
      omega
    · intro x
      rw [P.inflow_single, ht, hh]
      simp only [eq_comm (a := v) (b := x), eq_comm (a := u) (b := x)]
  · obtain ⟨hh, ht, hflow⟩ := h
    refine ⟨e, -1, Or.inr ⟨hh, ht⟩, ?_, ?_⟩
    · have hflow' : (0 : ℤ) < f e := by exact_mod_cast hflow
      have hcap' : (f e : ℤ) ≤ P.cap e := by exact_mod_cast hf e
      omega
    · intro x
      rw [P.inflow_single, ht, hh]
      simp only [eq_comm (a := v) (b := x), eq_comm (a := u) (b := x)]
      split_ifs <;> norm_num

namespace ResidualPath

variable {P} {f : Fin P.m → ℕ} {u v : Fin P.n} {S : Finset (Fin P.n)}

/-- A simple residual path yields a capacity-respecting adjustment
with nonzero entries supported on edges whose endpoints lie on
the path, and net unit inflow at the end. -/
-- Sketch: Induct on the path. The first edge touches a fresh vertex,
-- so the suffix adjustment is zero on it. Add the signed arc and
-- telescope the two unit balances.
theorem adjustment (p : P.ResidualPath f u v S) (hf : ∀ e, f e ≤ P.cap e) :
    ∃ d : Fin P.m → ℤ,
      (∀ e, -(f e : ℤ) ≤ d e ∧ d e ≤ (P.cap e : ℤ) - f e) ∧
      (∀ e, d e ≠ 0 → P.G.tail e ∈ S ∧ P.G.head e ∈ S) ∧
      ∀ x, P.G.inflow d x = (if x = v then 1 else 0) - (if x = u then 1 else 0) := by
  induction p with
  | nil v =>
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro e
      have hcap : (f e : ℤ) ≤ P.cap e := by exact_mod_cast hf e
      change -(f e : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ (P.cap e : ℤ) - f e
      constructor <;> omega
    · simp
    · simp [Digraph.inflow]
  | @cons u v w S arc tail fresh ih =>
    obtain ⟨d, hbounds, hsupp, hbal⟩ := ih
    obtain ⟨e, a, hends, hcap, harc⟩ := P.residual_unit hf arc
    have he : d e = 0 := by
      by_contra hne
      have h := hsupp e hne
      rcases hends with hend | hend
      · exact fresh (hend.1 ▸ h.1)
      · exact fresh (hend.1 ▸ h.2)
    let d' : Fin P.m → ℤ := Pi.single e a + d
    refine ⟨d', ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = e
      · subst i
        simpa [d', he] using hcap
      · simpa [d', Pi.single_apply, hi, Ne.symm hi] using hbounds i
    · intro i hi
      by_cases h : i = e
      · subst i
        rcases hends with hend | hend
        · rw [hend.1, hend.2]
          exact ⟨mem_insert_self _ _, mem_insert_of_mem tail.start_mem⟩
        · rw [hend.1, hend.2]
          exact ⟨mem_insert_of_mem tail.start_mem, mem_insert_self _ _⟩
      · have hdi : d i ≠ 0 := by simpa [d', Pi.single_apply, h, Ne.symm h] using hi
        obtain ⟨htail, hhead⟩ := hsupp i hdi
        exact ⟨mem_insert_of_mem htail, mem_insert_of_mem hhead⟩
    · intro x
      change P.G.inflow (Pi.single e a + d) x = _
      rw [P.G.inflow_add, harc, hbal]
      ring

end ResidualPath

/-- A residual path from source to sink gives an integral flow of
one greater value, preserving capacities and conservation. -/
-- Sketch: Choose a simple path and its signed adjustment. The new
-- flow f+d is a nonnegative integer within capacities; the unit
-- endpoint balance preserves all nonterminal equalities.
theorem augment_of_residual {f : Fin P.m → ℕ} (hf : P.IsFlow f)
    (hreach : Relation.ReflTransGen (P.ResidualAdj f) P.s P.t) :
    ∃ g, P.IsFlow g ∧ P.value g = P.value f + 1 := by
  obtain ⟨S, path⟩ := ResidualPath.exists_of_reach hreach
  obtain ⟨d, hbounds, _, hbal⟩ := path.adjustment hf.1
  let z : Fin P.m → ℤ := fun e => (f e : ℤ) + d e
  let g : Fin P.m → ℕ := fun e => (z e).toNat
  have hz (e : Fin P.m) : 0 ≤ z e ∧ z e ≤ P.cap e := by
    have h := hbounds e
    unfold z
    omega
  have hcast : (fun e => (g e : ℤ)) = z := by
    funext e
    exact Int.toNat_of_nonneg (hz e).1
  have hin (v : Fin P.n) : P.G.inflow z v =
      P.G.inflow (fun e => (f e : ℤ)) v + P.G.inflow d v := by
    change P.G.inflow ((fun e => (f e : ℤ)) + d) v = _
    exact P.G.inflow_add _ _ _
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro e
    have he : (g e : ℤ) ≤ P.cap e := by rw [congr_fun hcast e]; exact (hz e).2
    exact_mod_cast he
  · intro v hvs hvt
    rw [hcast, hin, hf.2 v hvs hvt, hbal]
    simp [hvs, hvt]
  · unfold Input.value
    rw [hcast, hin, hbal]
    simp [Ne.symm P.s_ne_t]

/-- The sink is unreachable in the residual graph of a maximum flow. -/
-- Sketch: A residual source/sink path increases the integral flow value.
theorem not_residual_reach_of_max {f : Fin P.m → ℕ} (hf : P.IsMaxFlow f) :
    ¬ Relation.ReflTransGen (P.ResidualAdj f) P.s P.t := by
  intro h
  obtain ⟨g, hg, hval⟩ := P.augment_of_residual hf.1 h
  have hmax := hf.2 g hg
  omega

end BlockFlow.MaxFlow.Input
