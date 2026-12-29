import BlockFlow.Gen.Shortcut.Arc
import BlockFlow.Core.Graph

/-!
# Ghost routing witnesses for weighted shortcuts

Each intermediate arc records only endpoints and amount. Its correctness
proof carries a routing of that amount in an original graph. Split a
routing proportionally to the consumed and leftover amounts, and add
the two consumed routings to route the new shortcut. Dropping a loop
and applying the triangle inequality never increase total absolute load.
These witnesses are propositions and need not be stored by a provider.
-/

namespace BlockFlow.Gen.Shortcut

open Finset

variable {V : Type*} [DecidableEq V] {n m : ℕ} (G : Digraph n m) (loc : V → Fin n)

/-- Net demand of an arc on the original graph, via an endpoint position map. -/
def Arc.demand (a : Arc V) (v : Fin n) : ℝ :=
  (if loc a.head = v then a.amount else 0) - (if loc a.tail = v then a.amount else 0)

/-- A single arc's routing in the original graph. -/
def Route (a : Arc V) (f : Fin m → ℝ) : Prop := ∀ v, G.inflow f v = a.demand loc v

/-- Absolute load of a list of routing vectors on an original edge. -/
def load (fs : List (Fin m → ℝ)) (e : Fin m) : ℝ := (fs.map fun f => |f e|).sum

/-- There is one routing for each arc occurrence, with a total edge load bound. -/
def Routed (cap : Fin m → ℝ) (es : List (Arc V)) : Prop :=
  ∃ fs, List.Forall₂ (Route G loc) es fs ∧ ∀ e, load fs e ≤ cap e

-- Sketch: The demand is linear in the arc amount, so scaling the original
-- flow by q/a.amount routes the same endpoints with amount q.
omit [DecidableEq V] in
theorem Route.scale {a : Arc V} {f : Fin m → ℝ} (h : Route G loc a f) (ha : a.amount ≠ 0) (q : ℝ) :
    Route G loc {a with amount := q} ((q / a.amount) • f) := by
  intro v
  rw [G.inflow_smul, h]
  unfold Arc.demand
  split_ifs <;> field_simp [ha] <;> ring

-- Sketch: Route each matched fraction of the two arcs and add their flows.
-- At the common position their opposite contributions cancel.
omit [DecidableEq V] in
theorem Route.join {a b : Arc V} {f g : Fin m → ℝ} (hf : Route G loc a f) (hg : Route G loc b g)
    (ha : a.amount ≠ 0) (hb : b.amount ≠ 0) (hab : a.head = b.tail) (q : ℝ) :
    Route G loc (Arc.mk a.tail b.head q) ((q / a.amount) • f + (q / b.amount) • g) := by
  have hf' := Route.scale G loc hf ha q
  have hg' := Route.scale G loc hg hb q
  intro v
  rw [G.inflow_add, hf' v, hg' v]
  simp only [Arc.demand, ← hab]
  ring

-- Sketch: List permutation reorders witnesses with their occurrences. Their
-- absolute load sum is invariant under this reordering.
omit [DecidableEq V] in
theorem Routed.perm {cap : Fin m → ℝ} {es es' : List (Arc V)} (h : Routed G loc cap es)
    (hp : es.Perm es') : Routed G loc cap es' := by
  obtain ⟨fs, hrel, hload⟩ := h
  obtain ⟨gs, hrel', hg⟩ := List.perm_comp_forall₂ hp.symm hrel
  exact ⟨gs, hrel', fun e => by
    unfold load
    rw [(hg.map (fun f => |f e|)).sum_eq]
    exact hload e⟩

/-- Witness vector for any retained positive leftover of an arc. -/
noncomputable def leftoverFlows (a : Arc V) (q : ℝ) (f : Fin m → ℝ) : List (Fin m → ℝ) :=
  if q < a.amount then [((a.amount - q) / a.amount) • f] else []

/-- Witness vector for a joined shortcut, omitted if its endpoints coincide. -/
noncomputable def joinedFlows (a b : Arc V) (q : ℝ) (f g : Fin m → ℝ) : List (Fin m → ℝ) :=
  if a.tail = b.head then [] else [(q / a.amount) • f + (q / b.amount) • g]

/-- Routing witnesses corresponding occurrencewise to all replacement arcs. -/
noncomputable def spliceFlows (a b : Arc V) (f g : Fin m → ℝ) : List (Fin m → ℝ) :=
  leftoverFlows a (a.taken b) f ++ leftoverFlows b (a.taken b) g ++ joinedFlows a b (a.taken b) f g

-- Sketch: A retained leftover is routed by the corresponding scaled vector;
-- empty leftovers need no witness.
omit [DecidableEq V] in
theorem route_leftover {a : Arc V} {f : Fin m → ℝ} (ha : a.Valid) (hf : Route G loc a f) (q : ℝ) :
    List.Forall₂ (Route G loc) (a.leftover q) (leftoverFlows a q f) := by
  unfold Arc.leftover leftoverFlows
  split_ifs
  · exact .cons (Route.scale G loc hf ha.1.ne' _) .nil
  · exact .nil

-- Sketch: If retained, the shortcut has the sum of the two scaled witnesses.
theorem route_joined {a b : Arc V} {f g : Fin m → ℝ} (ha : a.Valid) (hb : b.Valid)
    (hf : Route G loc a f) (hg : Route G loc b g) (hab : a.head = b.tail) (q : ℝ) :
    List.Forall₂ (Route G loc) (a.joined b q) (joinedFlows a b q f g) := by
  unfold Arc.joined joinedFlows
  split_ifs
  · exact .nil
  · exact .cons (Route.join G loc hf hg ha.1.ne' hb.1.ne' hab q) .nil

-- Sketch: Concatenate the separate lists of leftover and joined witnesses.
theorem route_splice {a b : Arc V} {f g : Fin m → ℝ} (ha : a.Valid) (hb : b.Valid)
    (hf : Route G loc a f) (hg : Route G loc b g) (hab : a.head = b.tail) :
    List.Forall₂ (Route G loc) (a.splice b) (spliceFlows a b f g) := by
  exact List.rel_append (List.rel_append (route_leftover G loc ha hf (a.taken b))
    (route_leftover G loc hb hg (a.taken b))) (route_joined G loc ha hb hf hg hab _)

-- Sketch: A list concatenation adds the two absolute edge loads.
theorem load_append (fs gs : List (Fin m → ℝ)) (e : Fin m) :
    load (fs ++ gs) e = load fs e + load gs e := by simp [load]

-- Sketch: The leftover amount is a nonnegative fraction of the original arc,
-- and if the leftover vanishes the bound is zero as well.
omit [DecidableEq V] in
theorem load_leftover {a : Arc V} {q : ℝ} (ha : a.Valid) (hq : q ≤ a.amount)
    (f : Fin m → ℝ) (e : Fin m) :
    load (leftoverFlows a q f) e ≤ ((a.amount - q) / a.amount) * |f e| := by
  have hn : 0 ≤ (a.amount - q) / a.amount := div_nonneg (sub_nonneg.mpr hq) ha.1.le
  unfold leftoverFlows
  split_ifs
  · simp [load, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hn]
  · simpa [load] using mul_nonneg hn (abs_nonneg (f e))

-- Sketch: Both matched fractions are nonnegative. Apply the triangle
-- inequality to their sum, or drop the absent self-loop's load entirely.
theorem load_joined {a b : Arc V} {q : ℝ} (ha : a.Valid) (hb : b.Valid) (hq : 0 ≤ q)
    (f g : Fin m → ℝ) (e : Fin m) : load (joinedFlows a b q f g) e ≤
      (q / a.amount) * |f e| + (q / b.amount) * |g e| := by
  have h₁ := div_nonneg hq ha.1.le
  have h₂ := div_nonneg hq hb.1.le
  unfold joinedFlows
  split_ifs
  · simpa [load] using add_nonneg (mul_nonneg h₁ (abs_nonneg (f e))) (mul_nonneg h₂ (abs_nonneg (g e)))
  · simp only [load, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂])

-- Sketch: Sum the three bounds. For each old arc its consumed and unused
-- fractions add to one, so the new load is at most the original total.
theorem load_splice {a b : Arc V} (ha : a.Valid) (hb : b.Valid) (f g : Fin m → ℝ) (e : Fin m) :
    load (spliceFlows a b f g) e ≤ |f e| + |g e| := by
  obtain ⟨hq, hqa, hqb⟩ := Arc.taken_bounds ha hb
  unfold spliceFlows
  rw [load_append, load_append]
  calc
    _ ≤ ((a.amount - a.taken b) / a.amount) * |f e| +
        ((b.amount - a.taken b) / b.amount) * |g e| +
        ((a.taken b / a.amount) * |f e| + (a.taken b / b.amount) * |g e|) :=
      add_le_add (add_le_add (load_leftover ha hqa f e) (load_leftover hb hqb g e))
        (load_joined ha hb hq.le f g e)
    _ = _ := by field_simp [ha.1.ne', hb.1.ne']; ring

-- Sketch: Take the original list's first two routing witnesses. Replace them
-- occurrencewise by the splice witnesses and keep the other vectors unchanged.
-- Apply the per-edge load estimate to the replaced portion.
theorem Routed.splice {cap : Fin m → ℝ} {a b : Arc V} {es : List (Arc V)}
    (h : Routed G loc cap (a :: b :: es)) (ha : a.Valid) (hb : b.Valid) (hab : a.head = b.tail) :
    Routed G loc cap (a.splice b ++ es) := by
  obtain ⟨fs, hrel, hload⟩ := h
  obtain ⟨f, fs₁, hf, hrel₁, he₁⟩ := List.forall₂_cons_left_iff.mp hrel
  obtain ⟨g, fs₂, hg, hrel₂, he₂⟩ := List.forall₂_cons_left_iff.mp hrel₁
  rw [he₁, he₂] at hload
  refine ⟨spliceFlows a b f g ++ fs₂, List.rel_append (route_splice G loc ha hb hf hg hab) hrel₂, ?_⟩
  intro e
  rw [load_append]
  have he := load_splice ha hb f g e
  exact (add_le_add he (le_refl (load fs₂ e))).trans (by simpa [load, add_assoc] using hload e)

end BlockFlow.Gen.Shortcut
