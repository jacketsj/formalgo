import Engine.Library.ClosedSets
import Engine.Library.LocalTransfer
import Engine.DifferenceConstraints

namespace Engine.Incidence

variable {V E : Type*}

/-- Every enabled direction bounds its tail label by its head label plus one. -/
def UnitBounds (g : Incidence V E) (enabled : Direction E → Prop)
    (h : V → Nat) : Prop :=
  ∀ a, enabled a → h (g.tail a) ≤ h (g.head a) + 1

namespace UnitBounds

variable {g : Incidence V E} {enabled enabled' : Direction E → Prop} {h : V → Nat}

/-- Along an enabled walk, the tail label is bounded by the endpoint label and length. -/
theorem along (bounds : UnitBounds g enabled h)
    {u v : V} {p : List (Direction E)} (hw : g.Walk u p v)
    (he : ∀ a ∈ p, enabled a) : h u ≤ h v + p.length := by
  induction hw with
  | nil => simp
  | cons a hw ih =>
    have hs := bounds a (he a (by simp))
    have hr := ih (fun b hb => he b (by simp [hb]))
    simp only [List.length_cons]
    omega

/-- The existence of an enabled walk bounds the difference by the vertex count. -/
theorem short [Fintype V] (bounds : UnitBounds g enabled h)
    {u v : V} {p : List (Direction E)} (hw : g.Walk u p v)
    (he : ∀ a ∈ p, enabled a) : h u < h v + Fintype.card V := by
  obtain ⟨q, hq, hqe, _, hlen⟩ := hw.exists_short_enabled he
  have hl := bounds.along hq hqe
  omega

/-- Raising one label preserves the bounds if the old head labels bound the
raised value on every enabled direction leaving the updated vertex. -/
theorem raise [DecidableEq V] (bounds : UnitBounds g enabled h)
    (v : V) (k : Nat) (hle : h v ≤ k)
    (out : ∀ a, enabled a → g.tail a = v → k ≤ h (g.head a) + 1) :
    UnitBounds g enabled (Function.update h v k) := by
  have feasible : DifferenceConstraints.Feasible g.tail g.head (fun _ => (1 : Nat))
      enabled h := bounds
  apply (feasible.update_increase_iff hle).2
  intro a ha ht
  have upper : h ≤ Function.update h v k := le_update_self_iff.mpr hle
  exact (out a ha ht).trans (Nat.add_le_add_right (upper (g.head a)) 1)

/-- Only directions newly enabled require checking when the predicate changes. -/
theorem extend (bounds : UnitBounds g enabled h)
    (check : ∀ a, enabled' a → ¬ enabled a → h (g.tail a) ≤ h (g.head a) + 1) :
    UnitBounds g enabled' h :=
  DifferenceConstraints.Feasible.extend
    (tail := g.tail) (head := g.head) (cost := fun _ => (1 : Nat)) bounds check

/-- Positive inflow reaches a supply vertex through positive slack, giving both
a strict label bound and an enabled outgoing direction. -/
theorem to_supply [DecidableEq V] [Fintype V] [Fintype E]
    {cap x : E → Nat} {u r : V}
    (bounds : UnitBounds g (fun a => 0 < slack cap x a) h)
    (hb : ∀ e, x e ≤ cap e) (hu : 0 < g.inflow x u)
    (hr : ∀ v, v ≠ r → g.net (fun e => (x e : Int)) v ≤ 0) :
    h u < h r + Fintype.card V ∧ ∃ a, g.tail a = u ∧ 0 < slack cap x a := by
  have hn : g.net (fun e => (x e : Int)) u < 0 := by
    unfold inflow at hu
    omega
  obtain ⟨v, p, hw, he, hp, hlen⟩ := g.exists_short_slack_walk_to_pos_net hb hn
  have hv : v = r := by
    by_contra hne
    have := hr v hne
    omega
  subst v
  have hl := bounds.along hw he
  refine ⟨by omega, ?_⟩
  cases hw with
  | nil => omega
  | cons a hw => exact ⟨a, rfl, he a (by simp)⟩

end UnitBounds

end Engine.Incidence
