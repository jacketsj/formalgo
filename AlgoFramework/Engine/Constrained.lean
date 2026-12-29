import Engine.Constraint
import Engine.Monitor
import Engine.Grouping

/-! History constraints can be joined independently of the scheduling method. -/
namespace Engine.Routing
variable {K V E Q : Type} {P : List E → Prop} (r : Routing K V E)

/-- The user's predicate applies to the entire derivation, not just its endpoint. -/
def Matching (P : List E → Prop) (k : K) (v : V) := ∃ xs, r.Trace k v xs ∧ P xs

def accepted (c : Constraint E Q P) (k : K) := c.accept.map (k, ·)

theorem matching_iff (c : Constraint E Q P) (k : K) (v : V) :
    (∃ j ∈ accepted (K := K) c k, r.Tracked c.start c.update j v) ↔
      r.Matching P k v := by
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
    obtain ⟨xs,trace,eq⟩ := h
    exact ⟨xs,trace,(c.correct xs).mp (eq.symm ▸ hq)⟩
  · rintro ⟨xs,trace,h⟩
    exact ⟨(k, xs.foldl c.update c.start),
      List.mem_map.mpr ⟨_,(c.correct xs).mpr h,rfl⟩,xs,trace,rfl⟩

variable {r} {score : V → Nat} {R : K → V → Prop}

/-- This part of the proof has no requirements on the implementation. -/
theorem Realizes.matching (h : r.Realizes score R) (c : Constraint E Q P)
    {out : Events.View (K × Q) ((K × Q) × V)}
    (certificate : (r.track c.start c.update).events.Closed (fun x => score x.2) out) :
    Optimum (r.Matching P) (fun x y => score x ≤ score y)
      (Optimum.group score (accepted c) (fun j => (out j).map Prod.snd)) :=
  (((h.track c.start c.update).optimal certificate).grouped (accepted c)).congr
    (r.matching_iff c)

end Engine.Routing
