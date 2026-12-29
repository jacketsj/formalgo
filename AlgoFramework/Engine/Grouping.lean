import Engine.Optimum
import Engine.Selection
import Mathlib.Data.Nat.Basic

namespace Engine.Optimum

variable {K J V : Type}

/-- Select a minimum-scored representative among the available member results. -/
def group {K J V : Type} (score : V → Nat) (members : J → List K)
    (out : K → Option V) : J → Option V :=
  fun j => Engine.Selection.chooseMin score ((members j).filterMap out)

/-- A minimum among the member optima is a minimum over their union. -/
theorem grouped {R : K → V → Prop} {score : V → Nat} {out : K → Option V}
    (h : Engine.Optimum R (fun x y => score x ≤ score y) out)
    (members : J → List K) :
    Engine.Optimum (fun j v => ∃ k ∈ members j, R k v)
      (fun x y => score x ≤ score y) (group score members out) := by
  intro j
  let candidates := (members j).filterMap out
  change match Engine.Selection.chooseMin score candidates with
    | none => ¬ ∃ v k, k ∈ members j ∧ R k v
    | some v => (∃ k ∈ members j, R k v) ∧
        ∀ w, (∃ k ∈ members j, R k w) → score v ≤ score w
  have representative {k w} (hk : k ∈ members j) (hw : R k w) :
      ∃ v ∈ candidates, score v ≤ score w := by
    have optimal := h k
    cases found : out k with
    | none =>
      rw [found] at optimal
      exact (optimal ⟨w, hw⟩).elim
    | some v =>
      rw [found] at optimal
      exact ⟨v, List.mem_filterMap.mpr ⟨k, hk, found⟩, optimal.2 w hw⟩
  cases selected : Engine.Selection.chooseMin score candidates with
  | none =>
    rintro ⟨w, k, hk, hw⟩
    obtain ⟨v, hv, _⟩ := representative hk hw
    rw [(Engine.Selection.chooseMin_eq_none score candidates).mp selected] at hv
    exact List.not_mem_nil hv
  | some v =>
    obtain ⟨present, minimal⟩ := Engine.Selection.chooseMin_spec score selected
    obtain ⟨k, hk, found⟩ := List.mem_filterMap.mp present
    have optimal := h k
    rw [found] at optimal
    refine ⟨⟨k, hk, optimal.1⟩, ?_⟩
    rintro w ⟨l, hl, hw⟩
    obtain ⟨u, hu, le⟩ := representative hl hw
    exact Nat.le_trans (minimal u hu) le

theorem congr {R T : K → V → Prop} {preferred : V → V → Prop}
    {out : K → Option V} (h : Optimum R preferred out)
    (equiv : ∀ k v, R k v ↔ T k v) : Optimum T preferred out := by
  intro k
  have optimal := h k
  cases found : out k with
  | none =>
    rw [found] at optimal
    rintro ⟨v, hv⟩
    exact optimal ⟨v, (equiv k v).mpr hv⟩
  | some v =>
    rw [found] at optimal
    exact ⟨(equiv k v).mp optimal.1, fun w hw => optimal.2 w ((equiv k w).mpr hw)⟩

end Engine.Optimum
