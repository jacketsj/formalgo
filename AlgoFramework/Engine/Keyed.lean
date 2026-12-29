import Engine.Stage

/-! Deployment of independent stage states in contiguous fixed-width rows. -/
namespace Engine

/-- A physical key identifies the last cell of a complete row. -/
def keyedAddress (w n i : ℕ) : Prop :=
  w - 1 ≤ i ∧ i < n ∧ i % w = w - 1 ∧ 0 < w

instance (w n i : ℕ) : Decidable (keyedAddress w n i) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ < _ ∧ _ = _ ∧ _ < _))

def keyedPack {I : Type} [Fields I] (f : Transition I) : Rule := fun i x cells =>
  let w := Fields.width (S := I)
  if keyedAddress w cells.size i then
    let offset := i - (w - 1)
    let result := f (i / w) x (Fields.load offset cells)
    (result.1, Fields.store offset result.2 cells)
  else (0, cells)

namespace Stage

variable {S : Type}

private def update (s : Stage S) (i x : ℕ) (rows : ℕ → S) : ℕ × (ℕ → S) :=
  let result := s.step i x (rows i)
  (result.1, fun j => if j = i then result.2 else rows j)

private def keyedStep (s : Stage S) (w : ℕ) : Access.Method (ℕ → S) :=
  fun n i x rows => if keyedAddress w n i then s.update (i / w) x rows else (0, rows)

private def perKeyStep (s : Stage S) : Access.Method (ℕ → S) :=
  fun n i x rows => if i < n then s.update i x rows else (0, rows)

private def keyedStateStep (s : Stage S) (w : ℕ) : Transition (ℕ × (ℕ → S)) :=
  fun i x state =>
    let result := s.keyedStep w state.1 i x state.2
    (result.1, (state.1, result.2))

/-- Run a logically independent instance of the stage at each complete physical row. -/
def keyed (s : Stage S) (w : ℕ) : Formalgo.IOSpec MachineKit.Input (List ℕ) :=
  Access.model (fun n => (n, fun _ => s.initial)) (fun _ => s.keyedStateStep w)

/-- Run a logically independent instance of the stage at each in-bounds key. -/
def perKey (s : Stage S) : Formalgo.IOSpec MachineKit.Input (List ℕ) :=
  Access.model (fun _ _ => s.initial) s.perKeyStep

/-- Encode logical row keys as the last cell of each physical row. -/
def keyedInput (w : ℕ) (p : MachineKit.Input) : MachineKit.Input :=
  (p.1 * w, p.2.map fun (i, x) => (i * w + (w - 1), x))

private theorem address_offset {w n i : ℕ} (valid : keyedAddress w n i) :
    i - (w - 1) = (i / w) * w := by
  have h := Nat.mod_add_div i w
  rw [valid.2.2.1, Nat.mul_comm] at h
  omega

private theorem address_disjoint {w n i j : ℕ} (hi : keyedAddress w n i)
    (hj : keyedAddress w n j) (hne : j / w ≠ i / w) :
    j - (w - 1) + w ≤ i - (w - 1) ∨ i - (w - 1) + w ≤ j - (w - 1) := by
  rw [address_offset hi, address_offset hj]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right w h
  · right
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right w h

theorem Implements.keyedRefines {I : Type} [Fields I] {f : Transition I} {s : Stage S}
    (h : Implements f s) :
    MachineKit.Refines (keyedPack f).spec (s.keyed (Fields.width (S := I))) := by
  obtain ⟨rep, init, localStep⟩ := h
  let w := Fields.width (S := I)
  unfold keyed
  refine (Rule.Implements.of_relation
    (f := keyedPack f) (start := fun n => (n, fun _ => s.initial))
    (step := s.keyedStateStep w)
    (fun n cells state => cells.size = n ∧ state.1 = n ∧
      ∀ j, keyedAddress w n j → rep (Fields.load (j - (w - 1)) cells) (state.2 (j / w)))
    ?_ ?_).refines
  · intro n
    refine ⟨rfl, rfl, ?_⟩
    intro j _
    rw [Fields.empty]
    exact init
  · intro n i x cells state related
    obtain ⟨capacity, rows⟩ := state
    obtain ⟨size, capacityEq, rowRel⟩ := related
    change capacity = n at capacityEq
    subst capacity
    by_cases valid : keyedAddress (Fields.width (S := I)) n i
    · have validRow : keyedAddress w n i := valid
      let offset := i - (w - 1)
      let result := f (i / w) x (Fields.load offset cells)
      obtain ⟨output, next⟩ := localStep (i / w) x _ _ (rowRel i valid)
      simp only [Engine.keyedPack, keyedStateStep, keyedStep, size, if_pos valid, if_pos validRow, update]
      refine ⟨output, Fields.size _ _ _ |>.trans size, trivial, ?_⟩
      intro j hj
      by_cases same : j / w = i / w
      · rw [if_pos same, address_offset hj, same, ← address_offset valid, Fields.roundtrip]
        · exact next
        · have bound := valid.2.1
          have start := valid.1
          have positive := valid.2.2.2
          omega
      · rw [if_neg same]
        change rep (Fields.load (j - (w - 1)) (Fields.store offset result.2 cells))
          (rows (j / w))
        have unchanged :
            Fields.load (S := I) (j - (w - 1)) (Fields.store offset result.2 cells) =
              Fields.load (j - (w - 1)) cells := by
          apply Fields.load_congr
          intro k low high
          apply Fields.outside
          rcases address_disjoint valid hj same with before | after
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        rw [unchanged]
        exact rowRel j hj
    · have validRow : ¬keyedAddress w n i := valid
      simp only [Engine.keyedPack, keyedStateStep, keyedStep, size, if_neg valid, if_neg validRow]
      exact ⟨trivial, trivial, trivial, rowRel⟩

private theorem encoded_address {w : ℕ} (positive : 0 < w) (n i : ℕ) :
    keyedAddress w (n * w) (i * w + (w - 1)) ↔ i < n := by
  have small : w - 1 < w := by omega
  have rem : (i * w + (w - 1)) % w = w - 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
  unfold keyedAddress
  simp only [rem, eq_self, positive, and_true]
  constructor
  · intro h
    by_contra! hn
    have bound := Nat.mul_le_mul_right w (Nat.le_of_not_gt hn)
    omega
  · intro h
    have bound := Nat.mul_le_mul_right w (show i + 1 ≤ n by omega)
    rw [Nat.add_mul, Nat.one_mul] at bound
    omega

private theorem encoded_quotient {w : ℕ} (positive : 0 < w) (i : ℕ) :
    (i * w + (w - 1)) / w = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem keyed_valid_iff (s : Stage S) {w : ℕ} (positive : 0 < w)
    (p : MachineKit.Input) (ys : List ℕ) :
    (s.keyed w).valid (keyedInput w p) ys ↔ s.perKey.valid p ys := by
  have trace (n : ℕ) (requests : MachineKit.Requests) (rows : ℕ → S) :
      Access.outputs (fun _ => s.keyedStateStep w) (n * w) (n * w, rows)
        (keyedInput w (n, requests)).2 =
      Access.outputs s.perKeyStep n rows requests := by
    induction requests generalizing rows with
    | nil => rfl
    | cons request requests ih =>
      obtain ⟨i, x⟩ := request
      have step : s.keyedStep w (n * w) (i * w + (w - 1)) x rows =
          s.perKeyStep n i x rows := by
        simp only [keyedStep, perKeyStep, encoded_address positive, encoded_quotient positive]
      change (s.keyedStep w (n * w) (i * w + (w - 1)) x rows).1 ::
          Access.outputs (fun _ => s.keyedStateStep w) (n * w)
            (n * w, (s.keyedStep w (n * w) (i * w + (w - 1)) x rows).2)
            (keyedInput w (n, requests)).2 =
        (s.perKeyStep n i x rows).1 ::
          Access.outputs s.perKeyStep n (s.perKeyStep n i x rows).2 requests
      rw [step, ih]
  change (ys = Access.outputs (fun _ => s.keyedStateStep w) (p.1 * w)
    (p.1 * w, fun _ => s.initial) (keyedInput w (p.1, p.2)).2) ↔
    ys = Access.outputs s.perKeyStep p.1 (fun _ => s.initial) p.2
  rw [trace]

end Stage
end Engine
