import MachineKit.Model

/-! A bounded store contract with arbitrary mathematical cell states. -/

namespace Engine.Table

def trace {α : Type*} (capacity : ℕ) (step : ℕ → ℕ → α → α)
    (readout : α → ℕ) (cells : ℕ → α) : MachineKit.Requests → List ℕ
  | [] => []
  | (i, x) :: requests =>
    if i < capacity then
      let next := step i x (cells i)
      readout next :: trace capacity step readout
        (fun j => if j = i then next else cells j) requests
    else
      0 :: trace capacity step readout cells requests

def spec {α : Type*} (z : α) (step : ℕ → ℕ → α → α)
    (readout : α → ℕ) : Formalgo.IOSpec MachineKit.Input (List ℕ) :=
  ⟨fun p y => y = trace p.1 step readout (fun _ => z) p.2⟩

private theorem trace_eq {α : Type*} (f : MachineKit.Update)
    (step : ℕ → ℕ → α → α) (readout : α → ℕ)
    (hstep : ∀ i x old, f i x (readout old) = readout (step i x old))
    (capacity : ℕ) (requests : MachineKit.Requests) (a : Array ℕ) (cells : ℕ → α)
    (hsize : a.size = capacity)
    (hcell : ∀ i (hi : i < a.size), a[i] = readout (cells i)) :
    MachineKit.trace f a requests = trace capacity step readout cells requests := by
  induction requests generalizing a cells with
  | nil => rfl
  | cons request requests ih =>
    obtain ⟨i, x⟩ := request
    by_cases hi : i < a.size
    · have hc : i < capacity := hsize ▸ hi
      simp only [MachineKit.trace, trace, dif_pos hi, if_pos hc]
      rw [hcell i hi, hstep]
      congr 1
      apply ih
      · simpa using hsize
      · intro j hj
        by_cases he : j = i
        · subst j
          simp
        · simpa [Array.getElem_set, he, Ne.symm he] using
            hcell j (by simpa using hj)
    · have hc : ¬ i < capacity := by simpa [hsize] using hi
      simp only [MachineKit.trace, trace, dif_neg hi, if_neg hc]
      rw [ih a cells hsize hcell]

theorem refines {α : Type*} (f : MachineKit.Update) (z : α)
    (step : ℕ → ℕ → α → α) (readout : α → ℕ)
    (hzero : readout z = 0)
    (hstep : ∀ i x old, f i x (readout old) = readout (step i x old)) :
    MachineKit.Refines (MachineKit.spec f) (spec z step readout) := by
  apply MachineKit.refines_of_correct
  intro p
  change MachineKit.run f p = trace p.1 step readout (fun _ => z) p.2
  apply trace_eq f step readout hstep
  · simp
  · intro i hi
    simp [hzero]

theorem refinesNat (f : MachineKit.Update) :
    MachineKit.Refines (MachineKit.spec f) (spec 0 f id) :=
  refines f 0 f id rfl (fun _ _ _ => rfl)

end Engine.Table

namespace Engine.Table
/-- Each cell stores its entire request history, newest first. The only observable
quantity is the fold of that history, starting from zero. -/
def history (combine : ℕ → ℕ → ℕ → ℕ) : Formalgo.IOSpec MachineKit.Input (List ℕ) :=
  spec ([] : List (ℕ × ℕ)) (fun i x xs => (i,x) :: xs)
    (List.foldr (fun p acc => combine p.1 p.2 acc) 0)

theorem summarize (combine : ℕ → ℕ → ℕ → ℕ) :
    MachineKit.Refines (MachineKit.spec combine) (history combine) :=
  refines combine ([] : List (ℕ × ℕ)) (fun i x xs => (i,x) :: xs)
    (List.foldr (fun p acc => combine p.1 p.2 acc) 0) rfl (fun _ _ _ => rfl)
end Engine.Table

namespace Engine.Table
/-- Incrementally maintain a list aggregate. The record type is unconstrained. -/
theorem maintainSum {α : Type*} (record : ℕ → ℕ → α) (weight : α → ℕ) :
    MachineKit.Refines (MachineKit.spec (fun i x old => weight (record i x) + old))
      (spec ([] : List α) (fun i x xs => record i x :: xs) (fun xs => (xs.map weight).sum)) :=
  refines _ _ _ _ rfl (fun _ _ _ => rfl)

theorem maintainFold {α : Type*} (record : ℕ → ℕ → α) (combine : α → ℕ → ℕ) :
    MachineKit.Refines (MachineKit.spec (fun i x old => combine (record i x) old))
      (spec ([] : List α) (fun i x xs => record i x :: xs) (List.foldr combine 0)) :=
  refines _ _ _ _ rfl (fun _ _ _ => rfl)
end Engine.Table
