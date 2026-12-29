import MachineKit.Derive

namespace MapTrial
open MachineKit Formalgo

def update : Update := fun _ x old => old + x

def responses (n : ℕ) (store : ℕ → ℕ) : Requests → List ℕ
  | [] => []
  | (i, x) :: rest =>
    if i < n then
      let value := store i + x
      value :: responses n (fun j => if i = j then value else store j) rest
    else 0 :: responses n store rest

def target : IOSpec Input (List ℕ) :=
  ⟨fun p out => out = responses p.1 (fun _ => 0) p.2⟩

theorem trace_eq (n : ℕ) (requests : Requests) (a : Array ℕ) (store : ℕ → ℕ)
    (size : a.size = n) (cells : ∀ j (hj : j < a.size), a[j] = store j) :
    trace update a requests = responses n store requests := by
  induction requests generalizing a store with
  | nil => rfl
  | cons request rest ih =>
    obtain ⟨i, x⟩ := request
    by_cases hi : i < a.size
    · have hn : i < n := size ▸ hi
      simp only [trace, responses, dif_pos hi, if_pos hn, update, cells i hi]
      congr 1
      apply ih
      · simpa using size
      · intro j hj
        have hj' : j < a.size := by simpa using hj
        simp [Array.getElem_set, cells j hj']
    · have hn : ¬ i < n := size ▸ hi
      simp only [trace, responses, dif_neg hi, if_neg hn]
      rw [ih a store size cells]

theorem h : ∀ p, target.valid p (run update p) := by
  intro p
  change trace update (Array.replicate p.1 0) p.2 = responses p.1 (fun _ => 0) p.2
  apply trace_eq
  · simp
  · simp

derive_machine fast from h
#machine_check fast

end MapTrial
