import Engine.AccessFacts

/-! Linked lists with a caller-chosen address encoding and terminator. -/
namespace Engine.Access.Links

universe u v

variable {V : Type u} {Ref : Type v}

def head (encode : V → Ref) (stop : Ref) (q : List V) : Ref :=
  (q.map encode).headD stop

def tail (encode : V → Ref) (stop : Ref) (q : List V) : Ref :=
  (q.map encode).getLastD stop

theorem head_eq_stop (encode : V → Ref) (stop : Ref)
    (hne : ∀ v, encode v ≠ stop) (q : List V) : head encode stop q = stop ↔ q = [] := by
  cases q <;> simp [head, hne]

theorem last_mem {q : List V} {v : V} (h : q.getLast? = some v) : v ∈ q := by
  obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

theorem tail_eq (encode : V → Ref) (stop : Ref) {q : List V} {v : V}
    (h : q.getLast? = some v) : tail encode stop q = encode v := by
  obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp [tail]

/-- Each link points to the next list item, or to the terminator for the last item. -/
def Chain (encode : V → Ref) (stop : Ref) (readLink : V → Ref) : List V → Prop
  | [] => True
  | u :: qs => readLink u = head encode stop qs ∧ Chain encode stop readLink qs

variable {encode : V → Ref} {stop : Ref} {a b : V → Ref} {q : List V}

theorem Chain.advance {u : V} (hq : Chain encode stop a (u :: q)) :
    a u = head encode stop q ∧ Chain encode stop a q := hq

theorem Chain.frame (hq : Chain encode stop a q)
    (h : ∀ v ∈ q, b v = a v) : Chain encode stop b q := by
  induction q with
  | nil => trivial
  | cons u us ih =>
    exact ⟨(h u (by simp)).trans hq.1, ih hq.2 (fun v hv => h v (by simp [hv]))⟩

theorem Chain.append_one {v : V} (hq : Chain encode stop a q)
    (hkeep : ∀ u ∈ q.dropLast, b u = a u)
    (hend : ∀ u, q.getLast? = some u → b u = encode v)
    (hv : b v = stop) : Chain encode stop b (q ++ [v]) := by
  induction q with
  | nil => exact ⟨hv, trivial⟩
  | cons u us ih =>
    cases us with
    | nil => exact ⟨hend u rfl, hv, trivial⟩
    | cons w ws =>
      exact ⟨(hkeep u (by simp)).trans hq.1,
        ih hq.2 (fun j hj => hkeep j (by simp [hj])) (fun j hj => hend j (by simpa using hj))⟩

theorem cell_set_ne (a : Array ℕ) (k v j : ℕ) (h : j ≠ k) :
    cell (a.setIfInBounds k v) j = cell a j := by
  simp [cell_write, h]

theorem cell_set_eq (a : Array ℕ) (k v : ℕ) (h : k < a.size) :
    cell (a.setIfInBounds k v) k = v := by
  simp [cell_write, h]

theorem Chain.set_other {encode field : V → ℕ} {stop : ℕ} {a : Array ℕ}
    {q : List V} {k x : ℕ} (hq : Chain encode stop (fun v => cell a (field v)) q)
    (h : ∀ v ∈ q, field v ≠ k) :
    Chain encode stop (fun v => cell (a.setIfInBounds k x) (field v)) q :=
  hq.frame (fun v hv => cell_set_ne _ _ _ _ (h v hv))

/-- Append a fresh item by updating the link of a nonempty list's last item. -/
theorem Chain.set_append {encode field : V → ℕ} {stop : ℕ} {a : Array ℕ}
    {q : List V} {last v : V} (hq : Chain encode stop (fun u => cell a (field u)) q)
    (hinj : Function.Injective field) (hnd : q.Nodup) (hlast : q.getLast? = some last)
    (hv : v ∉ q) (hz : cell a (field v) = stop) (hcap : field last < a.size) :
    Chain encode stop (fun u => cell (a.setIfInBounds (field last) (encode v)) (field u)) (q ++ [v]) := by
  apply hq.append_one
  · intro w hw
    obtain ⟨r, hq'⟩ := List.getLast?_eq_some_iff.mp hlast
    have hne : w ≠ last := by
      rw [hq'] at hw hnd
      simp only [List.dropLast_concat] at hw
      intro he
      subst w
      exact (List.nodup_append.mp hnd).2.2 _ hw _ List.mem_cons_self rfl
    exact cell_set_ne _ _ _ _ (fun h => hne (hinj h))
  · intro w hw
    have he : w = last := by rw [hlast] at hw; exact Option.some.inj hw.symm
    subst w
    exact cell_set_eq _ _ _ hcap
  · have hne : field v ≠ field last := by
      intro h
      have he : v = last := hinj h
      exact hv (he ▸ last_mem hlast)
    exact (cell_set_ne _ _ _ _ hne).trans hz

end Engine.Access.Links
