import Engine.FirstChoice
import Engine.FirstEvent

/-! A single event can explain many observations of one random tape.
The auxiliary event need only contain each observer's matching set.
The chosen entry must be accepted by each observer of interest. -/

namespace Engine

/-- The first entry of the sequence satisfying a predicate. The evidence
records both membership and the exclusions on all earlier entries. -/
inductive FirstHit {α : Type*} (p : α → Prop) (x : α) : List α → Prop where
  | here (xs : List α) (h : p x) : FirstHit p x (x :: xs)
  | later {a : α} {xs : List α} (ha : ¬ p a) (h : FirstHit p x xs) :
      FirstHit p x (a :: xs)

namespace FirstHit

variable {α β γ : Type*} {p q : α → Prop} {x : α} {xs : List α}

theorem mem (h : FirstHit p x xs) : x ∈ xs := by
  induction h with
  | here => exact List.mem_cons_self
  | later _ _ ih => exact List.mem_cons_of_mem _ ih

theorem accepted (h : FirstHit p x xs) : p x := by
  induction h with
  | here _ h => exact h
  | later _ _ ih => exact ih

/-- Transfer the very same witness to a more selective observation. -/
theorem restrict (h : FirstHit p x xs) (accept : q x) (sub : ∀ a, q a → p a) :
    FirstHit q x xs := by
  induction h with
  | here => exact .here _ accept
  | later ha _ ih => exact .later (fun h => ha (sub _ h)) ih

theorem choose (h : FirstHit p x xs) [DecidablePred p] (fallback : β) (value : α → β) :
    FirstValue.choose fallback xs p value = value x := by
  induction h with
  | here _ h => rw [FirstValue.choose_cons, if_pos h]
  | later ha _ ih => rw [FirstValue.choose_cons, if_neg ha, ih]

/-- Feed a converted tape to any observer. The two local implications
replace a proof by induction on all possible earlier draws. -/
theorem read (h : FirstHit p x xs) (encode : α → β) (fallback : γ)
    (test : β → Prop) [DecidablePred test] (value : β → γ)
    (accept : test (encode x)) (sub : ∀ a, test (encode a) → p a) :
    FirstValue.choose fallback (xs.map encode) test value = value (encode x) := by
  rw [FirstValue.choose_map]
  exact (h.restrict (q := fun a => test (encode a)) accept sub).choose _ _

end FirstHit

namespace Independent.Law

variable {Ω : Type*} [Fintype Ω]

/-- A success criterion stated at the first decisive draw may inspect
any number of other functions of the very same tape. -/
theorem first_witness (d : Law Ω) (n : Nat) (G B : Ω → Prop)
    (sub : ∀ x, G x → B x) {P : List Ω → Prop}
    (win : ∀ xs, xs.length = n → ∀ x, G x → FirstHit B x xs → P xs)
    (q : ℚ) (hq : q ≤ (n : ℚ) * d.event G) (hb : (n : ℚ) * d.event B ≤ 1) :
    q / 2 ≤ d.probability n P := by
  let success := fun xs => ∃ x, G x ∧ FirstHit B x xs
  have rate := d.probability_first_ge n G B success sub
    (fun x xs hx => ⟨x, hx, .here xs (sub _ hx)⟩)
    (fun a xs ha h => by
      obtain ⟨x, hx, first⟩ := h
      exact ⟨x, hx, .later ha first⟩) q hq hb
  refine rate.trans (d.probability_mono n ?_)
  rintro xs len ⟨x, hx, first⟩
  exact win xs len x hx first

end Independent.Law

end Engine
