import Engine.Access

/-! Verification against a mathematical state machine, one request at a time. -/
namespace Engine.Access
variable {S : Type}

abbrev Method (S : Type) := ℕ → ℕ → ℕ → S → ℕ × S

def outputs (step : Method S) (n : ℕ) (s : S) : MachineKit.Requests → List ℕ
  | [] => []
  | (i,x)::xs =>
    let (y,t) := step n i x s
    y :: outputs step n t xs

def model (start : ℕ → S) (step : Method S) : Formalgo.IOSpec MachineKit.Input (List ℕ) :=
  ⟨fun p ys => ys = outputs step p.1 (start p.1) p.2⟩

theorem simulate {f : Request} {start : ℕ → S} {step : Method S}
    (rep : ℕ → Array ℕ → S → Prop)
    (init : ∀ n, rep n (Array.replicate n 0) (start n))
    (localStep : ∀ n i x a s, rep n a s →
      ((f n i x).run a).1 = (step n i x s).1 ∧
      rep n ((f n i x).run a).2 (step n i x s).2) :
    MachineKit.Refines (spec f) (model start step) := by
  have go (n : ℕ) (xs : MachineKit.Requests) (a : Array ℕ) (s : S) (h : rep n a s) :
      trace f n a xs = outputs step n s xs := by
    induction xs generalizing a s with
    | nil => rfl
    | cons p xs ih =>
      obtain ⟨i,x⟩ := p
      obtain ⟨out, next⟩ := localStep n i x a s h
      simp only [trace, outputs]
      cases he : (f n i x).run a
      cases hm : step n i x s
      simp only [he, hm] at out next
      exact congrArg₂ List.cons out (ih _ _ next)
  intro p ys h
  exact Eq.trans (show ys = run f p from h) (go p.1 p.2 _ _ (init p.1))

end Engine.Access
