import Engine.Scope
import Engine.KernelMap

/-! Lexical scopes compose with independent state on either side. The
private suffix is moved to the end and released after the body. -/

namespace Engine.Kernel
variable {A B R : Type}

theorem first_scope (p : Kernel A (B × R)) (D : Type) :
    Expansion (p.scope.first D)
      (scope ((p.first D).map (fun z => ((z.1.1, z.2), z.1.2)))) 2 where
  run := by
    rintro ⟨x, d⟩ ⟨y, e⟩ _ ⟨⟨r, k, h, rfl⟩, he⟩
    change e = d at he
    subst e
    exact ⟨k + 1 + 1, ⟨r, k + 1, ⟨((y, r), d), k, 1, ⟨h, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, by omega⟩

theorem second_scope (p : Kernel A (B × R)) (D : Type) :
    Expansion (p.scope.second D)
      (scope ((p.second D).map (fun z => ((z.1, z.2.1), z.2.2)))) 2 where
  run := by
    rintro ⟨d, x⟩ ⟨e, y⟩ _ ⟨⟨r, k, h, rfl⟩, he⟩
    change e = d at he
    subst e
    exact ⟨k + 1 + 1, ⟨r, k + 1, ⟨(d, (y, r)), k, 1, ⟨h, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, by omega⟩

end Engine.Kernel
