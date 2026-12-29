import Engine.Allowance
import Engine.Nesting

/-! An open method can use a separately proved computation to answer each
request. A handler chooses the semantics of calls. The caller's mathematical
proof is independent of that choice. -/
namespace Engine
variable {A B Q : Type} {R : Q → Type}

namespace Method
theorem Ensures.interpret {p : Method R A} {P : A → Prop} (h : p.Ensures P)
    (provide : ∀ q, SetM (R q)) : Guarantees (p.interpret provide) P := by
  induction p with
  | done => exact guarantees_pure.mpr h
  | call q k ih => exact guarantees_bind.mpr fun x _ => ih x (h x)

theorem possible_interpret (p : Method R A) {provide : ∀ q, SetM (R q)}
    (live : ∀ q, Possible (provide q)) : Possible (p.interpret provide) := by
  induction p with
  | done => exact possible_pure _
  | call q k ih => exact (live q).bind fun x _ => ih x

theorem outputs_interpret {W : Type} [Monoid W] (p : Method R A)
    (provide : ∀ q, Recording W (R q)) :
    (p.interpret provide).outputs = p.interpret (fun q => (provide q).outputs) := by
  induction p with
  | done => exact Recording.outputs_pure _
  | call q k ih =>
    simp only [interpret,Recording.outputs_bind,ih]

/-- Every adaptive choice can invoke a whole algorithm with its own
accounting. Its cost need only fit the allowance for that particular call. -/
theorem Ensures.counted {p : Method R A} {P : A → Prop} (h : p.Ensures P)
    {fee : Q → Nat} {limit : Nat} (budget : p.Within fee limit)
    {provide : ∀ q, Counted (R q)}
    (fits : ∀ q, Records (provide q) (fun _ w => w.toAdd ≤ fee q)) :
    Records (p.interpret provide) (fun a w => P a ∧ w.toAdd ≤ limit) := by
  suffices go : ∀ u, p.Accounts fee (fun _ n => u + n ≤ limit) →
      Records (p.interpret provide) (fun a w => P a ∧ u + w.toAdd ≤ limit) by
    simpa only [Nat.zero_add] using go 0 (by simpa only [Within,Nat.zero_add] using budget)
  clear budget
  induction p with
  | done => exact fun _ ok => .pure ⟨h,ok⟩
  | call q k ih =>
    intro u ok
    apply (fits q).bind
    intro x w paid
    apply (ih x (h x) (u + fee q) (by simpa only [Nat.add_assoc] using ok x)).weaken
    rintro a v ⟨valid,le⟩
    exact ⟨valid,show u + (w.toAdd + v.toAdd) ≤ limit from by omega⟩

end Method
end Engine
