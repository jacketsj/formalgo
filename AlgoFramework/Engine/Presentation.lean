import Engine.Collect
import Engine.Fold

/-! Derive alternatives for traversals when the result cannot use the
same storage as the input. The observer is paid for at the public boundary. -/
namespace Engine.Kernel
variable {A B C I O S : Type}

/-- A scan is the special case where handling a request is an action. -/
theorem scan_batch (update : S → I → S × O) :
    Expansion (scan update) (batch (act (fun x => update x.1 x.2))) 2 := by
  have run (xs : List I) (s : S) :
      Conversation (act (fun x : S × I => update x.1 x.2)) s xs
        (scanResult update xs s).2 (scanResult update xs s).1 (2 * xs.length + 1) := by
    induction xs generalizing s with
    | nil => exact .nil _
    | cons i xs ih =>
      rw [List.length_cons, Nat.mul_succ]
      have step : Conversation (act (fun x : S × I => update x.1 x.2)) s (i :: xs)
          (scanResult update (i :: xs) s).2 (scanResult update (i :: xs) s).1
          (1 + 1 + (2 * xs.length + 1)) :=
        .cons (t := (update s i).1) (o := (update s i).2)
          (k := 1) ⟨rfl, rfl⟩ (ih _)
      rwa [show 2 * xs.length + 2 + 1 = 1 + 1 + (2 * xs.length + 1) by omega]
  constructor
  rintro x y k ⟨rfl,rfl⟩
  exact ⟨_,run x.1 x.2,by omega⟩

theorem scan_collectRows [Inhabited I] [Inhabited O] (update : S → I → S × O) :
    Projection id (fun z => (z.2, z.1.2)) (scan update)
      (collectRows (act (fun x => update x.1 x.2))) (2*4) :=
  (Projection.ofExpansion (scan_batch update)).trans (batch_collectRows _)

namespace Projection

theorem release (f : A → B) : Projection id f (act f) (act id) 1 :=
  action _ _ _ _ (fun _ => rfl)

theorem returning {p : Kernel A B} {q : Kernel A C} {out : C → B} {c : Nat}
    {P : A → B → Prop} {budget : A → Nat} (h : Projection id out p q c)
    (s : p.Solves P budget) : (q.map out).Solves P (fun x => c * budget x + 1) :=
  (h.solves s).map out (fun _ _ hy => hy)

end Projection
end Engine.Kernel
