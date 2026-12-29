import Engine.MethodGatherWork

/-!
# Measured sequential folds

Each callback records its own work. Keep that charge together with
the traversal's one control charge per input cell. Erasure agrees
with the ordinary monadic left fold on every reply path.
-/

namespace Engine.Method

open Engine

variable {Q A S : Type} {R : Q → Type}

/-- Execute each measured callback in order, retaining its charge. -/
def foldWork (f : S → A → Method R (Charged S)) :
    List A → Charged S → Method R (Charged S)
  | [], s => pure s
  | x :: xs, s => do
    let y ← f s.value x
    foldWork f xs ⟨y.value, s.cost + y.cost + 1⟩

/-- The measured fold has the same projected request tree. -/
-- Sketch: Peel the first callback and apply the fold induction to
-- its returned state.
theorem foldWork_erase (f : S → A → Method R (Charged S)) (xs : List A)
    (s : Charged S) :
    Charged.value <$> foldWork f xs s =
      xs.foldlM (fun t x => Charged.value <$> f t x) s.value := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [foldWork, List.foldlM_cons, ← bind_pure_comp, bind_assoc, pure_bind]
    congr 1
    funext z
    exact ih ⟨z.value, s.cost + z.cost + 1⟩

/-- Sum the row-specific callback allowances and the traversal charge. -/
-- Sketch: At each visited cell add the callback's bound and one
-- control operation to the accumulated charge.
theorem foldWork_cost (f : S → A → Method R (Charged S)) (xs : List A)
    (s : Charged S) (fee : A → ℕ)
    (h : ∀ t x, (f t x).Ensures (fun z => z.cost ≤ fee x)) :
    (foldWork f xs s).Ensures (fun z =>
      z.cost ≤ s.cost + (xs.map fun x => fee x + 1).sum) := by
  induction xs generalizing s with
  | nil => simp [foldWork]
  | cons x xs ih =>
    simp only [foldWork, ensures_bind, List.map_cons, List.sum_cons]
    refine (h s.value x).weaken ?_
    intro y hy
    exact (ih ⟨y.value, s.cost + y.cost + 1⟩).weaken fun _ hz => by
      simp only at hz
      omega

/-- Meter a constant-size local callback around an existing
arithmetic method. -/
def localWork (c : ℕ) (m : Method R A) : Method R (Charged A) :=
  Charged.pay c <$> m

/-- Erasing a local constant-size charge preserves the method. -/
-- Sketch: Fuse the maps and identify the identity function.
@[simp] theorem localWork_erase (c : ℕ) (m : Method R A) :
    Charged.value <$> localWork c m = m := by
  rw [localWork, Functor.map_map]
  exact id_map m

/-- Every reply has the prescribed charge at the local primitive. -/
theorem localWork_cost (c : ℕ) (m : Method R A) :
    (localWork c m).Ensures (fun z => z.cost ≤ c) := by
  rw [localWork, ensures_map]
  exact any_reply _ _ (fun _ => le_rfl)

/-- An inhabited seeded measured gather erases to the standard gather. -/
theorem gatherWork_default_erase {n : ℕ} [Inhabited A]
    (f : Fin n → Method R (Charged A)) :
    Charged.value <$> gatherWork f default = gather (fun i => Charged.value <$> f i) :=
  gatherWork_erase f default

end Engine.Method
