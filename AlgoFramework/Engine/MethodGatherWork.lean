import Engine.MethodGather
import Engine.Charged
import Engine.AllowancePost
import Engine.MethodPostprocess
import Engine.Library.Buckets
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Charged indexed gathers over opaque methods

A measured callback returns its numerical value and recorded local
work. Retain one charged indexed write per reply. Erasing the
measurement produces exactly the original gather request tree;
all numerical requests and their fees are preserved.
-/

namespace Engine.Method
open Engine

variable {Q A : Type} {R : Q → Type} {n : ℕ}

/-- Gather from a supplied seed, accumulating the callback charge and
one constant-sized indexed update on every visited position. -/
def gatherWorkFrom (f : Fin n → Method R (Charged A)) :
    List (Fin n) → Charged (Vector A n) → Method R (Charged (Fin n → A))
  | [], a => pure ⟨readVector a.value, a.cost + 1⟩
  | i :: is, a => do
      let x ← f i
      gatherWorkFrom f is ⟨a.value.set i.val x.value, a.cost + x.cost + 2⟩

/-- Erasing the measured gather gives the original indexed gather
on the projected callbacks and vector seed. -/
-- Sketch: Induct over visits; reassociate binds, then observe the
-- same indexed replacement regardless of the recorded charge.
theorem gatherWorkFrom_erase (f : Fin n → Method R (Charged A)) (xs : List (Fin n))
    (a : Charged (Vector A n)) :
    (Charged.value <$> gatherWorkFrom f xs a) =
      gatherFrom (fun i => Charged.value <$> f i) xs a.value := by
  simp only [← bind_pure_comp, Function.comp_def]
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    simp only [gatherWorkFrom, gatherFrom, List.foldlM_cons, bind_assoc, pure_bind]
    congr 1
    funext z
    let next : Charged (Vector A n) := ⟨a.value.set i.val z.value, a.cost + z.cost + 2⟩
    simpa only [gatherFrom, bind_assoc, pure_bind, next] using ih next

/-- The measured gather's final charge comprises the seed,
the visited callback charges and two operations per indexed write. -/
-- Sketch: Induct on visits, adding the current callback's local fee.
theorem gatherWorkFrom_cost (f : Fin n → Method R (Charged A)) (xs : List (Fin n))
    (a : Charged (Vector A n)) (fee : Fin n → ℕ)
    (hf : ∀ i, (f i).Ensures (fun x => x.cost ≤ fee i)) :
    (gatherWorkFrom f xs a).Ensures (fun z =>
      z.cost ≤ a.cost + 1 + (xs.map fun i => fee i + 2).sum) := by
  induction xs generalizing a with
  | nil => simp [gatherWorkFrom]
  | cons i xs ih =>
    simp only [gatherWorkFrom, ensures_bind, List.map_cons, List.sum_cons]
    refine (hf i).weaken ?_
    intro z hz
    exact (ih ⟨a.value.set i.val z.value, a.cost + z.cost + 2⟩).weaken fun _ hu => by
      simp only at hu
      omega

/-- Allocate the known-size seed and enumeration, then execute
the actual measured gather. -/
def gatherWork (f : Fin n → Method R (Charged A)) (init : A) :
    Method R (Charged (Fin n → A)) :=
  gatherWorkFrom f (List.finRange n) (Charged.pay (2 * n) (Vector.replicate n init))

/-- Erasing the measured gather gives the ordinary seeded gather. -/
theorem gatherWork_erase (f : Fin n → Method R (Charged A)) (init : A) :
    Charged.value <$> gatherWork f init =
      gatherFrom (fun i => Charged.value <$> f i) (List.finRange n) (Vector.replicate n init) :=
  gatherWorkFrom_erase f (List.finRange n) _

/-- The full known-size gather has a linear initialization and write
allowance in addition to its individual callback work. -/
-- Sketch: Sum the actual visits over the complete finite enumeration.
theorem gatherWork_cost (f : Fin n → Method R (Charged A)) (init : A)
    (fee : Fin n → ℕ) (hf : ∀ i, (f i).Ensures (fun x => x.cost ≤ fee i)) :
    (gatherWork f init).Ensures (fun z => z.cost ≤ 4 * n + 1 + ∑ i, fee i) := by
  have h := gatherWorkFrom_cost f (List.finRange n) (Charged.pay (2 * n) (Vector.replicate n init))
    fee hf
  exact h.weaken fun z hz => by
    simp only [Charged.pay_cost, Buckets.sum_finRange, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hz
    change z.cost ≤ 2 * n + 1 + ((∑ i, fee i) + n * 2) at hz
    omega

/-- Every visited slot satisfies its callback postcondition; slots
already satisfying it continue to do so after further indexed writes. -/
-- Sketch: An update establishes the current slot and preserves all
-- other slots. Induct on the remaining visits.
theorem gatherWorkFrom_property (f : Fin n → Method R (Charged A)) (xs : List (Fin n))
    (a : Charged (Vector A n)) (P : Fin n → A → Prop)
    (hf : ∀ i, (f i).Ensures (fun x => P i x.value)) :
    (gatherWorkFrom f xs a).Ensures (fun z =>
      ∀ i, i ∈ xs ∨ P i (readVector a.value i) → P i (z.value i)) := by
  induction xs generalizing a with
  | nil =>
    simp only [gatherWorkFrom, ensures_pure, List.not_mem_nil, false_or]
    exact fun _ h => h
  | cons i xs ih =>
    simp only [gatherWorkFrom, ensures_bind]
    refine (hf i).weaken ?_
    intro x hx
    refine (ih ⟨a.value.set i.val x.value, a.cost + x.cost + 2⟩).weaken ?_
    intro z hz j hj
    apply hz j
    by_cases he : j = i
    · subst j
      exact Or.inr (by simpa [readVector_set] using hx)
    · rcases hj with hj | hj
      · exact Or.inl ((List.mem_cons.mp hj).resolve_left he)
      · exact Or.inr (by simpa [readVector_set, Function.update_of_ne he] using hj)

/-- A complete measured gather establishes the pointwise callback postcondition
at every finite index, including when the initial seed is arbitrary. -/
theorem gatherWork_property (f : Fin n → Method R (Charged A)) (init : A)
    (P : Fin n → A → Prop) (hf : ∀ i, (f i).Ensures (fun x => P i x.value)) :
    (gatherWork f init).Ensures (fun z => ∀ i, P i (z.value i)) :=
  (gatherWorkFrom_property f (List.finRange n) (Charged.pay (2 * n) (Vector.replicate n init))
    P hf).weaken fun _ hz i => hz i (Or.inl (List.mem_finRange i))

end Engine.Method
