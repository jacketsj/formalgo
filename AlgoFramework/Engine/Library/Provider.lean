import Engine.Library.Reindex

/-! Substitute a feasibility routine under finite optimization. Only
the approximation it promises for an exact witness and the bound on
its output coordinates are used. Candidates outside that promise may
be arbitrary. -/
namespace Engine.Library.Form

variable {I J : Type} [Fintype I] [Fintype J]

/-- A candidate routine at a common denominator. No particular choice
of witness or tie breaking is required. -/
structure Provider (I J : Type) [Fintype I] [Fintype J] (B : Nat) where
  run : (I → Form J) → (I → Form J) → J → Nat
  bounded : ∀ p q j, run p q j ≤ scale I B
  succeeds : ∀ (p q : I → Form J) {R : Type} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (x : J → R), (∀ j, 0 ≤ x j) → (∀ j, x j ≤ 1) →
    (∀ i, (p i).value x ≤ (q i).value x) →
    (∀ i, (p i).atScale 1 (fun _ => 1) ≤ B) →
    (∀ i, (q i).atScale 1 (fun _ => 1) ≤ B) →
    errors p q (scale I B) (run p q) = 0

namespace Provider
variable {B : Nat}

def standard (I J : Type) [Fintype I] [Fintype J] (B : Nat) : Provider I J B where
  run p q := candidate p q B
  bounded p q := candidate_le p q B
  succeeds p q _ _ _ _ x lo hi fit hp hq :=
    (errors_zero ..).mpr (approximate p q x lo hi fit hp hq).2.2

open Engine.Library.Averaging.Dense

/-- The dense supplier may saturate values when its width promise fails.
The caller need only establish that promise for the comparison point. -/
def materialized {m n : Nat} (e : Fin m ≃ I) (f : Fin n ≃ J) (B : Nat) :
    Provider I J B where
  run p q j := solve (pack e f p q B) (f.symm j)
  bounded p q j := by
    rw [← rounds_pack e f p q B]
    exact solve_le _ _
  succeeds p q _ _ _ _ x lo hi fit hp hq := by
    have agree : (fun j => solve (pack e f p q B) (f.symm j)) = candidate p q B := by
      funext j
      rw [solve_pack e f p q B hp, Equiv.apply_symm_apply]
    rw [agree]
    exact (errors_zero ..).mpr (approximate p q x lo hi fit hp hq).2.2

variable {n : Nat} (a : Provider I J B) (hn : 0 < n) (score : Fin n → Nat)
    (p q : Fin n → I → Form J)

def choose : Fin n :=
  IndexFold.select hn score (fun k =>
    errors (p k) (q k) (scale I B) (a.run (p k) (q k)) = 0)

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem compete (k : Fin n) (x : J → R)
    (lo : ∀ j, 0 ≤ x j) (hi : ∀ j, x j ≤ 1)
    (fits : ∀ i, (p k i).value x ≤ (q k i).value x)
    (hp : ∀ i, (p k i).atScale 1 (fun _ => 1) ≤ B)
    (hq : ∀ i, (q k i).atScale 1 (fun _ => 1) ≤ B) :
    let r := a.choose hn score p q
    let y := a.run (p r) (q r)
    let T := scale I B
    score k ≤ score r ∧ 0 < T ∧ (∀ j, y j ≤ T) ∧
      ∀ i, (p r i).atScale T y ≤ (q r i).atScale T y + T := by
  have passed := a.succeeds _ _ x lo hi fits hp hq
  have best := IndexFold.select_spec hn score
    (fun r => errors (p r) (q r) (scale I B) (a.run (p r) (q r)) = 0)
    (j := k) passed
  exact ⟨best.2, Nat.zero_lt_succ _, a.bounded _ _, (errors_zero ..).mp best.1⟩

theorem standard_choose :
    (standard I J B).choose hn score p q = Form.choose hn score p q B := rfl

end Provider
end Engine.Library.Form
