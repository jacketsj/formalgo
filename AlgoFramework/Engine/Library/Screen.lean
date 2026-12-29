import Engine.Library.Form
import Engine.ScoreSelection

/-! Search over finite systems at fixed precision. The rows, objective,
certificate and comparison point can all depend on the candidate. -/
namespace Engine.Library.Form

variable {I J : Type} [Fintype I] [Fintype J]

def scale (I : Type) [Fintype I] (B : Nat) := Fintype.card I * B ^ 2 + 1

def candidate (p q : I → Form J) (B : Nat) :=
  Averaging.counts (table p) (table q) (scale I B)

theorem candidate_le (p q : I → Form J) (B : Nat) (j : J) :
    candidate p q B j ≤ scale I B := Averaging.counts_le _ _ _ _

/-- Check the rounded constraints directly by adding violation flags. -/
def errors (p q : I → Form J) (T : Nat) (y : J → Nat) : Nat :=
  ∑ i, if (p i).atScale T y ≤ (q i).atScale T y + T then 0 else 1

theorem errors_zero (p q : I → Form J) (T : Nat) (y : J → Nat) :
    errors p q T y = 0 ↔ ∀ i, (p i).atScale T y ≤ (q i).atScale T y + T := by
  simp [errors, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

variable {n : Nat} (hn : 0 < n) (score : Fin n → Nat) (p q : Fin n → I → Form J)
  (B : Nat)

def choose (hn : 0 < n) (score : Fin n → Nat) (p q : Fin n → I → Form J) (B : Nat) :=
  IndexFold.select hn score (fun k =>
    errors (p k) (q k) (scale I B) (candidate (p k) (q k) B) = 0)

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Compete simultaneously against every exact witness without passing
any witness to the algorithm. Only the competing instance needs a
width bound. The returned constraints have a directly checked residual. -/
theorem choose_spec (k : Fin n) (x : J → R)
    (lo : ∀ j, 0 ≤ x j) (hi : ∀ j, x j ≤ 1)
    (fits : ∀ i, (p k i).value x ≤ (q k i).value x)
    (hp : ∀ i, (p k i).atScale 1 (fun _ => 1) ≤ B)
    (hq : ∀ i, (q k i).atScale 1 (fun _ => 1) ≤ B) :
    let a := choose hn score p q B
    let y := candidate (p a) (q a) B
    let T := scale I B
    score k ≤ score a ∧ 0 < T ∧ (∀ j, y j ≤ T) ∧
      ∀ i, (p a i).atScale T y ≤ (q a i).atScale T y + T := by
  have ok := approximate (p k) (q k) x lo hi fits hp hq
  have win := IndexFold.select_spec hn score
    (fun a => errors (p a) (q a) (scale I B) (candidate (p a) (q a) B) = 0)
    (j := k) ((errors_zero _ _ _ _).mpr ok.2.2)
  exact ⟨win.2, ok.1, candidate_le _ _ _, (errors_zero _ _ _ _).mp win.1⟩

end Engine.Library.Form
