import Engine.Captured
import Engine.Range
import Mathlib.Logic.Function.Iterate

/-! Fixed-length iteration plans traverse the index range without
constructing a list of indices. The original length is retained as a
scalar and the accumulator evolves in place. -/
namespace Engine.Algorithm
variable {S P : Type}

/-- Keep the iteration count alongside the final accumulator. -/
private def rangeFoldState (step : S → Nat → S) :
    Algorithm (fun x : Nat × S => (x.1, (List.range x.1).foldl step x.2)) where
  kernel := Kernel.forRange Prod.fst (fun x i => (x.1, step x.2 i))
  cost x := 2 * x.1 + 3
  correct := by
    intro x
    let I (i : Nat) (z : Nat × S) := z.1 = x.1 ∧ z.2 = (List.range i).foldl step x.2
    have h := Kernel.meets_forRange Prod.fst (fun z i => (z.1, step z.2 i)) I
      (x := x) ⟨rfl, rfl⟩ (by
        intro i z hi _ _
        refine ⟨hi.1, hi.1, ?_⟩
        change step z.2 i = (List.range (i + 1)).foldl step x.2
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hi.2])
    exact h.weaken (fun _ hy => Prod.ext hy.1 hy.2) (Nat.le_refl _)

/-- Fold the successive indices from zero to the supplied length,
starting with the supplied accumulator. -/
def rangeFold (step : S → Nat → S) :
    Algorithm (fun x : Nat × S => (List.range x.1).foldl step x.2) :=
  (rangeFoldState step).map Prod.snd

/-- Repeat an update a supplied number of times. -/
def iterate (step : S → S) : Algorithm (fun x : Nat × S => step^[x.1] x.2) :=
  (rangeFold (fun s _ => step s)).congr (by
    rintro ⟨n, s⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Function.iterate_succ_apply', ih])

/-- Keep a separate fixed parameter available to every index update,
without copying it or rebuilding the accumulator at each iteration. -/
def rangeFoldWith (step : P → S → Nat → S) :
    Algorithm (fun x : Nat × (P × S) => (List.range x.1).foldl (step x.2.1) x.2.2) :=
  ((rangeFoldState (fun ps i => (ps.1, step ps.1 ps.2 i))).map (fun x => x.2.2)).congr
    (fun x => congrArg Prod.snd (Kernel.foldl_captured step (List.range x.1) x.2.1 x.2.2))

/-- Repeat a function that also uses a fixed environment. -/
def iterateWith (step : P → S → S) :
    Algorithm (fun x : Nat × P × S => (step x.2.1)^[x.1] x.2.2) :=
  (rangeFoldWith (fun p s _ => step p s)).congr (by
    rintro ⟨n, p, s⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Function.iterate_succ_apply', ih])

end Engine.Algorithm
