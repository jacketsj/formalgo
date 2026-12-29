import AlgoFramework
import Applications.Envelope

/-! An outer convergence proof controls the number of updates. Each
update can itself be a solver, with a different state type and a different
price for each input. Expensive updates can draw down stored credit. -/
namespace NestedEstimates
open Engine

variable {R S T O : Type} {outer : Dynamics S O} {goal : S → O → Prop}
    {valid : S → S → Prop} {rounds : S → Nat} {gap seed tolerance : S → R}
    {q slack : R}

/-- Apply an existing numerical estimate and assemble the nested bound. -/
theorem assemble [Mul R] [Pow R Nat] [Add R] [Preorder R]
    (sound : outer.Correct goal)
    (safe : outer.Tracks id (fun i _ s => valid i s))
    (estimate : outer.Tracks id (fun i n s => gap s ≤ q ^ n * seed i + slack))
    (enough : ∀ i, q ^ rounds i * seed i + slack ≤ tolerance i)
    (active : ∀ i s t, valid i s → outer.step s t → tolerance i < gap s)
    {inner : S → Dynamics T S} {fee : S → T → T → Nat} {price : S → Nat}
    (move : ∀ s, (inner s).Correct (fun _ t => outer.step s t))
    (cost : ∀ s, (inner s).Bounded (fee s) (fun _ => price s))
    (credit : S → Nat) (rate : Nat)
    (pays : ∀ s t, outer.step s t → price s + credit t ≤ credit s + rate)
    {finish : S → Counted O} {last : Nat}
    (exit : ∀ s, Records (finish s) (fun o w => outer.returns s o ∧ w.toAdd ≤ last))
    (start : S → T) (i : S) :
    Records (Recording.loop (fun s => (inner s).counted (fee s) (start s)) finish i)
      (fun o w => goal i o ∧ w.toAdd ≤ credit i + rate * rounds i + last) :=
  let time := Envelope.duration safe estimate tolerance enough active
  sound.nest (time.amortize (fun s _ => price s) credit rate pays)
    (fun s => (move s).counted (cost s) (start s)) exit i

end NestedEstimates
