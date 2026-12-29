import Applications.PathsSource
import Engine.Sampling
import Engine.WorkBound

namespace Regional
open Engine

variable {n m : Nat}
abbrev Edge (n : Nat) := Fin n × Nat

structure Problem (n m : Nat) where
  graph : DirectedPaths.Graph n
  members : Fin m → List (Fin n)
  deadline : Fin m → Nat
  marked : Edge n → Bool
  toll : Edge n → Nat
  hops : Nat
  tollLimit : Nat

namespace Problem

variable (p : Problem n m)

def hasMark (xs : List (Edge n)) : Prop := ∃ e ∈ xs, p.marked e = true

def withinHops (xs : List (Edge n)) : Prop := xs.length ≤ p.hops

def withinToll (xs : List (Edge n)) : Prop := (xs.map p.toll).sum ≤ p.tollLimit

def eligible (xs : List (Edge n)) : Prop :=
  p.hasMark xs ∧ p.withinHops xs ∧ p.withinToll xs

def history : Constraint (Edge n) (Bool × (Fin (p.hops + 2) × Fin (p.tollLimit + 2)))
    p.eligible :=
  ((Constraint.any p.marked).both
    ((Constraint.atMost (fun _ : Edge n => 1) p.hops).both
      (Constraint.atMost p.toll p.tollLimit))).congr fun xs => by
    simp [eligible, hasMark, withinHops, withinToll]

def reaches (a : Fin n) (b : Fin m) (d : Nat) : Prop :=
  ∃ v ∈ p.members b, ∃ xs, (DirectedPaths.routing p.graph a).Trace v d xs ∧ p.eligible xs

def serves (a : Fin n) (b : Fin m) : Prop :=
  ∃ d, p.reaches a b d ∧ d ≤ p.deadline b

def prepare (a : Fin n) : Prepared (p.reaches a) (id : Nat → Nat) :=
  ((DirectedPaths.realizes p.graph a).prepareFilter p.history).group p.members

def table : Plan (Tests p.serves) :=
  (Decisions.thresholds p.prepare p.deadline).cache (Enumeration.fin n) (Enumeration.fin m)

def sample (draws : List (Fin n)) (s : Finset (Fin m)) : Plan (Finset (Fin m)) :=
  p.table.sample draws s

def greedy (rounds : Nat) (s : Finset (Fin m)) : Plan (Finset (Fin m)) :=
  p.table.greedy (Enumeration.fin n) rounds s

theorem sample_expected_remaining (law : Independent.Law (Fin n)) {q : ℚ}
    (factor : 0 ≤ q ∧ q < 1) (miss : ∀ b, Tests.miss law p.serves b ≤ q)
    (rounds : Nat) (s : Finset (Fin m)) :
    law.average rounds (fun xs => ((p.sample xs s).value.card : ℚ)) ≤
      (s.card : ℚ) * q ^ rounds :=
  p.table.sample_expected law factor miss rounds s

theorem greedy_remaining (law : Independent.Law (Fin n)) {q : ℚ}
    (factor : 0 ≤ q ∧ q < 1) (miss : ∀ b, Tests.miss law p.serves b ≤ q)
    (rounds : Nat) (s : Finset (Fin m)) :
    ((p.greedy rounds s).value.card : ℚ) ≤ (s.card : ℚ) * q ^ rounds :=
  p.table.greedy_card (Enumeration.fin n) law factor miss rounds s

theorem sample_failure (law : Independent.Law (Fin n)) {q : ℚ}
    (factor : 0 ≤ q ∧ q < 1) (miss : ∀ b, Tests.miss law p.serves b ≤ q)
    (rounds : Nat) (s : Finset (Fin m)) :
    law.average rounds (fun xs => if (p.sample xs s).value.card = 0 then (0 : ℚ) else 1) ≤
      (s.card : ℚ) * q ^ rounds :=
  p.table.sample_failure law factor miss rounds s

theorem greedy_success (law : Independent.Law (Fin n)) {q : ℚ}
    (factor : 0 ≤ q ∧ q < 1) (miss : ∀ b, Tests.miss law p.serves b ≤ q)
    {rounds : Nat} {s : Finset (Fin m)} (enough : (s.card : ℚ) * q ^ rounds < 1) :
    (p.greedy rounds s).value = ∅ :=
  p.table.greedy_success (Enumeration.fin n) law factor miss enough

derive_work sample_work for sample table prepare DirectedPaths.routing Enumeration.fin
derive_work greedy_work for greedy table prepare DirectedPaths.routing Enumeration.fin

end Problem
end Regional
