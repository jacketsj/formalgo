import Engine.Library.Euler
import BlockFlow.Gen.BinaryRounding

/-!
# G6b: parity mask for the executable Euler provider

The odd numerator mask is the residue modulo two. When the
integer inflow is even at every vertex, the mask has even net
under the incidence convention. The generic Euler traversal
therefore returns a zero-net orientation of exactly the odd
edges. This does not require a cycle decomposition.
-/

namespace BlockFlow.Gen.BinaryRounding

open Engine
open Engine.Library Finset

variable {n m : ℕ}

/-- Read a stored edge vector by its finite index. -/
def vectorFn {A : Type} (v : Vector A m) : Fin m → A := fun e => v[e.val]

/-- The digraph of the stored endpoints, with BlockFlow inflow convention. -/
def storedGraph (x : Euler.Input n m) : Digraph n m := ⟨x.graph.src, x.graph.dst⟩

/-- Replace the enabled mask by the odd numerator indicator. -/
def oddInput (x : Euler.Input n m) (N : Vector ℤ m) : Euler.Input n m :=
  { x with enabled := Vector.ofFn (fun e => decide (vectorFn N e % 2 = 1)) }

/-- The odd mask leaves the graph untouched. -/
-- Sketch: It replaces just the enabled vector.
@[simp] theorem oddInput_graph (x : Euler.Input n m) (N : Vector ℤ m) :
    (oddInput x N).graph = x.graph := rfl

/-- The stored mask is true precisely on odd numerator entries. -/
-- Sketch: The integer oddness characterization is residue one modulo two.
theorem oddInput_use (x : Euler.Input n m) (N : Vector ℤ m) (e : Fin m) :
    (oddInput x N).use e = true ↔ Odd (vectorFn N e) := by
  simp [oddInput, Euler.Input.use, Int.odd_iff]

/-- The enabled indicator equals the numerator's residue modulo two. -/
-- Sketch: For an integer, that residue is either zero or one.
theorem oddInput_indicator (x : Euler.Input n m) (N : Vector ℤ m) (e : Fin m) :
    (oddInput x N).indicator e = vectorFn N e % 2 := by
  rcases Int.emod_two_eq_zero_or_one (vectorFn N e) with h | h <;>
    simp [Euler.Input.indicator, oddInput, Euler.Input.use, h]

/-- The two graph conventions differ by a sign in their net flow. -/
-- Sketch: Negate every summand of BlockFlow inflow.
theorem stored_net_eq (x : Euler.Input n m) (f : Fin m → ℤ) (v : Fin n) :
    x.graph.net f v = -(storedGraph x).inflow f v := by
  unfold Incidence.net Incidence.transfer storedGraph Digraph.inflow
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  ring

/-- Every even-inflow numerator gives an even-net mask for the
Euler orientation provider. -/
-- Sketch: The difference of numerator and indicator is even
-- on every edge. Sum the even signed incidences and subtract
-- from the even numerator net.
theorem oddInput_evenNet (x : Euler.Input n m) (N : Vector ℤ m)
    (hin : ∀ v, Even ((storedGraph x).inflow (vectorFn N) v)) :
    (oddInput x N).EvenNet := by
  intro v
  have hN : Even (x.graph.net (vectorFn N) v) := by
    rw [stored_net_eq]
    obtain ⟨k, hk⟩ := hin v
    exact ⟨-k, by omega⟩
  have hdiff : Even (x.graph.net (fun e => vectorFn N e - (oddInput x N).indicator e) v) := by
    unfold Incidence.net
    apply even_sum
    intro e _
    have he : Even (vectorFn N e - (oddInput x N).indicator e) := by
      rw [oddInput_indicator]
      exact ⟨vectorFn N e / 2, by omega⟩
    unfold Incidence.transfer
    by_cases hs : x.graph.src e = v <;> by_cases ht : x.graph.dst e = v
    · simp [hs, ht]
    · simpa [hs, ht] using he
    · simpa [hs, ht] using he.neg
    · simp [hs, ht]
  rw [x.graph.net_sub] at hdiff
  obtain ⟨a, ha⟩ := hN
  obtain ⟨b, hb⟩ := hdiff
  rw [oddInput_graph]
  exact ⟨a - b, by omega⟩

/-- The executable orientation of the odd numerator mask has
precisely the odd edges marked and zero signed net. -/
-- Sketch: Instantiate the generic orientation theorem at oddInput.
theorem odd_orientation (x : Euler.Input n m) (N : Vector ℤ m)
    (hin : ∀ v, Even ((storedGraph x).inflow (vectorFn N) v)) :
    Euler.OrientationOK (oddInput x N) (Euler.orient (oddInput x N)) :=
  Euler.orient_correct _ (oddInput_evenNet x N hin)

end BlockFlow.Gen.BinaryRounding
