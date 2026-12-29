import BlockFlow.Impl.Build.Sweeps
import BlockFlow.Impl.Build.Growth
import BlockFlow.Impl.Point.Events

/-!
# Total payload of the indexed matrix

The estimate counts both occurrences of each record. It depends on
the input lists and works for every service reply. This includes
the cases of empty cuts and repeated memberships.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

open Method

variable (resBal : Fin n → V) (resCap : Fin m → V) (zero : V)

-- Sketch: Ignore the arithmetic replies and observe only the two
-- tables produced by the optional second pass.
theorem cut_growth (k : Fin L) (mark : Fin (n + m) → Bool) (s : Entries V m J L K) :
    Grows (fun z => cells z.2) (cells s) (4 * span x (x.cuts k))
      (cut x resBal resCap k zero mark s) := by
  unfold cut
  apply Grows.any
  intro st
  apply Grows.any
  intro g
  apply Grows.any
  intro neg
  apply (ensures_bind _ _ _).mpr
  exact Ensures.weaken (cond_growth _ s (scatter_growth x k mark st.1 neg s (x.cuts k)))
    fun _ h => h

def payload (s : State V m J L K) := cells s.1

-- Sketch: Sum the incidence volumes in the actual order of the cuts.
theorem cuts_growth (ks : List (Fin L)) (scratch : Vector Bool (n + m))
    (s : State V m J L K) :
    Grows payload (payload s) (4 * (ks.map fun k => span x (x.cuts k)).sum)
      (cuts x resBal resCap zero ks scratch s) := by
  induction ks generalizing s scratch with
  | nil => exact Nat.le_add_right _ _
  | cons k ks ih =>
    rw [cuts, List.map_cons, List.sum_cons, Nat.mul_add]
    exact (cut_growth x resBal resCap zero k _ s.1).bind _ fun _ => ih _ _

-- Sketch: Each edge emits one flow-to-load entry in both tables.
theorem flowLoads_growth (four : V) (s : Entries V m J L K) :
    Grows cells (cells s) (2 * m)
      ((List.finRange m).foldlM (flowLoad x zero four) s) := by
  have h (a : Entries V m J L K) (e : Fin m) :
      Grows cells (cells a) 2 (flowLoad x zero four a e) := by
    unfold flowLoad
    repeat' (apply Grows.any; intro)
    exact (cells_push a _ _ _ _ _).le
  simpa [Nat.mul_comm] using Grows.fold cells (flowLoad x zero four) (fun _ => 2)
    h (List.finRange m) s

-- Sketch: Each group emits one singleton coefficient in both tables.
theorem loads_growth (four quarter : V) (resLoad : Fin J → V) (s : State V m J L K) :
    Grows payload (payload s) (2 * J)
      ((List.finRange J).foldlM (load x four quarter resLoad) s) := by
  have h (a : State V m J L K) (j : Fin J) :
      Grows payload (payload a) 2 (load x four quarter resLoad a j) := by
    unfold load
    repeat' (apply Grows.any; intro)
    exact (cells_push a.1 _ _ _ _ _).le
  simpa [Nat.mul_comm] using Grows.fold payload (load x four quarter resLoad) (fun _ => 2)
    h (List.finRange J) s

/-- Uniform payload budget for opening, sorting and packing the table. -/
def capacity := 4 * Point.volume x + (2 * m + 2 * J)

-- Sketch: Begin with empty tables. Combine the incidence estimate and
-- the two fixed sweeps, then sum over every cut index.
theorem sweeps_size (four quarter : V) (resLoad : Fin J → V) :
    (sweeps x zero four quarter resBal resCap resLoad).Ensures
      (fun s => payload s ≤ capacity x) := by
  let init : State V m J L K := (Tables.empty, Vector.replicate (L + J) zero)
  have he : payload init = 0 := by
    simp [init, payload, cells, Tables.empty, Buckets.size, Buckets.row]
  have h := cuts_growth x resBal resCap zero (List.finRange L)
    (Vector.replicate (n + m) false) init
  rw [he, Buckets.sum_finRange] at h
  have h' : Grows payload 0 (capacity x) (sweeps x zero four quarter resBal resCap resLoad) :=
    h.bind (2 * m + 2 * J) fun s => (flowLoads_growth x zero four s.1).bind (2 * J)
      fun a => loads_growth x four quarter resLoad (a, s.2)
  exact Ensures.weaken h' fun s hs => by simpa using hs

end BlockFlow.Impl.Build
