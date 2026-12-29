import Engine.Library.Buckets
import Engine.MethodGather

/-!
# Forward insertion into stable buckets

Store each growing row in reverse creation order. Each append takes
a single indexed cons. Materialize the forward rows just once, when
the table is closed. No distinctness of keys or entries is required.
-/

namespace Engine.Buckets

variable {n : ℕ} {α : Type}

/-- Logical view of an open table. For use in specifications. -/
def forward (a : Vector (List α) n) (i : Fin n) : List α :=
  (row a i).reverse

-- Sketch: Front insertion becomes a final singleton after reversal.
theorem forward_put (i : Fin n) (v : α) (a : Vector (List α) n) :
    forward (put (i,v) a) = Function.update (forward a) i (forward a i ++ [v]) := by
  funext j
  rw [forward, row_put, Function.update_apply]
  by_cases h : i = j
  · subst j
    simp [forward]
  · simp [forward, h, Ne.symm h]

-- Sketch: Every slot starts with the empty list.
theorem forward_empty :
    forward (Vector.replicate n ([] : List α)) = fun _ => [] := by
  funext j
  simp [forward, row]

/-- Materialize the logical rows with one traversal per bucket. -/
def close (a : Vector (List α) n) : Vector (List α) n :=
  a.map List.reverse

-- Sketch: Mapping once implements the forward observation at each index.
theorem close_read (a : Vector (List α) n) :
    Method.readVector (close a) = forward a := by
  funext i
  simp [close, Method.readVector, forward, row]

-- Sketch: Reversal preserves total payload.
theorem size_close (a : Vector (List α) n) : size (close a) = size a := by
  simp [size, row, close]

end Engine.Buckets
