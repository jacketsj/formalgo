import BlockFlow.Gen.BinaryReplay

/-! Indexed replay of a shared flat tape. The cursor counts reads,
including padded zero reads, so successive adaptive subcalls have
one precise boundary even on short or malformed word input. -/

namespace BlockFlow.Gen.BinaryReplay
open Engine

def digit (v : ℕ) : Fin 2 := ⟨v % 2, Nat.mod_lt _ (by decide)⟩

def read (xs : List ℕ) (i : ℕ) : Fin 2 := digit (xs[i]?.getD 0)

def run {A : Type} (xs : List ℕ) : Method Ret A → ℕ → A × ℕ
  | .done a, i => (a,i)
  | .call _ k, i => run xs (k (read xs i)) (i+1)

variable {A B : Type}

/-- Replay through a linked continuation threads the actual
consumed offset into the next call. -/
-- Sketch: Induct over the finite binary method, taking its chosen
-- outgoing edge at the current tape index.
theorem run_bind (xs : List ℕ) (m : Method Ret A) (f : A → Method Ret B) (i : ℕ) :
    run xs (m >>= f) i = run xs (f (run xs m i).1) (run xs m i).2 := by
  induction m generalizing i with
  | done => rfl
  | call q k ih => exact ih (read xs i) (i+1)

/-- Record projection or other pure postprocessing leaves the
consumed offset unchanged. -/
-- Sketch: Specialize the bind law to a pure continuation.
theorem run_map (xs : List ℕ) (m : Method Ret A) (f : A → B) (i : ℕ) :
    run xs (f <$> m) i = (f (run xs m i).1,(run xs m i).2) := by
  rw [← bind_pure_comp,run_bind]
  rfl

/-- Every consumed digit, including padding, advances exactly one
slot; a completed path under a unit budget consumes at most it. -/
-- Sketch: Charge one bit to the current request and apply the
-- continuation's weakened budget.
theorem run_count (xs : List ℕ) (m : Method Ret A) (i k : ℕ)
    (h : m.Within (fun _ => 1) k) : i ≤ (run xs m i).2 ∧ (run xs m i).2 ≤ i+k := by
  induction m generalizing i k with
  | done => simp [run]
  | call q f ih =>
    have hk : 1 ≤ k := by
      obtain ⟨_,t,ht⟩ := Method.Accounts.exists_result
        (R:=Ret) (fun _ => ⟨0⟩) (h (read xs i))
      change 1+t ≤ k at ht
      omega
    have hh : (f (read xs i)).Within (fun _ => 1) (k-1) :=
      Method.Accounts.weaken (h _) (fun _ t ht => by change 1+t ≤ k at ht; omega)
    have h' := ih (read xs i) (i+1) (k-1) hh
    simpa only [run] using (show i ≤ (run xs (f (read xs i)) (i+1)).2 ∧
      (run xs (f (read xs i)) (i+1)).2 ≤ i+k by omega)

/-- Reading the current raw word is the same as taking the first
decoded digit of the remaining tape. -/
-- Sketch: Compare the head of the dropped list with indexed
-- lookup; both use zero padding beyond the final supplied word.
theorem read_suffix (xs : List ℕ) (i : ℕ) :
    read xs i = ((xs.drop i).map digit).headD 0 := by
  unfold read
  rw [List.headD_eq_head?_getD,List.head?_map,List.head?_drop]
  cases h : xs[i]? <;> rfl

/-- Indexed playback produces the original finite digital replay on
the remaining suffix, with an additional consumed-word count. -/
-- Sketch: The head is the indexed digit; dropping one more word
-- matches the tail used by the original binary interpreter.
theorem run_value (xs : List ℕ) (m : Method Ret A) (i : ℕ) :
    (run xs m i).1 = play m ((xs.drop i).map digit) := by
  induction m generalizing i with
  | done => rfl
  | call q k ih =>
    rw [run,play,←read_suffix,ih]
    congr 1
    rw [←List.map_tail,List.tail_drop]

/-- In particular the initial indexed tape gives exactly the
original playback on the canonical bit words. -/
-- Sketch: The canonical residue of either bit is itself.
theorem run_bits (xs : List (Fin 2)) (m : Method Ret A) :
    (run (xs.map Fin.val) m 0).1 = play m xs := by
  rw [run_value,List.drop_zero,List.map_map]
  have h : digit ∘ Fin.val = (id : Fin 2 → Fin 2) := by
    funext i
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  rw [h,List.map_id]

end BlockFlow.Gen.BinaryReplay
