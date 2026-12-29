import BlockFlow.Gen.BinaryReplayCursor
import Engine.MethodPostprocess

/-! # Binary replay with a retained suffix

BinaryReplay.run already threads a raw-word cursor through
adaptive calls. Here the same finite decision tree is observed
with its actual number of consumed bits and remaining suffix.
The joint law factors through the consumed count.
-/
namespace BlockFlow.Gen.BinaryReplay

open Engine Engine.Independent

variable {A : Type}

/-- Attach the exact number of requests executed on the chosen path. -/
def counted : Method Ret A → Method Ret (A × ℕ)
  | .done a => pure (a, 0)
  | .call q k => .call q (fun b => (fun z => (z.1, z.2 + 1)) <$> counted (k b))

/-- Result, consumed bit count, and unused suffix. Like the raw
cursor, short input is padded by zero. -/
def remainder : Method Ret A → List (Fin 2) → A × ℕ × List (Fin 2)
  | .done a, xs => (a, 0, xs)
  | .call _ k, xs =>
      let z := remainder (k (xs.headD 0)) xs.tail
      (z.1, z.2.1 + 1, z.2.2)

/-- The fair bit provider for binary methods. -/
noncomputable def fair : (q : Unit) → PMF (Ret q) :=
  fun _ => PMF.uniformOfFintype (Fin 2)

/-- The full remaining suffix of the machine's raw tape and the
consumed count agree with the typed replay observation. -/
theorem remainder_run (xs : List ℕ) (m : Method Ret A) (i : ℕ) :
    remainder m ((xs.drop i).map digit) =
      ((run xs m i).1, (run xs m i).2 - i, (xs.drop (run xs m i).2).map digit) := by
  induction m generalizing i with
  | done => simp [remainder, run]
  | call q k ih =>
      rw [remainder, ← read_suffix, ← List.map_tail, List.tail_drop, ih]
      obtain ⟨n,hn⟩ := bounded (k (read xs i))
      have h := (run_count xs (k (read xs i)) (i + 1) n hn).1
      simp only [run]
      congr 2; omega

/-- A bounded replay never consumes more than the supplied
allowance. On a fully funded tape, its remainder has precisely
the unconsumed length. -/
theorem remainder_length (m : Method Ret A) {n : ℕ} (h : m.Within (fun _ => 1) n)
    (xs : List (Fin 2)) (hx : n ≤ xs.length) :
    let z := remainder m xs
    z.2.1 ≤ n ∧ z.2.1 + z.2.2.length = xs.length := by
  induction m generalizing n xs with
  | done => simp [remainder]
  | call q k ih =>
      have hn : 0 < n := by
        obtain ⟨_,u,hu⟩ := Method.Accounts.exists_result (R := Ret)
          (fun _ => ⟨0⟩) (h 0)
        change 1 + u ≤ n at hu
        omega
      cases xs with
      | nil => simp at hx; omega
      | cons b xs =>
        have hk : (k b).Within (fun _ => 1) (n - 1) :=
          Method.Accounts.weaken (h b) (fun _ t ht => by change 1 + t ≤ n at ht; omega)
        have ht := ih b hk xs (by simp at hx; omega)
        simp only [remainder,List.headD_cons,List.tail_cons,List.length_cons]
        dsimp only at ht
        omega

/-- An adaptive continuation sees only the unused digits.
The consumed counts add for every path, including short tapes. -/
theorem remainder_bind {B : Type} (m : Method Ret A) (f : A → Method Ret B)
    (xs : List (Fin 2)) :
    remainder (m >>= f) xs =
      let z := remainder m xs
      let w := remainder (f z.1) z.2.2
      (w.1, z.2.1 + w.2.1, w.2.2) := by
  induction m generalizing xs with
  | done a => change remainder (f a) xs = _; simp [remainder]
  | call q k ih =>
      change remainder (.call q (fun b => k b >>= f)) xs = _
      simp only [remainder, ih]
      congr 2
      omega

/-- Additional suffix bits cannot affect a method whose complete
allowance already fits in the prefix. Only the remainder grows. -/
theorem remainder_append (m : Method Ret A) (xs ys : List (Fin 2))
    (h : m.Within (fun _ => 1) xs.length) :
    remainder m (xs ++ ys) =
      let z := remainder m xs
      (z.1, z.2.1, z.2.2 ++ ys) := by
  induction m generalizing xs with
  | done => rfl
  | call q k ih =>
      cases xs with
      | nil =>
          obtain ⟨_,t,ht⟩ := Method.Accounts.exists_result (R := Ret)
            (fun _ => ⟨0⟩) (h 0)
          exact False.elim (by change 1 + t ≤ 0 at ht; omega)
      | cons b xs =>
          have hk : (k b).Within (fun _ => 1) xs.length :=
            Method.Accounts.weaken (h b) (fun _ t ht => by
              change 1 + t ≤ xs.length + 1 at ht
              omega)
          simp only [List.cons_append, remainder,List.headD_cons,List.tail_cons,ih b xs hk]

-- Sketch: Each head digit has the same fair law as the current
-- method's request. Conditional on that digit, the induction
-- hypothesis provides the independent remaining suffix.
theorem remainder_law (m : Method Ret A) {n : ℕ} (h : m.Within (fun _ => 1) n) :
    (tapePMF (Law.uniform (Fin 2)) n).map (remainder m) =
      ((counted m).interpret fair).bind (fun z =>
        (tapePMF (Law.uniform (Fin 2)) (n - z.2)).map (fun xs => (z.1,z.2,xs))) := by
  induction m generalizing n with
  | done a =>
      change _ = (PMF.pure (a, 0)).bind _
      rw [PMF.pure_bind]
      simp [remainder]
  | call q k ih =>
      cases n with
      | zero =>
          obtain ⟨_,t,ht⟩ := Method.Accounts.exists_result (R := Ret)
            (fun _ => ⟨0⟩) (h 0)
          exact False.elim (by change 1 + t ≤ 0 at ht; omega)
      | succ n =>
          rw [tapePMF, ← uniform_lawPMF, PMF.map_bind, counted, Method.interpret]
          change _ = ((fair q).bind (fun b =>
            ((fun z => (z.1,z.2 + 1)) <$> counted (k b)).interpret fair)).bind _
          rw [PMF.bind_bind]
          unfold fair
          congr 1
          funext b
          rw [PMF.map_comp]
          let shift : A × ℕ × List (Fin 2) → A × ℕ × List (Fin 2) :=
            fun z => (z.1,z.2.1 + 1,z.2.2)
          have he : remainder (Method.call q k) ∘ List.cons b = shift ∘ remainder (k b) :=
            rfl
          rw [he, ← PMF.map_comp]
          have hk : (k b).Within (fun _ => 1) n := Method.Accounts.weaken (h b)
            (fun _ t ht => by change 1 + t ≤ n + 1 at ht; omega)
          rw [ih b hk, PMF.map_bind, Method.interpret_pmf_map, PMF.bind_map]
          congr 1
          funext z
          rw [PMF.map_comp]
          simp [shift, Function.comp_def]

end BlockFlow.Gen.BinaryReplay
