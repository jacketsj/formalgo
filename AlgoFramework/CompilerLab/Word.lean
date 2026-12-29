import CompilerLab.NatStream
import CompilerLab.Lower

/-!
# From a pair expression to a complete linear-time word RAM theorem

LLM-generated; not checked by a human.
-/

open Formalgo Formalgo.Lib.IR

namespace CompilerLab.Word

abbrev Rows := List (ℕ × ℕ)

def spec (e : E) : IOSpec Rows ℕ :=
  ⟨fun xs y => y = reduce e Arith.eval (· + ·) 0 xs⟩

private theorem fold_sum (e : E) (xs : Rows) (z : ℕ) :
    reduce e Arith.eval (· + ·) z xs =
      z + (xs.map (fun p => value e p.1 p.2)).sum := by
  induction xs generalizing z with
  | nil => simp [reduce]
  | cons p xs ih =>
    change reduce e Arith.eval (· + ·) (z + value e p.1 p.2) xs = _
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem metric (xs : Rows) :
    xs.length ≤ inputMetric xs ∧
    ∀ p ∈ xs, p.1 ≤ inputMetric xs ∧ p.2 ≤ inputMetric xs := by
  have h (n : ℕ) (hn : n ∈ xs.length :: xs.flatMap (fun p => [p.1, p.2])) :=
    le_inputMetric xs (n := n) (by rw [NatStream.encode_pairs]; exact hn)
  refine ⟨h _ List.mem_cons_self, fun p hp => ?_⟩
  exact ⟨h _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)),
    h _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, by simp⟩))⟩

def cap (e : E) (xs : Rows) : ℕ := (inputMetric xs + 2) ^ (exponent e + 1) + 2

def time (xs : Rows) : ℕ := 5 * (xs.length + 1)

private theorem power (e : E) (xs : Rows) :
    inputMetric xs + 2 ≤ (inputMetric xs + 2) ^ (exponent e + 1) :=
  Nat.le_self_pow (by omega) _

theorem polynomial (e : E) :
    ∃ C d : ℕ, ∀ xs, cap e xs + time xs ≤ C * (inputMetric xs + 2) ^ d := by
  refine ⟨7, exponent e + 1, fun xs => ?_⟩
  have := (metric xs).1
  have := power e xs
  unfold cap time
  omega

private theorem total (f : ℕ × ℕ → ℕ) (xs : Rows) (b : ℕ)
    (h : ∀ p ∈ xs, f p ≤ b) : (xs.map f).sum ≤ b * xs.length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm (f p)]
    exact Nat.add_le_add (ih (fun q hq => h q (List.mem_cons_of_mem _ hq))) (h p List.mem_cons_self)

theorem realizes (e : E) : AlgoIR.Realizes (NatStream.prog (lower e)) (spec e) (cap e) time := by
  intro xs
  let m := inputMetric xs + 2
  obtain ⟨hlen, hv⟩ := metric xs
  have hm : 2 ≤ m := by unfold m; omega
  have hw : m < cap e xs := by unfold m cap; have := power e xs; omega
  have he (p) (hp : p ∈ xs) := correct e p.1 p.2 m hm
    (by unfold m; have := (hv p hp).1; omega) (by unfold m; have := (hv p hp).2; omega)
  have hcap : m ^ exponent e < cap e xs := by
    have h := Nat.pow_le_pow_right (show 0 < m by omega)
      (show exponent e ≤ exponent e + 1 by omega)
    change _ < m ^ (exponent e + 1) + 2
    omega
  have hs : (xs.map (fun p => value e p.1 p.2)).sum < cap e xs := by
    apply lt_of_le_of_lt (total _ _ (m ^ exponent e) (fun p hp => (he p hp).1))
    change _ < m ^ (exponent e + 1) + 2
    rw [pow_succ]
    have := Nat.mul_le_mul_left (m ^ exponent e) (show xs.length ≤ m by unfold m; omega)
    omega
  have hmx : inputMetric xs < cap e xs := by unfold m at hw; omega
  obtain ⟨st, k, hr, ht, hi, ho⟩ := NatStream.run (lower e) (value e) xs (cap e xs)
    (by omega) (hlen.trans_lt hmx)
    (fun p h => ⟨(hv p h).1.trans_lt hmx, (hv p h).2.trans_lt hmx⟩)
    (fun p h => (he p h).2 _ hcap) hs
  refine ⟨_, st, k, hr, by unfold time; omega, hi, ho, ?_⟩
  simp [spec, fold_sum]

def target (e : E) :=
  operations (compileNat (compileBlock (NatStream.prog (lower e))))

/-- The only argument is a finite expression. The constant can depend on its syntax. -/
theorem linear (e : E) :
    ∃ C : ℕ, (tdWordRAM (target e)).SolvableWithin (spec e)
      (fun xs => C * (xs.length + 1)) := by
  obtain ⟨C, h⟩ := AlgoIR.solvableWithin_of_supported (target e) (NatStream.prog (lower e))
    (supports _) (NatStream.wf _ (slots e)) (spec e) (cap e) time
    (fun xs => by unfold cap; omega) (polynomial e) (realizes e) time (fun _ => le_rfl)
  refine ⟨C * 5, ?_⟩
  simpa only [time, Nat.mul_assoc] using h

end CompilerLab.Word
