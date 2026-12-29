import Engine.TraverseCompiler
import Engine.WalkFacts

namespace Ripple
open Engine.Access

def p : Traversal where
  start := fun _ _ _ => pure 1
  step := fun n i _ => do
    let bit ← Engine.Access.read (i - 1)
    if bit = 0 then
      write (i - 1) 1
      pure 0
    else
      write (i - 1) 0
      pure (advance n i)
  finish := fun _ i _ => if i = 0 then pure 0 else pure 1

def digit (x : ℕ) : ℕ := if x = 0 then 0 else 1

def value (a : Array ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => value a k + digit (cell a k) * 2^k

private theorem value_write (a : Array ℕ) (n j v : ℕ) (hj : j < a.size) :
    value (a.setIfInBounds j v) n + (if j < n then digit (cell a j) * 2^j else 0) =
      value a n + (if j < n then digit v * 2^j else 0) := by
  induction n with
  | zero => simp [value]
  | succ k ih =>
    by_cases h : k = j
    · subst k
      simp [value, cell_write, hj] at ih ⊢
      omega
    · rw [value, value, cell_write, if_neg (fun he => h he.2)]
      have hk : j < k + 1 ↔ j < k := by omega
      rw [if_congr hk rfl rfl, if_congr hk rfl rfl]
      omega

private theorem carry (n x fuel j : ℕ) (a : Array ℕ) (hs : a.size = n)
    (hj : j + fuel = n) :
    let r := (walk p.step n x fuel (j+1)).run a
    value r.2 n + digit r.1 * 2^n = value a n + 2^j := by
  induction fuel generalizing j a with
  | zero =>
    have he : j = n := by omega
    simp [walk_run_zero_fuel, digit, he]
  | succ fuel ih =>
    have hcursor : j + 1 ≠ 0 := by omega
    have hbound : j < n := by omega
    rw [walk_run_succ _ _ _ _ _ _ hcursor]
    by_cases hz : cell a j = 0
    · walk_step [p, Nat.add_sub_cancel, hz]
      have hw := value_write a n j 1 (by omega)
      simpa [hbound, digit, hz] using hw
    · walk_step [p, Nat.add_sub_cancel, hz]
      have hw := value_write a n j 0 (by omega)
      simp [hbound, digit, hz] at hw
      by_cases ha : j + 1 < n
      · rw [advance, if_pos ha]
        have hc := ih (j+1) (a.setIfInBounds j 0) (by simpa using hs) (by omega)
        dsimp only at hc ⊢
        change
          (let r := (walk p.step n x fuel (j+1+1)).run (a.setIfInBounds j 0)
           value r.2 n + digit r.1 * 2^n) = value a n + 2^j
        rw [pow_succ] at hc
        dsimp only
        omega
      · have hf : fuel = 0 := by omega
        have hn : n = j + 1 := by omega
        simp [advance, ha, hf, walk_run_zero_fuel, digit]
        rw [hn, pow_succ]
        rw [hn] at hw
        omega

private theorem finish_run (n i x : ℕ) (a : Array ℕ) :
    (p.finish n i x).run a = (digit i, a) := by
  change ((if i = 0 then pure 0 else pure 1) : Txn ℕ).run a = _
  by_cases h : i = 0 <;> simp only [h, if_true, if_false, pure_end, digit]

theorem increment (n i x : ℕ) (a : Array ℕ) (hs : a.size = n) :
    let r := (p.request n i x).run a
    value r.2 n + r.1 * 2^n = value a n + 1 := by
  rw [Traversal.request_run]
  change
    (let r := (walk p.step n x n 1).run a
     let out := (p.finish n r.1 x).run r.2
     value out.2 n + out.1 * 2^n) = value a n + 1
  simp only [finish_run]
  simpa only [Nat.zero_add, pow_zero] using carry n x n 0 a hs (Nat.zero_add n)

derive_machine fast for p.linearSpec

example : run p.request (0, [(0,0), (0,0)]) = [1,1] := by decide

example : run p.request (2, List.replicate 8 (0,0)) = [0,0,0,1,0,0,0,1] := by decide

end Ripple
