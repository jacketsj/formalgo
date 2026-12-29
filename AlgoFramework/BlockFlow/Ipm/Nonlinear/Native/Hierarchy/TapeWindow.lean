import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.QuantizedReplay

/-! # Bounded local tape windows

A graph service receives only as many consecutive digits as its
public hierarchy allowance. This avoids copying the full outer tape
at every call. The same finite method consumes the same digits and
returns the same observable result, including padded zero reads,
with its cursor translated back to the outer offset.
-/
namespace BlockFlow.Gen.BinaryReplay
open Engine

/-- Exactly the supplied number of bits, with the original decoder's
zero padding beyond the available tape. -/
def window (xs : List ℕ) (i N : ℕ) : List ℕ :=
  (List.range N).map fun j => (read xs (i+j)).val

-- Sketch: The window is made of bounded bits and has the public length.
theorem window_length (xs : List ℕ) (i N : ℕ) : (window xs i N).length=N := by simp [window]

theorem window_bit (xs : List ℕ) (i N w : ℕ) (h : w∈window xs i N) : w<2 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact (read xs (i+j)).isLt

-- Sketch: Each in-range encoded digit is its own residue modulo two.
theorem read_window (xs : List ℕ) (i N j : ℕ) (hj : j<N) : read (window xs i N) j = read xs (i+j) := by
  unfold read window
  rw [List.getElem?_eq_getElem (by simp; exact hj)]
  simp only [Option.getD_some,List.getElem_map,List.getElem_range]
  apply Fin.ext
  exact Nat.mod_eq_of_lt (read xs (i+j)).isLt

-- Sketch: At a requested digit, both windows select the same legal
-- continuation. Debit one unit from the allowance and translate the
-- next cursor by one. The bound guarantees that an actual digit call
-- never reaches beyond the represented window.
theorem run_window_at {A : Type} (p : Method Ret A) (xs : List ℕ) (i j N k : ℕ)
    (hk : j+k≤N) (h : p.Within (fun _ => 1) k) :
    run xs p (i+j) = ((run (window xs i N) p j).1,i+(run (window xs i N) p j).2) := by
  induction p generalizing j k with
  | done a => rfl
  | call q f ih =>
    have hp : 1≤k := by
      obtain ⟨_,v,hv⟩ := Method.Accounts.exists_result (R:=Ret) (fun _ => ⟨0⟩) (h (read xs (i+j)))
      change 1+v≤k at hv
      omega
    have hj : j<N := by omega
    have he := read_window xs i N j hj
    have hh : (f (read xs (i+j))).Within (fun _ => 1) (k-1) := Method.Accounts.weaken (h (read xs (i+j))) (fun _ t ht => by change 1+t≤k at ht; omega)
    rw [run,run,he,show i+j+1=i+(j+1) by omega]
    exact ih (read xs (i+j)) (j+1) (k-1) (by omega) hh

-- Sketch: Start the local tape at zero and translate just its
-- reached cursor, using exactly the advertised number of digits.
theorem run_window {A : Type} (p : Method Ret A) (xs : List ℕ) (i N : ℕ)
    (h : p.Within (fun _ => 1) N) :
    run xs p i = ((run (window xs i N) p 0).1,i+(run (window xs i N) p 0).2) := by
  simpa only [Nat.zero_add,Nat.add_zero] using run_window_at p xs i 0 N N (by omega) h

end BlockFlow.Gen.BinaryReplay
