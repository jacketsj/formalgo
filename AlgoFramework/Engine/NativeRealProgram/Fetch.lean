import Engine.NativeRealProgram.Basic
import Mathlib.Tactic.FinCases

/-! Four indirect loads read a packed instruction, advancing the stream
cursor after each load. The source stream can share memory with the
rest of the caller, subject to disjointness from the reserved cells.
-/
namespace Engine.NativeReal.RegisterProgram
open Formalgo

def reserved (r a : Nat) : Prop := r ≤ a ∧ a < r + 11

def FetchWrites (r a : Nat) : Prop := a = r ∨ (r + 3 ≤ a ∧ a < r + 7)

def fetch (r dest : Nat) : Code :=
  (load dest r).thenDo (binary .add r r (r+2))

/-- The cursor and constant one survive the load into a record cell.
The loaded value comes from the original tape before either write. -/
theorem fetch_runs (r dest p : Nat) (t : Memory)
    (hc : t.read r = (p : ℝ)) (h1 : t.read (r+2) = 1)
    (hd : r+3 ≤ dest) :
    (fetch r dest).Runs sem t
      ((t.write dest (t.read p)).write r ((p+1 : Nat) : ℝ)) 2 := by
  let u := t.write dest (t.read p)
  have hrun := load_runs t dest r p hc
  have he : evalOp .add (u.read r) (u.read (r+2)) = ((p+1 : Nat) : ℝ) := by
    simp [u, Tape.write, hc, h1, evalOp, Nat.cast_add, show r ≠ dest by omega,
      show r+2 ≠ dest by omega]
  exact hrun.thenDo (by simpa only [he] using binary_runs u .add r r (r+2))

def fetchRow (r : Nat) : Code :=
  (((fetch r (r+3)).thenDo (fetch r (r+4))).thenDo
    (fetch r (r+5))).thenDo (fetch r (r+6))

-- Sketch: The four source addresses are outside all fetch writes.
-- Each load therefore sees the original record independently.
theorem fetchRow_runs (r p : Nat) (t : Memory) (row : Fin 4 → ℝ)
    (hc : t.read r = (p : ℝ)) (h1 : t.read (r+2) = 1)
    (hs : ∀ j : Fin 4, t.read (p+j.val) = row j)
    (hd : ∀ j < 4, ¬ reserved r (p+j)) :
    ∃ u, (fetchRow r).Runs sem t u 8 ∧
      u.read r = ((p+4 : Nat) : ℝ) ∧
      (∀ j : Fin 4, u.read (r+3+j.val) = row j) ∧
      PreservesOutside t u (FetchWrites r) := by
  have hn : ∀ j < 4, ∀ k < 11, p+j ≠ r+k := by
    intro j hj k hk h
    apply hd j hj
    unfold reserved
    omega
  let t1 := (t.write (r+3) (t.read p)).write r ((p+1:Nat):ℝ)
  let t2 := (t1.write (r+4) (t1.read (p+1))).write r ((p+2:Nat):ℝ)
  let t3 := (t2.write (r+5) (t2.read (p+2))).write r ((p+3:Nat):ℝ)
  let t4 := (t3.write (r+6) (t3.read (p+3))).write r ((p+4:Nat):ℝ)
  have hrun1 : (fetch r (r+3)).Runs sem t t1 2 :=
    fetch_runs r _ p t hc h1 (by omega)
  have hrun2 : (fetch r (r+4)).Runs sem t1 t2 2 := by
    apply fetch_runs r _ (p+1) t1
    · simp [t1,Tape.write]
    · simp (disch := omega) [t1,Tape.write,h1]
    · omega
  have hrun3 : (fetch r (r+5)).Runs sem t2 t3 2 := by
    apply fetch_runs r _ (p+2) t2
    · simp [t2,Tape.write]
    · simp (disch := omega) [t2,t1,Tape.write,h1]
    · omega
  have hrun4 : (fetch r (r+6)).Runs sem t3 t4 2 := by
    apply fetch_runs r _ (p+3) t3
    · simp [t3,Tape.write]
    · simp (disch := omega) [t3,t2,t1,Tape.write,h1]
    · omega
  refine ⟨t4, ((hrun1.thenDo hrun2).thenDo hrun3).thenDo hrun4,
    by simp [t4,Tape.write], ?_, ?_⟩
  · have hnr : ∀ j < 4, p+j ≠ r := by
      intro j hj
      simpa only [Nat.add_zero] using hn j hj 0 (by decide)
    have hsrc1 : t1.read (p+1) = t.read (p+1) := by
      simp only [t1,Tape.write,if_neg (hnr 1 (by decide)),if_neg (hn 1 (by decide) 3 (by decide))]
    have hsrc2 : t2.read (p+2) = t.read (p+2) := by
      simp only [t2,t1,Tape.write,if_neg (hnr 2 (by decide)),if_neg (hn 2 (by decide) 3 (by decide)),
        if_neg (hn 2 (by decide) 4 (by decide))]
    have hsrc3 : t3.read (p+3) = t.read (p+3) := by
      simp only [t3,t2,t1,Tape.write,if_neg (hnr 3 (by decide)),if_neg (hn 3 (by decide) 3 (by decide)),
        if_neg (hn 3 (by decide) 4 (by decide)),if_neg (hn 3 (by decide) 5 (by decide))]
    have hv0 : t4.read (r+3) = row 0 := by
      calc
        _ = t.read p := by simp [t4,t3,t2,t1,Tape.write]
        _ = row 0 := hs 0
    have hv1 : t4.read (r+4) = row 1 := by
      calc
        _ = t1.read (p+1) := by simp [t4,t3,t2,Tape.write]
        _ = t.read (p+1) := hsrc1
        _ = row 1 := hs 1
    have hv2 : t4.read (r+5) = row 2 := by
      calc
        _ = t2.read (p+2) := by simp [t4,t3,Tape.write]
        _ = t.read (p+2) := hsrc2
        _ = row 2 := hs 2
    have hv3 : t4.read (r+6) = row 3 := by
      calc
        _ = t3.read (p+3) := by simp [t4,Tape.write]
        _ = t.read (p+3) := hsrc3
        _ = row 3 := hs 3
    intro j
    fin_cases j
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
  · intro a ha
    have h : a ≠ r ∧ a ≠ r+3 ∧ a ≠ r+4 ∧ a ≠ r+5 ∧ a ≠ r+6 := by
      unfold FetchWrites at ha
      omega
    simp [t4,t3,t2,t1,Tape.write,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

theorem fetchWrites_reserved {r a : Nat} (h : FetchWrites r a) : reserved r a := by
  unfold FetchWrites at h
  unfold reserved
  omega

end Engine.NativeReal.RegisterProgram
