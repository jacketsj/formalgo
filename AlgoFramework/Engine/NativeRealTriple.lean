import Engine.NativeRealList
import Engine.NativeRealIndexedStorage

/-! # Return three registers immediately after a length-prefixed input -/
namespace Engine.NativeReal

open Formalgo

namespace Packet

def put (ptr one src : ℕ) :=
  (binary .add ptr ptr one).thenDo (store ptr src)

theorem put_runs (ptr one src i : ℕ) (t : Memory)
    (hp : t.read ptr = i) (ho : t.read one = 1) (hs : src ≠ ptr) :
    ∃ u, (put ptr one src).Runs sem t u 2 ∧ u.read (i+1) = t.read src ∧
      (ptr ≠ i+1 → u.read ptr = ((i+1:ℕ):ℝ)) ∧
      PreservesOutside t u (fun j => j = ptr ∨ j = i+1) := by
  let v := t.write ptr ((i+1:ℕ):ℝ)
  have h₁ : (binary .add ptr ptr one).Runs sem t v 1 := by
    simpa [v,evalOp,hp,ho] using binary_runs t .add ptr ptr one
  have h₂ := store_runs v ptr src (i+1) (by simp [v,Tape.write])
  refine ⟨_,h₁.thenDo h₂,?_,?_,(PreservesOutside.write t ptr _).trans
    (PreservesOutside.write v (i+1) _)⟩
  · simp [v,Tape.write,hs]
  · intro hn
    simp [v,Tape.write,hn]

def writeTriple (r : ℕ) :=
  ((((copy (r+3) 0).thenDo (constant (r+4) 1)).thenDo
    (put (r+3) (r+4) (r+1))).thenDo
    (put (r+3) (r+4) r)).thenDo (put (r+3) (r+4) (r+2))

-- Sketch: Keep the input length at address zero. Start the
-- output pointer there and advance it once before each store.
theorem writeTriple_runs (r n : ℕ) (t : Memory)
    (hn : r+4 ≤ n) (hz : t.read 0 = n) :
    ∃ u, (writeTriple r).Runs sem t u 8 ∧
      coding.decode u = (t.read (r+1),t.read r,t.read (r+2)) := by
  let v := t.write (r+3) (t.read 0)
  let w := v.write (r+4) 1
  have hinit := (copy_runs t (r+3) 0).thenDo (constant_runs v (r+4) 1)
  have h1 : w.read (r+4) = 1 := by simp [w,Tape.write]
  have hp : w.read (r+3) = n := by simp [w,v,Tape.write,hz]
  obtain ⟨x,hx,hx₁,hx₂,hx₃⟩ := put_runs _ _ (r+1) n w hp h1 (by omega)
  obtain ⟨y,hy,hy₁,hy₂,hy₃⟩ := put_runs _ _ r (n+1) x (hx₂ (by omega))
    ((hx₃ _ (by omega)).trans h1) (by omega)
  obtain ⟨u,hu,hu₁,_,hu₃⟩ := put_runs _ _ (r+2) (n+2) y (hy₂ (by omega))
    ((hy₃ _ (by omega)).trans ((hx₃ _ (by omega)).trans h1)) (by omega)
  refine ⟨u,((hinit.thenDo hx).thenDo hy).thenDo hu,?_⟩
  have h0 : u.read 0 = n := by
    rw [hu₃ _ (by omega),hy₃ _ (by omega),hx₃ _ (by omega)]
    simp [w,v,Tape.write,hz]
  rw [result u n h0]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change u.read (n+1) = _
    rw [hu₃ _ (by omega),hy₃ _ (by omega),hx₁]
    simp [w,v,Tape.write]
  · change u.read (n+2) = _
    rw [hu₃ _ (by omega),hy₁,hx₃ _ (by omega)]
    simp [w,v,Tape.write]
  · change u.read (n+3) = _
    rw [hu₁,hy₃ _ (by omega),hx₃ _ (by omega)]
    simp [w,v,Tape.write]

end Packet
end Engine.NativeReal
