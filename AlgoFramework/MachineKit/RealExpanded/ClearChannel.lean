import MachineKit.RealExpanded.Layout
import Engine.CodeFragmentUntil

/-!
# Native reset of one natural storage channel

A channel occupies every fourth physical cell. The reset traverses
only the requested prefix, with actual indirect zero stores. One
fixed body consumes a store and pointer advance, plus the loop
comparison. The other channels and the caller's reserve/base
registers stay intact.
-/
namespace MachineKit.RealExpanded.ClearChannel
open Formalgo Engine Engine.NativeReal

/-- Reset the addressed cell and advance the natural pointer by four. -/
def body : Code := (store 16 19).thenDo (binary .add 16 16 18)

def code : Code := CodeFragment.repeatUntil (equal 16 17) body

-- Sketch: The destination is beyond all control cells. Store the
-- zero scalar, then add the exact fixed stride to the cursor.
theorem body_runs (D : Nat) (t : Memory) (hd : t.read 16=(D:ℝ))
    (h4 : t.read 18=4) (hz : t.read 19=0) (hD : 25≤D) :
    ∃ u, body.Runs sem t u 2 ∧ u.read 16=((D+4:Nat):ℝ) ∧
      u.read 17=t.read 17 ∧ u.read 18=4 ∧ u.read 19=0 ∧ u.read D=0 ∧
      PreservesOutside t u (fun a => a<22 ∨ a=D) := by
  have h16 : (16:Nat) ≠ D := by omega
  have h17 : (17:Nat) ≠ D := by omega
  have h18 : (18:Nat) ≠ D := by omega
  have h19 : (19:Nat) ≠ D := by omega
  let v := t.write D 0
  have hv : (store 16 19).Runs sem t v 1 := by simpa only [v,hz] using store_runs t 16 19 D hd
  have he : evalOp .add (v.read 16) (v.read 18) = ((D+4:Nat):ℝ) := by
    simp [v,Tape.write,h16,h18,hd,h4,evalOp,Nat.cast_add]
  let u := v.write 16 ((D+4:Nat):ℝ)
  have hu : (binary .add 16 16 18).Runs sem v u 1 := by
    simpa only [u,he] using binary_runs v .add 16 16 18
  refine ⟨u,hv.thenDo hu,by simp [u,Tape.write],?_,?_,?_,?_,?_⟩
  · simp [u,v,Tape.write,h17]
  · simp [u,v,Tape.write,h18,h4]
  · simp [u,v,Tape.write,h19,hz]
  · simp [u,v,Tape.write,Ne.symm h16]
  · exact ((PreservesOutside.write t D 0).trans (PreservesOutside.write v 16 _)).mono
      (by rintro a (rfl | rfl); exact Or.inr rfl; exact Or.inl (by decide))

-- Sketch: Stop at the exact one-past-end channel address. On a
-- nonempty suffix, reset its head and use the same body for the
-- remaining addresses; the suffix leaves that first address zero.
theorem runs (D n : Nat) (t : Memory) (hd : t.read 16=(D:ℝ))
    (he : t.read 17=((D+4*n:Nat):ℝ)) (h4 : t.read 18=4) (hz : t.read 19=0) (hD : 25≤D) :
    ∃ u, code.Runs sem t u (3*n+1) ∧ u.read 16=((D+4*n:Nat):ℝ) ∧
      u.read 17=t.read 17 ∧ u.read 18=4 ∧ u.read 19=0 ∧
      (∀ j<n, u.read (D+4*j)=0) ∧
      PreservesOutside t u (fun a => a<22 ∨ ∃ j<n, a=D+4*j) := by
  induction n generalizing t D with
  | zero =>
    have ht : sem.exec (equal 16 17) t = (some true,t) := equal_true t _ _ (by rw [hd,he]; simp)
    exact ⟨t,CodeFragment.until_stop ht,by simpa using hd,rfl,h4,hz,
      fun j hj => (Nat.not_lt_zero j hj).elim,fun _ _ => rfl⟩
  | succ n ih =>
    have ht : sem.exec (equal 16 17) t = (some false,t) := by
      apply equal_false
      rw [hd,he]
      exact_mod_cast (show D ≠ D+4*(n+1) by omega)
    obtain ⟨v,hv,hd',he',h4',hz',hzero,hframe⟩ := body_runs D t hd h4 hz hD
    have hend : v.read 17=((D+4+4*n:Nat):ℝ) := by rw [he',he,show D+4*(n+1)=D+4+4*n by omega]
    obtain ⟨u,hu,hcur,hend',h4'',hz'',hvals,hrest⟩ := ih (D+4) v hd' hend h4' hz' (by omega)
    refine ⟨u,?_,?_,hend'.trans he',h4'',hz'',?_,?_⟩
    · simpa only [show 2+(3*n+1)+1=3*(n+1)+1 by omega,code] using CodeFragment.until_step ht hv hu
    · convert hcur using 2 <;> omega
    · intro j hj
      cases j with
      | zero =>
        simpa using (hrest D (by rintro (h | ⟨i,hi,h⟩) <;> omega)).trans hzero
      | succ j => convert hvals j (by omega) using 2 <;> omega
    · intro a ha
      apply (hrest a ?_).trans (hframe a ?_)
      · rintro (h | ⟨j,hj,he⟩)
        · exact ha (.inl h)
        · exact ha (.inr ⟨j+1,by omega,by omega⟩)
      · rintro (h | he)
        · exact ha (.inl h)
        · exact ha (.inr ⟨0,by omega,by simpa using he⟩)

end MachineKit.RealExpanded.ClearChannel
