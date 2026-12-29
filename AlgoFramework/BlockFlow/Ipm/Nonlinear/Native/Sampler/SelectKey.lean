import BlockFlow.Ipm.Nonlinear.Native.Sampler.SelectRow

/-!
# Translate a compact leaf to its original block index

A successful compact draw returns one plus its local leaf index.
Use the actual key-array base and that offset to read the
original block index, then add the price-axis prefix. The
physical result uses the same zero/one-plus option encoding.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram

/-- Recover the compact leaf position and form its key address. -/
def prepareKey : Lines :=
  [.literal 13 1, .binary 10 .sub 28 13, .binary 10 .add 14 10]

def finishKey : Lines := [.binary 12 .add 12 7, .binary 12 .add 12 13]

def keyLookup (r : Nat) : Engine.NativeReal.Code :=
  ((emit prepareKey r).thenDo (load (r+12) (r+10))).thenDo (emit finishKey r)

-- Sketch: Subtract the option tag, read exactly the corresponding
-- physical key, and add the price-axis prefix and option tag.
-- All writes lie in the sampler workspace.
theorem keyLookup_runs (r base p q : Nat) {n : Nat} (k : Fin n) (key : Fin q)
    (s : Control) (t : Memory)
    (hkeybase : s 14=(base:ℝ)) (hindex : s 28=((k.val+1:Nat):ℝ))
    (hp : s 7=(p:ℝ)) (ht : (workspace r).Rep s t)
    (hB : r+32≤base) (hkey : t.read (base+k.val)=(key.val:ℝ)) :
    ∃ u, (keyLookup r).Runs sem t u 6 ∧ u.read (r+12)=((p+key.val+1:Nat):ℝ) ∧
      PreservesOutside t u (workspace r).contains := by
  obtain ⟨v,hv,hstate,hframe⟩ := emit_runs prepareKey s r t ht
  let A := base+k.val
  have hptr : v.read (r+10)=(A:ℝ) := (hstate (10:Fin 32)).trans (by
    simp +decide [prepareKey,read_step,Step.target,Step.value,evalOp,hkeybase,hindex,A,Nat.cast_add])
  have hcell : v.read A=(key.val:ℝ) := (hframe _ (outside r _ (by unfold A; omega))).trans hkey
  let w := v.write (r+12) (key.val:ℝ)
  have hw : (load (r+12) (r+10)).Runs sem v w 1 := by
    simpa only [w,hcell] using load_runs v (r+12) (r+10) A hptr
  let z := Function.update (run prepareKey s) (12:Fin 32) (key.val:ℝ)
  have hz : (workspace r).Rep z w := by
    intro j
    change w.read (r+j.val)=z j
    by_cases hj : j=(12:Fin 32)
    · subst j
      simp [z,w,Tape.write]
    · have hne : r+j.val≠r+12 := by
        intro he
        exact hj (Fin.ext (by change j.val=12; omega))
      change (if r+j.val=r+12 then (key.val:ℝ) else v.read (r+j.val))=z j
      rw [if_neg hne]
      exact (hstate j).trans (Function.update_of_ne hj _ _).symm
  obtain ⟨u,hu,hout,hrest⟩ := emit_runs finishKey z r w hz
  refine ⟨u,(hv.thenDo hw).thenDo hu,?_,?_⟩
  · exact (hout (12:Fin 32)).trans (by
      simp +decide [z,prepareKey,finishKey,read_step,Step.target,Step.value,
        Function.update_apply,evalOp,hp,Nat.cast_add,add_comm,add_left_comm,add_assoc])
  · intro a ha
    have hne : a≠r+12 := by intro he; apply ha; change r≤a ∧ a<r+32; omega
    exact (hrest a ha).trans (((PreservesOutside.write v (r+12) _) a hne).trans (hframe a ha))

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
