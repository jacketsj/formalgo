import Engine.NativeRealLocal

/-!
# Indexed dynamic access from a fixed sampler register bank

The sampler's control bank is freely movable before the contiguous
arrays. Dynamic loads and stores take one native instruction once
the address is computed. Their frame identifies the exact write.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler
open Formalgo Engine Engine.NativeReal
open NativeReal.LocalCode NativeReal.RegisterProgram

abbrev State := Bank 16
abbrev Lines := Program 16

/-- The local bank can be placed at any fixed base r. -/
def registers (r : Nat) : Segment := segment r 16

/-- An indirect load using two slots of the physical local bank. -/
def readCell (dst ptr : Fin 16) : Block :=
  fun r => load (r+dst.val) (r+ptr.val)

/-- An indirect store using two slots of the physical local bank. -/
def writeCell (ptr src : Fin 16) : Block :=
  fun r => store (r+ptr.val) (r+src.val)

-- Sketch: The pointer slot contains an exact natural physical address.
-- The native load's single write changes just the designated bank slot.
theorem readCell_runs (r a : Nat) (s : State) (t : Memory)
    (ht : (registers r).Rep s t) (dst ptr : Fin 16) (hp : s ptr=(a:ℝ)) :
    ∃ u, (readCell dst ptr r).Runs sem t u 1 ∧
      (registers r).Rep (Function.update s dst (t.read a)) u ∧
      PreservesOutside t u (registers r).contains := by
  have hptr : t.read (r+ptr.val)=(a:ℝ) := (ht ptr).trans hp
  let u := t.write (r+dst.val) (t.read a)
  refine ⟨u,load_runs t (r+dst.val) (r+ptr.val) a hptr,?_,?_⟩
  · intro j
    change u.read (r+j.val)=Function.update s dst (t.read a) j
    by_cases he : j=dst
    · subst j
      simp [u,Tape.write]
    · have hne : r+j.val≠r+dst.val := by
        intro h
        apply he
        exact Fin.ext (by omega)
      change (if r+j.val=r+dst.val then t.read a else t.read (r+j.val)) = _
      rw [if_neg hne]
      exact (ht j).trans (Function.update_of_ne he (t.read a) s).symm
  · exact (PreservesOutside.write t (r+dst.val) _).mono
      (fun j h => h.symm ▸ (registers r).contains_addr dst)

-- Sketch: The store destination is outside the register segment.
-- Thus the complete bank representation and every other array cell
-- survive this actual indexed write.
theorem writeCell_runs (r a : Nat) (s : State) (t : Memory)
    (ht : (registers r).Rep s t) (ptr src : Fin 16) (hp : s ptr=(a:ℝ))
    (ha : ¬(registers r).contains a) :
    ∃ u, (writeCell ptr src r).Runs sem t u 1 ∧
      (registers r).Rep s u ∧ u.read a=s src ∧
      PreservesOutside t u (fun j => j=a) := by
  have hptr : t.read (r+ptr.val)=(a:ℝ) := (ht ptr).trans hp
  let u := t.write a (t.read (r+src.val))
  have hf := PreservesOutside.write t a (t.read (r+src.val))
  refine ⟨u,store_runs t (r+ptr.val) (r+src.val) a hptr,hf.rep ht ?_,?_,hf⟩
  · intro j hj he
    exact ha (he ▸ hj)
  · simp only [u,Tape.write,if_pos rfl]
    exact ht src

-- Sketch: A bank-only frame excludes every address at or beyond
-- its upper endpoint.
theorem bank_outside (r a : Nat) (h : r+16≤a) : ¬(registers r).contains a := by
  change ¬(r≤a ∧ a<r+16)
  omega

end BlockFlow.Ipm.Nonlinear.Native.Sampler
