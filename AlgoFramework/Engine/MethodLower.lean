import Engine.Iteration
import Engine.Provider
import Engine.MethodIteration

namespace Engine
namespace Iteration
variable {S O : Type} {a : Iteration S O}

def model (a : Iteration S O) : Dynamics S O where
  step s t := a.test s ≠ 0 ∧ a.next s = t
  returns s o := a.test s = 0 ∧ a.result s = o

private theorem terminates {s : S} {n : Nat}
    (bound : ∀ ⦃t k⦄, a.model.Steps s t k → k ≤ n) :
    ∃ t k, a.Stops s t k ∧ k ≤ n ∧ a.model.Reach s t ∧ a.test t = 0 := by
  induction n generalizing s with
  | zero =>
    by_cases stop : a.test s = 0
    · exact ⟨s,0,.done stop,le_rfl,.refl,stop⟩
    · have := bound (.cons ⟨stop,rfl⟩ (.nil _))
      exact absurd this (by decide)
  | succ n ih =>
    by_cases stop : a.test s = 0
    · exact ⟨s,0,.done stop,Nat.zero_le _,.refl,stop⟩
    · have move : a.model.step s (a.next s) := ⟨stop,rfl⟩
      obtain ⟨t,k,h,le,p,ht⟩ := ih (s := a.next s) (by
        intro u j q
        have h := bound (.cons move q)
        change 1 + j ≤ n + 1 at h
        omega)
      exact ⟨t,k+1,.step stop h,Nat.succ_le_succ le,.head move p,ht⟩

theorem solved {goal : S → O → Prop} {budget : S → Nat}
    (proof : a.model.Correct goal) (time : a.model.Duration budget) :
    a.Solves ⟨goal⟩ budget := by
  intro s
  obtain ⟨t,k,h,le,p,ht⟩ := terminates (a := a) (s := s) (n := budget s) (fun _ _ p => time p)
  exact ⟨t,k,h,le,proof p ⟨ht,rfl⟩⟩

end Iteration

namespace OpenIteration
variable {Q S O D : Type} {R : Q → Type} {a : OpenIteration R S O}
    {goal : S → O → Prop} {budget : S → Nat}

/-- Each transition executes its method with a fresh provider setup. -/
def close (a : OpenIteration R S O) (d : Provider R D) : Iteration S O where
  test := a.test
  next x := (d.execute (a.next x)).value
  result := a.result

theorem close_refines (a : OpenIteration R S O) (d : Provider R D) :
    (a.close d).model.Refines a.model where
  step := by
    rintro x _ ⟨active,rfl⟩
    exact ⟨active,d.correct ((Method.ensures_iff (a.next x) _).mpr (fun _ h => h))⟩
  returns := fun _ _ h => h

/-- A performance proof can use the particular implementation selected here. -/
theorem specialize (proof : a.model.Correct goal) (d : Provider R D)
    (time : (a.close d).model.Duration budget) :
    (a.close d).Solves ⟨goal⟩ budget :=
  Iteration.solved (proof.refine (a.close_refines d)) time

theorem Solves.close (h : a.Solves goal budget) (d : Provider R D) :
    (a.close d).Solves ⟨goal⟩ budget :=
  specialize h.correct d (h.duration.refine (a.close_refines d))

end OpenIteration
end Engine
