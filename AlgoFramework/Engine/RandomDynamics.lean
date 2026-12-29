import Engine.Duration
import Engine.MethodIteration
import Engine.Draws

/-! The distribution is an assumption of the tail bound. Both a list of
arbitrary draws and greedy selection follow the same mathematical relation. -/
namespace Engine
open Stochastic Independent

namespace Stochastic.Process
variable {Ω S O : Type*} {p : Process Ω S} {read : S → O} {P : S → O → Prop}

def model (p : Process Ω S) (read : S → O) : Dynamics S O where
  step s t := p.stop s = false ∧ ∃ x, p.step s x = t
  returns s o := p.stop s = true ∧ read s = o

theorem path (p : Process Ω S) (read : S → O) (fee : S → S → Nat)
    (xs : List Ω) (s : S) :
    (p.model read).Path fee s (p.run xs s)
      (Sampling.run p (fun a x => fee a (p.step a x)) xs s).2 := by
  induction xs generalizing s with
  | nil => exact .nil _
  | cons x xs ih =>
    cases stop : p.stop s with
    | true => simpa only [run,Sampling.run,stop,if_true] using
        (Dynamics.Path.nil (a := p.model read) (fee := fee) s)
    | false =>
      simp only [run,Sampling.run,stop,Bool.false_eq_true,if_false]
      exact .cons ⟨stop,x,rfl⟩ (ih _)

theorem success (proof : (p.model read).Correct P) (xs : List Ω) (s : S)
    (done : p.stop (p.run xs s) = true) : P s (read (p.run xs s)) :=
  proof (p.path read (fun _ _ => 1) xs s).reach ⟨done,rfl⟩

theorem greedy_reach {T : Type*} (p : Process Ω S) (read : S → O) (view : S → T)
    (V : T → ℚ) (actions : List Ω) (n : Nat) (s : S) :
    (p.model read).Reach s (GreedyPolicy.run p view V actions n s) := by
  induction n generalizing s with
  | zero => exact .refl
  | succ n ih =>
    rw [GreedyPolicy.run]
    split
    · exact .refl
    · rename_i active
      split
      · exact .refl
      · rename_i x _
        exact .head ⟨Bool.eq_false_iff.mpr active,x,rfl⟩ (ih _)

variable [Fintype Ω] {law : Law Ω} {T : Type*}

/-- Any postcondition proved for legal returns has failure probability at
most the probability of exhausting the draw budget before stopping. -/
theorem error_le [∀ s, DecidablePred (P s)] (proof : (p.model read).Correct P)
    (law : Law Ω) (n : Nat) (s : S) :
    law.average n (fun xs => if P s (read (p.run xs s)) then 0 else 1) ≤
    p.failureProbability law n s := by
  apply law.average_mono
  intro xs _
  unfold failure
  by_cases done : p.stop (p.run xs s) = true
  · simp [done,success proof xs s done]
  · simp [done]; split <;> norm_num

theorem random [∀ s, DecidablePred (P s)] (proof : (p.model read).Correct P)
    (cert : Certificate p law T) (n : Nat) (s : S) :
    law.average n (fun xs => if P s (read (p.run xs s)) then 0 else 1) ≤
      cert.potential (cert.project s) * cert.factor ^ n :=
  (error_le proof law n s).trans (cert.failureProbability_le n s)

theorem greedy (proof : (p.model read).Correct P) (cert : Certificate p law T)
    {actions : List Ω} (cover : ∀ x, x ∈ actions) {n : Nat} {s : S}
    (enough : cert.potential (cert.project s) * cert.factor ^ n < 1) :
    P s (read (GreedyPolicy.run p cert.project cert.potential actions n s)) :=
  proof (p.greedy_reach read _ _ _ _ _) ⟨GreedyPolicy.run_correct cert cover enough,rfl⟩

end Stochastic.Process

namespace OpenIteration
variable {Q S O Ω : Type} {R : Q → Type} (a : OpenIteration R S O)

/-- Only active states must supply an implementation. A draw may determine a
whole sequence of adaptive replies within one update. -/
def sample (pick : ∀ s, a.test s ≠ 0 → Ω → {t // (a.next s).Returns t}) : Process Ω S where
  stop s := decide (a.test s = 0)
  step s x := if h : a.test s = 0 then s else (pick s h x).val

theorem sample_refines (pick : ∀ s, a.test s ≠ 0 → Ω → {t // (a.next s).Returns t}) :
    ((a.sample pick).model a.result).Refines a.model where
  step := by
    rintro s _ ⟨h,x,rfl⟩
    have active : a.test s ≠ 0 := of_decide_eq_false h
    exact ⟨active,by simpa only [sample,dif_neg active] using (pick s active x).property⟩
  returns := fun _ _ h => ⟨of_decide_eq_true h.1,h.2⟩

end OpenIteration
end Engine
