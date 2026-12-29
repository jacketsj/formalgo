import BlockFlow.MaxFlow.Public.Allowance
import MachineKit.WordOutputTime

/-! # One trial on the standard directed graph and random bit list

The exceptional set is the rejection event of the actual installed
program. A tape outside that set must return a certified optimum.
No tape permits an incorrect accepted result.
-/
namespace BlockFlow.MaxFlow.Public.Setup
open Formalgo Formalgo.Algorithms.MaxFlow
open WordFlow

variable (s : Setup) (A b : ℕ)

def bad (x : Trial (digits A b)) : Prop :=
  let P := instanceOf x.graph
  Return.result P (s.result P (List.ofFn x.bits)) = none

theorem rare (h : s.Covers A b) (G : Network) :
    failureProbability (s.bad A b) G ≤ 1 / ((G.m : ℚ)+1)^s.a := by
  let P := instanceOf G
  rw [count_bad _ G (fun xs => Return.result P (s.result P xs) = none) (fun _ => Iff.rfl)]
  exact s.failure_full A b h P

-- Sketch: The public decoding reads a clipped copy of the precise
-- output of the original verifier. Clipping preserves its verdict.
theorem correct (h : s.Covers A b) (x : Trial (digits A b)) :
    (maximumFlow (digits A b) (s.bad A b)).valid x (s.run x.data) := by
  let P := instanceOf x.graph
  let xs := List.ofFn x.bits
  let z := flow (Installed.call (request (s.packet P xs)))
  have he : Return.result P (Read.clipped (limit P) (s.result P xs)) =
      Return.result P (s.result P xs) := clip_result P z
  have hl : xs.length = length A b P := List.length_ofFn
  rw [code,s.run_full A b h P xs hl]
  refine valid _ _ _ (clip_shape P _ (s.shape P xs)) ?_ ?_
  · intro o ho
    rw [he] at ho
    exact WordFlow.sound P Installed.call s.a (2^s.W P) xs o ho
  · intro hn
    exact he.symm.trans hn

-- Sketch: The public trial type uses precisely the standard pair
-- and list encoding of the machine input, so the same code runs
-- with the identical word selector and the identical tape cursor.
theorem solves (h : s.Covers A b) :
    ∃ C d : ℕ, (∀ G, (digits A b) G ≤ G.time C d) ∧
      (tdWordRAM MachineKit.Portable.wordArithmetic).SolvableWithin
        (maximumFlow (digits A b) (s.bad A b)) (fun x => x.graph.time C d) := by
  obtain ⟨H,pc,inst,width,prog,scale,hs,ht⟩ := s.compiled
  obtain ⟨C,d,hb⟩ := s.bound_full A b h H
  let machine := tdWordRAM MachineKit.Portable.wordArithmetic
  let m : TDAlgorithm Check.Instruction pc (Check.Graph × List ℕ) Output :=
    ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩
  let m' : TDAlgorithm Check.Instruction pc (Trial (digits A b)) Output :=
    ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩
  refine ⟨C,d,fun G => (hb (instanceOf G)).1,pc,inst,width,prog,scale,?_,?_⟩
  · intro x
    obtain ⟨y,hy,he⟩ := hs x.data
    change y = s.run x.data at he
    subst y
    exact ⟨_,hy,s.correct A b h x⟩
  · intro x
    obtain ⟨st,hst⟩ := ht x.data
    have he := (hb (instanceOf x.graph)).2 (List.ofFn x.bits) List.length_ofFn
    exact ⟨st,m'.status_halted_mono machine hst he⟩

end BlockFlow.MaxFlow.Public.Setup
