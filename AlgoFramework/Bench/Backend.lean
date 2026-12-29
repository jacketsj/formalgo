import Engine.Publish

/-! A compiler plugin for source execution proofs. This example swaps
the two words of a record in the stream. LLM-generated, unreviewed. -/

namespace RecordTrial
open Formalgo Formalgo.Lib.IR Engine

def swapper := block
  (.seq (.seq (.readIn 0) (.readIn 1))
    (.seq (.writeOut (.var 1)) (.writeOut (.var 0)))) (by decide)

def swapped : IOSpec (ℕ × ℕ) (ℕ × ℕ) := ⟨fun p y => y = p.swap⟩

theorem correct : swapper.Solves swapped (fun _ => 4) := by
  apply fixed Prod.swap 3
  rintro ⟨x,y⟩ w hw h
  change ∀ i ∈ [x,y], i < w at h
  simp at h
  change execute swapper.code w 3 [x,y] = some ([y,x], 4) ∧ _
  simp [execute, swapper, block, program, replay, h, evalExpr, Env.set, swapped]

derive_machine fast from correct
#machine_check fast
end RecordTrial
