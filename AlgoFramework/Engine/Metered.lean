import Engine.Traversal
import Engine.AccessContract

namespace Engine.Access
open Formalgo.Lib.IR

structure Metered (f : Request) (count : Count) (code : Stmt) (K floor : ℕ) : Prop where
  plainCode : plain code
  step : ∀ {m w n i x : ℕ} (a : Array ℕ) (s : State),
    floor ≤ m → 1 ≤ m → m < w → n ≤ m → i ≤ m → x ≤ m →
    a.size = n → MachineKit.Fits a m → s.heap = [a] →
    s.env 1 = n → s.env 2 = i → s.env 3 = x →
    ∃ t k, Exec [] w code s t k ∧ k ≤ K * (count n i x a + 1) ∧
      t.env 0 = s.env 0 ∧ t.env 1 = s.env 1 ∧ t.inStream = s.inStream ∧
      t.outStream = s.outStream ++ [((f n i x).run a).1] ∧
      t.heap = [((f n i x).run a).2] ∧ ((f n i x).run a).2.size = n ∧
      MachineKit.Fits ((f n i x).run a).2 m

end Engine.Access
