import Engine.Access
import Engine.Lift
import MachineKit.Stream

namespace Engine.Access
open Formalgo Formalgo.Lib.IR
open MachineKit (Fits)

structure Implements (f : Request) (code : Stmt) (K floor : ℕ) : Prop where
  plainCode : plain code
  step : ∀ {m w n i x : ℕ} (a : Array ℕ) (s : State),
    floor ≤ m → 1 ≤ m → m < w → n ≤ m → i ≤ m → x ≤ m →
    a.size = n → Fits a m → s.heap = [a] →
    s.env 1 = n → s.env 2 = i → s.env 3 = x →
    ∃ t k, Exec [] w code s t k ∧ k ≤ K ∧
      (∀ j, j < 4 → t.env j = s.env j) ∧ t.inStream = s.inStream ∧
      t.outStream = s.outStream ++ [((f n i x).run a).1] ∧
      t.heap = [((f n i x).run a).2] ∧ ((f n i x).run a).2.size = n ∧
      Fits ((f n i x).run a).2 m

end Engine.Access
