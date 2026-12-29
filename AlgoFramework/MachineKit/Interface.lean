import MachineKit.Source
import Formalgo.Lib.IR.Specification
import Formalgo.Lib.IR.Sugar

/-!
# Local code and range contract

LLM-generated; not checked by a human.
-/

namespace MachineKit
open Formalgo Formalgo.Lib.IR

/-- A local implementation writes only slot 6. The increment bound is independent
of the old value. It permits a linear envelope over the entire stream. -/
structure Implements (f : Update) (code : Stmt) (K m B W : ℕ) : Prop where
  step : ∀ (st : State) (i x old : ℕ),
    st.env 2 = i → st.env 3 = x → st.env 4 = old →
    i ≤ m → x ≤ m → old + B < W →
    f i x old ≤ old + B ∧
      ∃ k, Exec [] W code st {st with env := st.env.set 6 (f i x old)} k ∧ k ≤ K

def Fits (a : Array ℕ) (b : ℕ) : Prop := ∀ i (hi : i < a.size), a[i] ≤ b

end MachineKit
