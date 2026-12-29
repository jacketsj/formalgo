import MachineKit.Products

/-! A decoder may require room for layout-dependent literals and the
length of the encoded payload. Ordinary readers remain valid loaders. -/

namespace MachineKit.Control
open Formalgo.Lib.IR Layout

class Loader (A : Type) [Layout A] [Formalgo.Code A Nat] where
  read : Nat → Stmt
  formed : ∀ b, (read b).wfCalls []
  factor : Nat
  reserve : Nat
  sound : ∀ {W b : Nat} {x : A} {st : State} {rest : List Nat},
    1 < W → reserve < W → (words x).length < W →
    st.heap.length + count (A := A) < W →
    st.inStream = words x ++ rest → (∀ n ∈ words x, n < W) →
    ∃ out k, Exec [] W (read b) st out k ∧ k ≤ factor * ((words x).length + 1) ∧
      out.inStream = rest ∧ out.outStream = st.outStream ∧
      out.heap = st.heap ++ arrays x ∧ (∀ i < b, out.env i = st.env i) ∧
      Span b (fields x) out.env ∧ (∀ n ∈ fields x, n < W) ∧ Bounded W (arrays x)

namespace Loader
variable {A B : Type} [Layout A] [Layout B] [Formalgo.Code A Nat] [Formalgo.Code B Nat]

/-- Prefer existing readers for types that already have them. -/
instance (priority := low) ofReader [a : Reader A] : Loader A where
  read := a.read
  formed := a.formed
  factor := a.factor
  reserve := 0
  sound hw _ _ := a.sound hw

/-- Products also support decoders that need the extra loader premises. -/
instance (priority := 50) pair [a : Loader A] [b : Loader B] : Loader (A × B) where
  read pos := .seq (a.read pos) (b.read (pos + width (A := A)))
  formed _ := ⟨a.formed _, b.formed _⟩
  factor := a.factor + b.factor
  reserve := max a.reserve b.reserve
  sound := by
    intro W pos x st rest hw hreserve hlen room hin cap
    change (words x.1 ++ words x.2).length < W at hlen
    rw [List.length_append] at hlen
    have ha : a.reserve < W := (le_max_left _ _).trans_lt hreserve
    have hb : b.reserve < W := (le_max_right _ _).trans_lt hreserve
    have hla : (words x.1).length < W := by omega
    have hlb : (words x.2).length < W := by omega
    exact Reader.pairSound room hin cap (a.sound hw ha hla) (b.sound hw hb hlb)

end Loader
end MachineKit.Control
