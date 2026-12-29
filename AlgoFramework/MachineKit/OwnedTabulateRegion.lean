import Engine.OwnedTabulate
import MachineKit.Retain
import MachineKit.RowChanges
import MachineKit.MobileOutput

/-! Live layout invariant for an owned retained row tabulation.
The immutable caller and fixed allocated list are preserved;
only the chosen row is overwritten at each successive index. -/
namespace Engine.OwnedTabulate
open MachineKit.Control Layout

variable {X R : Type} [Inhabited R]
variable (entry : X → ℕ → R)
variable (keep : Algorithm (fun z : X × ℕ => (z,entry z.1 z.2)))
variable [Layout X] [Layout R] [Layout (List R)] [RowForm R]

/-- Local result-size envelope supplied by the independently
compiled owned row calculation. -/
def loopBound (h : OutputBound (fun z : X × ℕ => (z,entry z.1 z.2))) :
    IterationBound (callBody entry keep) where
  cap := (Envelope.linear 1).thenDo h.cap
  inv m k z := SizeOK m z.1.1 ∧ SizeOK (m+k) z.2 ∧ SizeOK (h.cap.eval (m+k) k) z.1.2
  start := by
    intro m z hz
    obtain ⟨h₁,h₂⟩ := SizeOK.pair_iff.mp hz
    obtain ⟨hx,hr⟩ := SizeOK.pair_iff.mp h₁
    exact ⟨hx,by simpa using h₂,hr.widen (by simpa using h.cap.covers m 0)⟩
  step := by
    intro m k z y j hstate hrun
    obtain ⟨rfl,_⟩ := hrun
    obtain ⟨hx,hi,hr⟩ := hstate
    have hinput : SizeOK (m+k) (z.1.1,z.2) := SizeOK.pair_iff.mpr ⟨hx.widen (by omega),hi⟩
    have hentry := ((SizeOK.pair_iff.mp (h.size hinput)).2).widen
      (h.cap.mono (by omega : m+k≤m+(k+1)) (Nat.zero_le (k+1)))
    have hrows := hr.widen (h.cap.mono (by omega : m+k≤m+(k+1)) (by omega : k≤k+1))
    refine ⟨hx,SizeOK.nat_iff.mpr ?_,SizeOK.rowSet hrows hentry⟩
    have hi' := SizeOK.nat_iff.mp hi
    unfold next
    dsimp only
    omega
  fits := by
    intro m k z _ hz
    obtain ⟨hx,hi,hr⟩ := hz
    change SizeOK (h.cap.eval (m+1*k) k) z
    rw [Nat.one_mul]
    have hc := h.cap.covers (m+k) k
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
      ⟨hx.widen (Nat.le_trans (by omega) hc),hr⟩,hi.widen hc⟩

/-- The actual row body retains the original input throughout,
including inside its compiled scalar subcall. -/
def bodyTree {limit : ℕ} (code : Mobile keep.kernel limit) (tr : InvariantProgram keep.kernel) :
    InvariantProgram (body entry keep).kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain code tr (List R))) (.infer _)

def tree (len : X → ℕ) {limit : ℕ} (code : Mobile keep.kernel limit) (tr : InvariantProgram keep.kernel)
    (h : OutputBound (fun z : X × ℕ => (z,entry z.1 z.2))) :
    InvariantProgram (plan entry keep len).kernel :=
  .thenDo (.infer _) (.thenDo (.infer _) (.thenDo
    (.loop _ (loopBound entry keep h)
      (.expand (Countdown.expand (body entry keep) (body_cost entry keep)) (bodyTree entry keep code tr))) (.infer _)))

end Engine.OwnedTabulate
