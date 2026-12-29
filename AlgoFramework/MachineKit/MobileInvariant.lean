import MachineKit.Mobile
import MachineKit.IterationBound
import MachineKit.Testing

/-! Live-value bounds for mobile implementations of iterative kernels. -/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

/-- Each completed iteration spends at least one guard credit. At cost
`k`, there have been at most `k` increments, each bounded by the drift at
budget `k`. The live invariant is needed only at initial caps above one,
where the drift step is valid. -/
def Drift.toCostInvariant {A : Type} [Layout A] {p : Kernel A A}
    (d : Drift p) : CostInvariant p where
  cap := Envelope.stable.drift d.delta
  inv m k x := 1 < m → d.invariant m x ∧ SizeOK (m + k * d.delta.eval m k) x
  start h := fun _ => ⟨d.start h, by simpa using h⟩
  step := by
    intro m k x y j n hinv hr hn hm
    obtain ⟨held, hsize⟩ := hinv hm
    obtain ⟨hnextSize, hnext⟩ :=
      d.step hm (Nat.le_add_right m _) hsize held hr
    have hk : k ≤ n := by omega
    have hj : j ≤ n := by omega
    have hbudget : k + 1 ≤ n := by omega
    refine ⟨hnext, hnextSize.widen ?_⟩
    calc
      m + k * d.delta.eval m k + d.delta.eval m j
        ≤ m + k * d.delta.eval m n + d.delta.eval m n :=
          Nat.add_le_add
            (Nat.add_le_add_left (Nat.mul_le_mul_left k (d.delta.mono le_rfl hk)) m)
            (d.delta.mono le_rfl hj)
      _ = m + (k + 1) * d.delta.eval m n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      _ ≤ m + n * d.delta.eval m n :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hbudget) m
  fits hm hi := (hi hm).2

namespace Mobile
variable {A : Type} [Layout A] {limit : Nat} {p : Kernel A A}

private def rateAllowance (base d : Nat) : Envelope where
  eval m i := m + base + d * (i + 1)
  mono hm hi := Nat.add_le_add (Nat.add_le_add_right hm base)
    (Nat.mul_le_mul_left d (Nat.add_le_add_right hi 1))
  covers m i := by omega
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    infer_instance

/-- A mobile pass with a linear growth rate gives a drift bound. A
resident witness reserves room for the fixed layout and local limit,
and one additional credit makes the positive-budget rate applicable
even to zero-work invocations. -/
def ofRate (c : Mobile p limit) {d : Nat} (rate : c.range.Rate d) : Drift p :=
  let base := limit + count (A := A) + 2
  { invariant := fun _ _ => True
    delta := rateAllowance base d
    start := fun _ => trivial
    step := by
      intro m n x y i _ _ hsize _ hr
      let N := n + base
      let st : State := ⟨fun j => (fields x).getD j 0, arrays x, [], []⟩
      have hs := hsize.widen (Nat.le_add_right n base)
      have hx : Resident limit N x st := by
        refine ⟨?_, rfl, rfl, rfl, ?_, hs.bounded, hs.fits, ?_⟩
        · dsimp [N, base]
          omega
        · change (arrays x).length < N
          rw [blocks]
          dsimp [N, base]
          omega
        · intro j hj
          change (fields x).getD j 0 = (fields x)[j]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      obtain ⟨out, steps, he, hres, hc⟩ := c.sound hr hx
      have hle : c.range.eval N i ≤ n + (rateAllowance base d).eval m i := by
        calc
          _ ≤ c.range.eval N (i + 1) := c.range.mono le_rfl (Nat.le_add_right _ _)
          _ ≤ N + d * (i + 1) := rate N _ (by omega)
          _ ≤ _ := by dsimp [N, rateAllowance]; omega
      exact ⟨hres.sizeOK.widen hle, trivial⟩ }

/-- Recover the original live cap after a mobile execution has used a
larger temporary cap. The number of live blocks is fixed by the layout,
so the previous resident supplies the required room. -/
theorem recap {n m : Nat} {x y : A} {st mid : State}
    (before : Resident limit n x st) (after : Resident limit m y mid)
    (small : SizeOK n y) : Resident limit n y mid := by
  have hs := before.space
  rw [before.heap, blocks] at hs
  refine ⟨before.room, after.input, after.output, after.heap, ?_, ?_,
    small.fits, after.values⟩
  · rw [after.heap, blocks]
    exact hs
  · rw [after.heap]
    exact small.bounded

end Mobile
end MachineKit.Control
