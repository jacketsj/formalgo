import BlockFlow.Impl.Finite.KernelSolver

/-!
# Initialization and final scan of a sparse attempt

Bound the lengths read by the executable loader using the represented
column incidence count. Bound the final scan by the stored block rows.
The common factor W pays for local depths, bit widths and row support.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo
open BlockFlow.Ipm.Driver Engine Engine.FixedGrid Engine.FixedGrid.Storage
open Engine.FixedGrid.Residual BlockFlow.Gen.NaturalSampler

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))

structure LocalBounds (W : ℕ) : Prop where
  pos : 1 ≤ W
  support : c.s ≤ W
  arithmetic : c.arithmeticBits ≤ W
  draw : b ≤ W
  column : height S.q ≤ W
  top : height (S.p + S.q + S.p) ≤ W
  depth : scalarGridDepth c.R c.k ≤ W

-- Sketch: Summing represented column lengths counts exactly the
-- weights supplied in the flattened payload, including empty rows.
theorem payload_le (h : c.Sized) :
    c.header.1.1.1.1.2.2.2.length ≤ S.N * c.s := by
  change (compactColumns c.d c.n).rows.flatten.length ≤ _
  rw [List.length_flatten, Columns.lengths, List.sum_ofFn]
  exact (represented_scan_bound h.rep (c.rows h)).2

private theorem setup_arith (N p q W : ℕ) (hw : 1 ≤ W) :
    p * (1 + (2 * W + 4) + 5) + 57 * p + 34 +
        (4 * (N * W) + N * W * (2 * (W + 1) + 33)) +
      (9 * p + 8 * p + 8 * q + 27 + 1 +
        (N + 3 * p + 2 * (2 * (p + q + p) + 1) +
          (p + q + p) * (2 * (W + 1) + 13) + 17)) ≤
      200 * (N + p + q + 1) * W ^ 2 := by
  cases W with
  | zero => omega
  | succ w => ring_nf; omega

-- Sketch: The padded sampler uses at most twice its leaf count
-- plus one cell. Charge the forest by its actual flattened length.
theorem setup_le (h : c.Sized) {W : ℕ} (hw : c.LocalBounds W) :
    Begin.work c.header.1 ≤ 200 * (S.N + S.p + S.q + 1) * W ^ 2 := by
  have hl := (c.payload_le h).trans (Nat.mul_le_mul_left _ hw.support)
  change (compactColumns c.d c.n).rows.flatten.length ≤ S.N * W at hl
  apply le_trans _ (setup_arith S.N S.p S.q W hw.pos)
  simp only [Begin.work, LoadColumns.work, header, primitiveInput, Columns.words, offsets,
    Segments.countEncode, launchInput, shapeFor, List.length_map, List.length_ofFn]
  have ha := hw.top
  have hb := hw.column
  have hc := padded_le (S.p + S.q + S.p)
  gcongr

private theorem stored_le (t : Static) (s : ℕ) (hs : ∀ i, rowCount t i ≤ s) :
    storedSupport t ≤ t.1.length * s := by
  have aux (xs : List ℕ) : (xs.map (rowCount t)).sum ≤ xs.length * s := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      rw [Nat.add_comm _ s]
      exact Nat.add_le_add (hs i) ih
  simpa [storedSupport] using aux (List.range t.1.length)

-- Sketch: The accepted and rejected paths both pay for the full
-- scan. Every block has at most W stored entries.
theorem scan_le (h : c.Sized) {W : ℕ} (hw : c.LocalBounds W) :
    scanBound (Begin.build c.header.1).1.1 c.arithmeticBits ≤
      60 * (S.p + S.q + 1) * W := by
  have hr : StaticRep c.a c.d c.n (Begin.build c.header.1).1.1 := by
    simp only [header, Begin.build, setup_eq c.a h.rep]
    exact (prepared_rep c.a h.rep c.n).1
  have hv := stored_le _ W (fun i => (c.row_bound h i).trans hw.support)
  rw [hr.blocks] at hv
  unfold scanBound
  rw [hr.blocks, hr.columns]
  refine le_trans (b := 2 * (S.q * W) + S.p * (4 * W + 24) + S.q * (4 * W + 40) + 9) ?_ ?_
  · have := hw.arithmetic
    gcongr
  · have := hw.pos
    cases W with
    | zero => omega
    | succ w => ring_nf; omega

end BlockFlow.Impl.Finite.AttemptSpec
