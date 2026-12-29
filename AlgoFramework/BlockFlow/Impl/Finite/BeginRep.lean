import BlockFlow.Gen.ColumnWords
import BlockFlow.Impl.Finite.PackedFailure
import Engine.FixedGridBegin
import Engine.FixedGridFlatTrial

/-!
# The primitive trial boundary

Only sparse length tables, raw weights and coefficients and public
controls cross this boundary. The launch program computes all
auxiliary tables. Draws are supplied as adjacent natural words.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Rbcd.SaddleSystem
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Gen.NaturalSampler
open Engine.Independent Engine.Stochastic

variable {S : SaddleSystem}

noncomputable def primitiveInput (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n D : ℕ) (U s Bmin Bmax : ℝ) : Begin.Input :=
  ((((compactColumns d n).words (height S.q), offsets d n),
     Segments.countEncode (List.ofFn (rowFields d n)), List.ofFn (blockFields a d n)),
    (launchInput a d R k g n D U s Bmin Bmax).2)

-- Sketch: The common depth limit follows from support injectivity.
-- Thus the single setup pass reconstructs the exact launch input.
theorem setup_eq (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    (R : ℝ) (k g n D : ℕ) (U s Bmin Bmax : ℝ) :
    Begin.setup (primitiveInput a d R k g n D U s Bmin Bmax) =
      launchInput a d R k g n D U s Bmin Bmax := by
  simp only [Begin.setup, primitiveInput]
  rw [(compactColumns d n).load_words (columnHeight_le hd)]
  rfl

def drawWords {D : ℕ} (xs : List (Fin D × Fin D)) :=
  packDraws (xs.map fun z => (z.1.val, z.2.val))

def runPrimitive (S : SaddleSystem) (x : Begin.Input) (xs : List ℕ) :=
  let y := Begin.build x
  readState S (flatTrial ((xs, y.1), y.2))

-- Sketch: The flat trial reads the same pair at every index.
theorem runPrimitive_packed (x : Begin.Input) {D : ℕ} (xs : List (Fin D × Fin D)) :
    runPrimitive S x (drawWords xs) = runPacked S (Begin.setup x) xs := by
  simp only [runPrimitive, drawWords, flatTrial_eq, Begin.build, runPacked]

-- Sketch: Rewrite setup, then transfer the existing pathwise coupling.
theorem runPrimitive_eq (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    (R : ℝ) (k g : ℕ) {n D : ℕ} [NeZero D] (hn : 0 < n) {U s : ℝ}
    (hu : 0 < U) (hs : 0 ≤ s) (Bmin Bmax : ℝ) (xs : List (Fin D × Fin D)) :
    runPrimitive S (primitiveInput a d R k g n D U s Bmin Bmax) (drawWords xs) =
      (finiteProcess a d R k g n D U s Bmin Bmax hn).run xs (zeroState S) := by
  rw [runPrimitive_packed, setup_eq a hd]
  exact runPacked_eq a hd R k g hn hu hs Bmin Bmax xs

end BlockFlow.Impl.Finite
