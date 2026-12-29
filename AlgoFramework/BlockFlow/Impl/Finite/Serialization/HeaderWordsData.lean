import BlockFlow.Impl.Finite.Serialization.Header
import BlockFlow.Impl.Finite.Serialization.ControlsWords
import Engine.Library.CeilLogAlgorithm
import BlockFlow.Ipm.Driver.BlockGridMetric

/-! Finite header serialization. Only fields used by initialization,
sampling, local equations and the residual test are projected from the
settings record. The supplied dyadic cap is a finite word; on admissible
inputs all four requested powers fit it. -/

namespace BlockFlow.Impl.Finite.Serialization.HeaderWords
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Impl.Settings BlockFlow.Gen.NaturalSampler

abbrev FractionParts := NatFraction.Parts
abbrev Geometry := Nat × Nat × Nat × ControlsWords.Geometry
abbrev Counts := Nat × Nat × Nat × Nat
-- n, ell, k, g, cap
abbrev Config := Nat × Nat × Nat × Nat × Nat
-- mu, h, eta
abbrev Fractions := FractionParts × FractionParts × FractionParts
abbrev Scalars := Config × Fractions × Geometry × Counts
abbrev Input := Scalars × Payload

def pack (cap ell k g n : Nat) (z : SettingsData) : Scalars :=
  ((n, ell, k, g, cap), (z.param.mu.words, z.param.h.words, z.param.eta.words),
    (z.geom.N, z.geom.p, z.geom.q, z.geom.U, z.geom.mass, z.geom.lo.words, z.geom.hi.words),
    (z.trial.bits, z.trial.up, z.trial.down, z.trial.K))

def cap (x : Scalars) : Nat := x.1.2.2.2.2
def grid (x : Scalars) : Nat := x.1.1
def ell (x : Scalars) : Nat := x.1.2.1
def k (x : Scalars) : Nat := x.1.2.2.1
def g (x : Scalars) : Nat := x.1.2.2.2.1

def bits (x : Scalars) : Nat := x.2.2.2.1
def up (x : Scalars) : Nat := x.2.2.2.2.1
def down (x : Scalars) : Nat := x.2.2.2.2.2.1
def trials (x : Scalars) : Nat := x.2.2.2.2.2.2

def N (x : Scalars) : Nat := x.2.2.1.1
def prices (x : Scalars) : Nat := x.2.2.1.2.1
def blocks (x : Scalars) : Nat := x.2.2.1.2.2.1
def geom (x : Scalars) : ControlsWords.Geometry := x.2.2.1.2.2.2

def muQuery (x : Scalars) : NatFraction.ScaleInput := (grid x, x.2.1.1)
def stepQuery (x : Scalars) : NatFraction.ScaleInput := (grid x, x.2.1.2.1)

def pcQuery (x : Scalars) : Nat × Nat := ((4 * k x + 102) * ell x, cap x)
def ncQuery (x : Scalars) : Nat × Nat := ((g x + 4 * k x + 101) * ell x, cap x)
def rootQuery (x : Scalars) : Nat × Nat := ((4 * k x + 99) * ell x, cap x)
def DQuery (x : Scalars) : Nat × Nat := (bits x, cap x)

def adequacy (x : Scalars) : Prop :=
  2 ^ (pcQuery x).1 ≤ cap x ∧ 2 ^ (ncQuery x).1 ≤ cap x ∧
    2 ^ (rootQuery x).1 ≤ cap x ∧ 2 ^ bits x ≤ cap x

def powerQuery (x : Nat × Nat) : Nat := cappedPower x.1 x.2

def floorQuery (x : NatFraction.ScaleInput) : Nat := NatFraction.scaleFloor x.1 x.2

def localParams (x : Scalars) : Params :=
  (grid x, (floorQuery (muQuery x), 0), powerQuery (pcQuery x), powerQuery (ncQuery x),
    (floorQuery (stepQuery x), 0), powerQuery (rootQuery x), up x, down x,
    (58 * k x + 2058) * ell x)

def topCount (x : Scalars) : Nat := prices x + blocks x + prices x
def alphabet (x : Scalars) : Nat := powerQuery (DQuery x)

def acceptanceInput (x : Scalars) : ControlsWords.Input :=
  (grid x, geom x, x.2.1.2.1, x.2.1.2.2)

def cutoff (x : Scalars) : Nat := grid x * (260 * (geom x).1)
def rate (x : Scalars) : Nat := 200 * (800 + 300 * (geom x).2.1) * (geom x).1

def launchControls (x : Scalars) : Launch.Controls :=
  (localParams x, (prices x, blocks x, (treeDimensions (topCount x)).1,
    (treeDimensions (topCount x)).2),
    (grid x * grid x * rate x, alphabet x, Nat.clog 2 (blocks x)), cutoff x, N x)

abbrev Setup := Launch.Controls × Nat × Nat × Nat × Residual.CheckControls

def setup (x : Scalars) : Setup :=
  (launchControls x, trials x * 2, bits x, alphabet x, ControlsWords.build (acceptanceInput x))

def build (x : Input) : Retry.Header :=
  let s := setup x.1
  ((x.2, s.1), s.2)

theorem localParams_pack (cap ell k g n : Nat) (z : SettingsData)
    (h : adequacy (pack cap ell k g n z)) :
    localParams (pack cap ell k g n z) = params ell k g n z := by
  rcases h with ⟨hp, hn, hr, _⟩
  let x := pack cap ell k g n z
  have hpc : cappedPower (pcQuery x).1 (pcQuery x).2 = 2 ^ (pcQuery x).1 :=
    cappedPower_of_le hp
  have hnc : cappedPower (ncQuery x).1 (ncQuery x).2 = 2 ^ (ncQuery x).1 :=
    cappedPower_of_le hn
  have hroot : cappedPower (rootQuery x).1 (rootQuery x).2 = 2 ^ (rootQuery x).1 :=
    cappedPower_of_le hr
  change localParams x = _
  simp only [localParams, powerQuery, power, params, hpc, hnc, hroot]
  rfl

theorem setup_pack (cap ell k g n : Nat) (z : SettingsData)
    (h : adequacy (pack cap ell k g n z)) (rows : Payload) :
    build (pack cap ell k g n z, rows) = header ell k g n z rows := by
  have ha := cappedPower_of_le h.2.2.2
  have hctrl := ControlsWords.build_pack n z.geom z.param
  change ControlsWords.build (acceptanceInput (pack cap ell k g n z)) = _ at hctrl
  simp only [build, setup, launchControls, launch, header, localParams_pack _ _ _ _ _ _ h,
    alphabet, powerQuery, DQuery, ha, hctrl]
  rfl

open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
variable {S : SaddleSystem} {b : Nat} {c : AttemptSpec S (2 ^ b)} {z : SettingsData}

/-- Public block metric covers every arithmetic cap. The sampling
alphabet is another explicit finite word, so its maximum with that
metric supplies the single adequacy witness. -/
theorem adequate_public (h : Matches c z) :
    adequacy (pack (max (blockMetricCap c.R c.k c.g) (2 ^ b))
      (scaleBits c.R) c.k c.g c.n z) := by
  have hp {j : Nat} (hj : j ≤ 2 * c.g + 12 * c.k + 304) :
      2 ^ (j * scaleBits c.R) ≤ max (blockMetricCap c.R c.k c.g) (2 ^ b) := by
    apply le_trans _ (le_max_left _ _)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hj)
  refine ⟨hp (j := 4 * c.k + 102) (by omega), hp (j := c.g + 4 * c.k + 101) (by omega),
    hp (j := 4 * c.k + 99) (by omega), ?_⟩
  change 2 ^ z.trial.bits ≤ _
  rw [h.digits]
  exact le_max_right _ _

theorem build_attemptHeader (h : Matches c z) {rows : Payload}
    (hr : rows = c.header.1.1) :
    build (pack (max (blockMetricCap c.R c.k c.g) (2 ^ b))
      (scaleBits c.R) c.k c.g c.n z, rows) = c.header := by
  rw [setup_pack _ _ _ _ _ _ (adequate_public h)]
  exact h.header_eq hr

end BlockFlow.Impl.Finite.Serialization.HeaderWords
