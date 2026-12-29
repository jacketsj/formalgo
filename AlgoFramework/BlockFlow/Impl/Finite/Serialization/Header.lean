import BlockFlow.Impl.Finite.Serialization.Controls
import BlockFlow.Impl.Finite.Retry

/-!
# Representation of the numerical controls

Separate the sparse payload from the settings. The latter determine
all loop lengths, root search caps and scalar parameters. No trial
state or heap fields occur in this relation.
-/

namespace BlockFlow.Impl.Finite.Serialization

open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Ipm.Driver BlockFlow.Impl.Settings
open BlockFlow.Gen.NaturalSampler Engine.FixedGrid Engine.FixedGrid.Storage

abbrev Payload := (LoadColumns.Input × List Parts) × Prepare.Rows

variable {S : SaddleSystem} {b : ℕ}

structure Matches (c : AttemptSpec S (2 ^ b)) (z : SettingsData) : Prop where
  mu : z.param.mu.model = S.mu
  step : z.param.h.model = c.a.h
  target : z.param.eta.model = c.η
  primary : z.geom.N = S.N
  prices : z.geom.p = S.p
  blocks : z.geom.q = S.q
  upper : (z.geom.U : ℝ) = c.U
  support : z.geom.mass = c.s
  low : z.geom.lo.model = c.Bmin
  high : z.geom.hi.model = c.Bmax
  up : z.trial.up = ScalarData.upCap (Budget.cutoff c.U)
  down : z.trial.down = ScalarData.downCap (Budget.cutoff c.U) c.U
    (Budget.rate c.U c.s) c.Bmin c.Bmax
  digits : z.trial.bits = b
  iterations : z.trial.K = c.K

def power (ell k : ℕ) := 2 ^ (k * ell)

def fixed (n : ℕ) (x : Fraction) : Parts := (gridFloor n x, 0)

theorem fixed_eq (n : ℕ) (x : Fraction) :
    fixed n x = truncateReal n x.model := by
  rw [fixed, gridFloor_model, truncateReal, if_pos x.model_nonneg, abs_of_nonneg x.model_nonneg]

def params (ell k g n : ℕ) (z : SettingsData) : Params :=
  (n, fixed n z.param.mu, power ell (4 * k + 102), power ell (g + 4 * k + 101),
    fixed n z.param.h, power ell (4 * k + 99), z.trial.up, z.trial.down,
    (58 * k + 2058) * ell)

def launch (ell k g n : ℕ) (z : SettingsData) : Launch.Controls :=
  let d := z.geom
  let t := d.p + d.q + d.p
  (params ell k g n z, (d.p, d.q, height t, paddedCount t),
    (n * n * d.rate, 2 ^ z.trial.bits, height d.q), n * d.cutoff, d.N)

def header (ell k g n : ℕ) (z : SettingsData) (rows : Payload) : Retry.Header :=
  ((rows, launch ell k g n z), z.trial.K * 2, z.trial.bits,
    2 ^ z.trial.bits, controls n z.geom z.param)

variable {c : AttemptSpec S (2 ^ b)} {z : SettingsData}

-- Sketch: The two scalar fields are nonnegative. Power controls
-- depend only on the integer scale and exponent.
theorem Matches.params_eq (h : Matches c z) :
    params (scaleBits c.R) c.k c.g c.n z =
      parameters c.a c.R c.k c.g c.n c.U c.s c.Bmin c.Bmax := by
  rw [params, fixed_eq, fixed_eq, h.mu, h.step, h.up, h.down]
  rfl

theorem Matches.controls_eq (h : Matches c z) :
    controls c.n z.geom z.param = acceptanceControls c.n c.U c.θ c.η c.τ := by
  rw [Serialization.controls_eq c.a z.geom z.param h.step, h.target, h.upper, h.support,
    h.low, h.high]
  rfl

private theorem ceil_nat (n m : ℕ) : n * m = ceilReal n m := by
  rw [ceilReal, ← Nat.cast_mul, Nat.ceil_natCast]

theorem Matches.launch_eq (h : Matches c z) :
    launch (scaleBits c.R) c.k c.g c.n z = c.header.1.2 := by
  have hr : (z.geom.rate : ℝ) = Budget.rate c.U c.s := by
    rw [TrialGeometry.rate_model, h.upper, h.support]
  have hc : (z.geom.cutoff : ℝ) = Budget.cutoff c.U := by
    rw [TrialGeometry.cutoff_model, h.upper]
  simp only [launch, h.params_eq, h.prices, h.blocks, h.primary, h.digits]
  rw [ceil_nat _ z.geom.rate, ceil_nat _ z.geom.cutoff, hr, hc]
  rfl

-- Sketch: Assemble the parameter, count and threshold identities.
-- The payload equality is independent of the mathematical settings.
theorem Matches.header_eq (h : Matches c z) {rows : Payload} (hr : rows = c.header.1.1) :
    header (scaleBits c.R) c.k c.g c.n z rows = c.header := by
  rw [header, h.launch_eq, h.iterations, h.digits, h.controls_eq, hr]
  rfl

end BlockFlow.Impl.Finite.Serialization
