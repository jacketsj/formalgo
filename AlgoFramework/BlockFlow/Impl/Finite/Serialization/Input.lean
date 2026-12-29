import BlockFlow.Impl.Finite.Serialization.Match

/-!
# Integer preparation of the retry input

The tape and sparse payload are the two variable inputs. All counts
are natural numbers read directly from the computed settings.
-/

namespace BlockFlow.Impl.Finite.Serialization

open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Rbcd BlockFlow.Impl.Settings
open Engine.FixedGrid.Storage

def grid (ell k : ℕ) := power ell (106 * k + 3286)

def input (ell a : ℕ) (z : SettingsData) (rows : Payload) (xs : List (Fin 2)) : Retry.Input :=
  let k := cutDegree a
  let g := 106 * k + 3286
  (header ell k g (grid ell k) z rows, (a + 15) * ell, z.trial.K * 2 * z.trial.bits,
    xs.map Fin.val)

def tapeSize (ell a : ℕ) (z : SettingsData) :=
  (a + 15) * ell * (z.trial.K * (z.trial.bits + z.trial.bits))

variable {S : SaddleSystem} {b : ℕ} {c : AttemptSpec S (2 ^ b)} {z : SettingsData}

-- Sketch: Substitute the bounds once. The tape is copied in order.
theorem Matches.input_eq (h : Matches c z) {rows : Payload} (hr : rows = c.header.1.1)
    (a : ℕ) (hk : c.k = cutDegree a) (hg : c.g = 106 * c.k + 3286)
    (hn : c.n = grid (scaleBits c.R) c.k) (xs : List (Fin 2)) :
    input (scaleBits c.R) a z rows xs = c.retryInput (chosenRetries c.R a) xs := by
  unfold input
  dsimp only
  rw [← hk, ← hg, ← hn, h.header_eq hr, h.digits, h.iterations]
  rfl

end BlockFlow.Impl.Finite.Serialization
