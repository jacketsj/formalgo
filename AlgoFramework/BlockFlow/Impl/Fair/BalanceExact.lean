import BlockFlow.Impl.CMGPrep.EndpointPackLink
import BlockFlow.Impl.Fair.TraceInflow
import BlockFlow.Spec.EvalRatGather
import BlockFlow.Impl.Finite.RationalService
import Engine.RationalBalance

/-!
# Physical residual demands on the common grid

First identify the inflow column through the original endpoint
semantics. Its grid bound and the demand bound discharge each
aligned subtraction guard independently.
-/

namespace BlockFlow.Impl.Fair.BalanceWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open CMGPrep.EndpointCells
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m w l d D W : ℕ} (G : Digraph n m) (b : Fin n → ℚ) (f : Fin m → ℚ)

def input (D w W : ℕ) : Balance.Saved :=
  (inflowSource G D (2 ^ w) f, 2 ^ W, List.ofFn (encode ∘ b))

theorem sub_run {a c : ℚ} (ha : RatWidth W a) (hc : RatWidth W c) (hr : RatWidth W (a - c)) :
    Guard.run (2^W,2,encode a,encode c) = Service.scalar (encode (a - c)) := by
  have hs : Service.reply (2,encode a,encode c) = Service.scalar (encode (a - c)) := by
    simp [Service.reply,sub_encode]
  refine (Guard.run_exact (x := (2^W,2,encode a,encode c))
    (Guard.within_of_fits (width_fits ha) le_rfl)
    (Guard.within_of_fits (width_fits hc) le_rfl) ?_).trans hs
  rw [hs]
  exact Guard.within_of_fits (width_fits hr) le_rfl

-- Sketch: On each repeated endpoint and loop, the physical scan uses
-- the very same order as the incidence method. The final pass reads
-- the canonical entries of that scan.
theorem exact_output (hb : Trace.Cells D w b) (hf : Trace.Cells D w f)
    (hd : GridSize d D) (hm : m ≤ 2 ^ l) (hw : d + Trace.errBits l w + 1 ≤ W) :
    ∃ r, evalRat (remainderM G b f) = some r ∧
      (Balance.output (input G b f D w W)).2 = (1,List.ofFn (encode ∘ r)) := by
  obtain ⟨y,hy,ho⟩ := inflowInput_correct G (M := 2 ^ w) hd.1 f
    (fun i => ⟨(hf i).grid, by exact_mod_cast (hf i).mag⟩)
  have h : evalRat (remainderM G b f) = some (fun i => b i - y i) := by
    rw [remainderM,evalRat_bind,hy,Option.bind_some]
    exact evalRat_gather fun _ => rfl
  have hr := (Trace.remainder G hb hf hd hm (W := W) (by omega)).post _ h
  unfold Trace.errBits at hw
  have hc := (Trace.inflow G hf hd hm (W := W) (by omega)).post _ hy
  refine ⟨_,h,?_⟩
  simp only [Balance.output,Balance.finish,Balance.align,Balance.scan,Balance.setup,
    input,inflowSource_pack,ho]
  exact ZipFold.output_of_run _ _ _ fun i => sub_run
    (((hb i).width hd).mono (by omega)) (((hc i).width hd).mono (by omega))
    (((hr i).width hd).mono hw)

end BlockFlow.Impl.Fair.BalanceWords
