import BlockFlow.Impl.BuildWords.BalanceBatchRep
import BlockFlow.Impl.BuildWords.CapacityBatchRep
import BlockFlow.Impl.BuildWords.LoadBatchRep
import BlockFlow.Spec.EvalRatGather

/-! Canonical residual values and their common denominators, including
all partial incidence and member sums. These are the numeric operands
retained by the later cut sweeps, independently of cut quality. -/

namespace BlockFlow.Impl.BuildRat
open BlockFlow.Gen BlockFlow.Spec Engine
open BlockFlow.Impl.BuildWords

variable {n m J L K P D W : Nat}
variable {x : IpmIn ℚ n m J L K}

def residualMagnitude (w : Nat) : Nat := 2^(10*w+6)

structure ResidualCaps (x : IpmIn ℚ n m J L K) (P D W : Nat)
    (b : Fin n → ℚ) (u : Fin m → ℚ) (l : Fin J → ℚ) : Prop where
  bal_den : ∀ v, Denom (P*D) (b v)
  cap_den : ∀ e, Denom P (u e)
  load_den : ∀ j, Denom P (l j)
  bal_mag : ∀ v, |b v| ≤ (residualMagnitude W : Nat)
  cap_mag : ∀ e, |u e| ≤ (residualMagnitude W : Nat)
  load_mag : ∀ j, |l j| ≤ (residualMagnitude W : Nat)

private theorem balance_den (h : SourceWidth x P D W) (v : Fin n) :
    Denom (P*D) (BalanceBatch.exactResidual x v) := by
  have hb : Denom P ((x.inc v).map (Balance.sourceTerm x v)).sum := Denom.list_sum (by
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    unfold Balance.sourceTerm
    split <;> split <;> first | exact Denom.zero P | exact h.flow_den e)
  exact (hb.mono (Nat.dvd_mul_right _ _)).sub ((h.demand_den v).mono (Nat.dvd_mul_left _ _))

private theorem capacity_den (h : SourceWidth x P D W) (e : Fin m) :
    Denom P (CapacityBatch.exactResidual x e) :=
  ((h.flow_den e).add (h.slack_den e)).sub ((h.cap_den e).mono (one_dvd _))

private theorem load_den (h : SourceWidth x P D W) (j : Fin J) :
    Denom P (LoadBatch.exactResidual x j) :=
  (h.load_den j).sub (Denom.list_sum (fun _ ha => by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    exact h.flow_den e))

private theorem capacity_width (h : SourceWidth x P D W) (e : Fin m) :
    RatWidth (10*W+6) (CapacityBatch.exactResidual x e) :=
  (((h.flow_width e).add (h.slack_width e)).sub (h.cap_width e)).mono (by omega)

private theorem load_width (h : SourceWidth x P D W) (j : Fin J) (hlen : (x.members j).length ≤ 2^W) :
    RatWidth (10*W+6) (LoadBatch.exactResidual x j) := by
  have hs := list_sum_width h.grid_pos h.grid_le
    (by simpa using hlen : ((x.members j).map x.flow).length ≤ 2^W) (u := W)
    (fun _ ha => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha; exact h.flow_den e)
    (fun _ ha => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha; exact (h.flow_width e).abs_le)
  exact ((h.load_width j).sub hs).mono (by omega)

theorem residualCaps (h : SourceWidth x P D W) (hi : ∀ v, (x.inc v).length ≤ 2^W)
    (hj : ∀ j, (x.members j).length ≤ 2^W) :
    ResidualCaps x P D W (BalanceBatch.exactResidual x) (CapacityBatch.exactResidual x)
      (LoadBatch.exactResidual x) where
  bal_den := balance_den h
  cap_den := capacity_den h
  load_den := load_den h
  bal_mag v := ((BalanceBatch.residual_width x h v (hi v)).mono (show 8*W+4 ≤ 10*W+6 by omega)).abs_le
  cap_mag e := (capacity_width h e).abs_le
  load_mag j := (load_width h j (hj j)).abs_le

/-- The actual measured gathers produce exactly the residual arrays,
not just values satisfying a weaker numerical bound. -/
private theorem projected_post {A : Type} {p : Method (OpRet ℚ) (Charged A)} {q : Method (OpRet ℚ) A}
    (he : Charged.value <$> p = q) {a : A} (ha : evalRat q = some a) :
    RatPost p (fun z => z.value = a) := by
  intro z hz
  have hh := congrArg (Option.map Charged.value) hz
  change (evalRat p).map Charged.value = _ at hh
  rw [← BuildRat.eval_map,he,ha] at hh
  exact Option.some.inj hh.symm

theorem balanceGather_exact : RatPost (Method.gatherWork (Build.resBalWork x 0) 0)
    (fun z => ∀ v, z.value v = BalanceBatch.exactResidual x v) := by
  have he : Charged.value <$> Method.gatherWork (Build.resBalWork x 0) 0 =
      Method.gather (fun v => l3a_resBalVertex x 0 v) := by
    rw [Method.gatherWork_erase, Method.gather]
    simp only [Build.resBalWork_erase]
    rfl
  exact (projected_post he (evalRat_gather (BalanceBatch.eval_residual x))).mono (fun _ hz v => congrFun hz v)

theorem capacityGather_exact : RatPost (Method.gatherWork
    (fun e => Method.localWork 4 (l3a_resCap x e)) 0)
    (fun z => ∀ e, z.value e = CapacityBatch.exactResidual x e) := by
  have he : Charged.value <$> Method.gatherWork (fun e => Method.localWork 4 (l3a_resCap x e)) 0 =
      Method.gather (l3a_resCap x) := by
    rw [Method.gatherWork_erase, Method.gather]
    simp only [Method.localWork_erase]
    rfl
  exact (projected_post he (evalRat_gather (CapacityBatch.eval_residual x))).mono (fun _ hz e => congrFun hz e)

theorem loadGather_exact (h : SourceWidth x P D W) : RatPost (Method.gatherWork (Build.resLoadWork x 0) 0)
    (fun z => ∀ j, z.value j = LoadBatch.exactResidual x j) := by
  have he : Charged.value <$> Method.gatherWork (Build.resLoadWork x 0) 0 =
      Method.gather (fun j => l3a_resLoadVertex x 0 j) := by
    rw [Method.gatherWork_erase, Method.gather]
    simp only [Build.resLoadWork_erase]
    rfl
  exact (projected_post he (evalRat_gather (LoadBatch.eval_residual x h))).mono (fun _ hz j => congrFun hz j)

end BlockFlow.Impl.BuildRat
