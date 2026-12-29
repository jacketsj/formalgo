import BlockFlow.Impl.Level.PackedNodeWork
import BlockFlow.Impl.Fair.PackedPairWork

/-!
# Local scalar and tape allowance from the public fair schedule

A fair auxiliary graph adds at most three vertices and three edges
per represented vertex. Its sparse-row method therefore costs a
size-independent public coefficient times the packed parent size.
Replay and matching decomposition contribute the stated history and
harmonic allowances. These combine into an explicit linear local
node charge in the actual incidence mass.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Approx.Level BlockFlow.Impl.Fair

/-- The sparse fair fee per auxiliary size unit. -/
def pairUnit (B r : ℕ) : ℕ := sparsePairFee B r 0 0

-- Sketch: Factor the size term out of the sparse fair allowance.
theorem sparsePairFee_factor (B r n m : ℕ) :
    sparsePairFee B r n m = pairUnit B r * (n + m + 1) := by
  unfold pairUnit sparsePairFee
  ring

-- Sketch: An auxiliary graph needs four vertex/edge records per
-- original local vertex, one per local edge and four constants.
theorem auxPairFee_le (B r k l : ℕ) :
    sparsePairFee B r (k + 3) (l + (k + (k + k))) ≤
      (4 * pairUnit B r) * (k + l + 1) := by
  rw [sparsePairFee_factor]
  calc
    _ ≤ pairUnit B r * (4 * (k + l + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

-- Sketch: Each matching pairing costs a fixed number of scalar
-- operations and the harmonic record count is at most
-- 2(m+2n)(1+clog₂ n). Use the public logarithm for the latter.
theorem matchingFee_le (B k l : ℕ) (hk : k ≤ B) :
    CMGPrep.matchingFee k l ≤ 40 * logCount B * (k + l + 1) := by
  let J := logCount B
  let w := k + l + 1
  have hJ : 1 ≤ J := logCount_pos B
  have hklog : Nat.clog 2 k + 1 ≤ J := by
    unfold J logCount
    exact Nat.succ_le_succ (Nat.clog_mono_right _ (by omega))
  have hp : 2 * (l + 2 * k) * (Nat.clog 2 k + 1) ≤ 4 * w * J :=
    Nat.mul_le_mul (by unfold w; omega) hklog
  have hw : w ≤ J * w := by simpa using Nat.mul_le_mul_right w hJ
  unfold CMGPrep.matchingFee BlockFlow.Impl.Shortcut.decomposeFee
    BlockFlow.Gen.Shortcut.GlobalStore.pairingBudget
  change (3 * l + 2 * k + 7) +
    ((1 + 2 * l + 2 * k + 3 * (2 * (l + 2 * k) * (Nat.clog 2 k + 1))) +
      (2 + (l + 2 * k) * 4)) ≤ 40 * J * w
  have ha : 3 * l + 2 * k + 7 + (1 + 2 * l + 2 * k) + (2 + (l + 2 * k) * 4) ≤ 16 * w := by
    unfold w
    omega
  have h' : 4 * w * J = 4 * (J * w) := by ring
  rw [h'] at hp
  rw [show 40 * J * w = 40 * (J * w) by ring]
  omega

/-- Explicit coefficient for the full represented packed node. -/
def nodeUnit (B r T : ℕ) : ℕ :=
  32 + T + 4 * pairUnit B r +
    T * (48 + 16 * T + 40 * logCount B + 4 * pairUnit B r)

-- Sketch: Collect the linear local scans, the T sign bits per vertex,
-- the matching fee, and the T bounded replay/fair iterations.
theorem nodeFee_le (B r k l T : ℕ) (hk : k ≤ B) :
    nodeFee k l T
      (sparsePairFee B r (k + 3) (l + (k + (k + k))))
      (sparsePairFee B r (k + 3) (l + (k + (k + k)))) ≤
      nodeUnit B r T * (k + l + 1) := by
  let w := k + l + 1
  let J := logCount B
  let F := 4 * pairUnit B r
  let fair := sparsePairFee B r (k + 3) (l + (k + (k + k)))
  have hf : fair ≤ F * w := auxPairFee_le B r k l
  have hm : CMGPrep.matchingFee k l ≤ 40 * J * w := matchingFee_le B k l hk
  have hr : CMGGame.stepFee k l T fair ≤ (48 + 16 * T + 40 * J + F) * w := by
    unfold CMGGame.stepFee CMGGame.roundFee
    have hbase : k + 1 + 3 * k + (20 * k + 13) + (6 + 5 * k) ≤ 48 * w := by
      unfold w
      omega
    have hrep : T * ((l + 2 * k) * 8) ≤ (16 * T) * w := calc
      _ ≤ T * (16 * w) := Nat.mul_le_mul_left _ (by unfold w; omega)
      _ = _ := by ring
    calc
      _ = (k + 1 + 3 * k + (20 * k + 13) + (6 + 5 * k)) +
          T * ((l + 2 * k) * 8) + CMGPrep.matchingFee k l + fair := by ring
      _ ≤ 48 * w + (16 * T) * w + 40 * J * w + F * w :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbase hrep) hm) hf
      _ = _ := by ring
  unfold nodeFee BlockFlow.Impl.Repair.splitFee CMGGame.gameFee nodeUnit
  change (2 * l + 2 * k + 5) + (k * T +
    ((2 * l + 3 * k + 6) + T * CMGGame.stepFee k l T fair +
      ((k + 1) + ((2 * l + 4 * k + 8) + fair)))) ≤
    (32 + T + F + T * (48 + 16 * T + 40 * J + F)) * w
  have hbase : (2 * l + 2 * k + 5) + (2 * l + 3 * k + 6) +
      (k + 1) + (2 * l + 4 * k + 8) ≤ 32 * w := by
    unfold w
    omega
  have hbits : k * T ≤ T * w := by
    rw [Nat.mul_comm k T]
    exact Nat.mul_le_mul_left _ (by unfold w; omega)
  have hrs := Nat.mul_le_mul_left T hr
  rw [← Nat.mul_assoc] at hrs
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

-- Sketch: Enlarging the number of game rounds only increases its
-- replay and tape coefficients.
theorem nodeUnit_mono (B r : ℕ) {T U : ℕ} (h : T ≤ U) :
    nodeUnit B r T ≤ nodeUnit B r U := by
  unfold nodeUnit
  gcongr

variable {V : Type} {n m L : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}

/- Sketch: The actual preparation's edge count is bounded by the
incidence scan count. The vertex dimension adds at most one dummy. -/
theorem preparedSize_le (x : Input V G cuts L) (vs : List (Fin n)) (hn : vs.Nodup)
    (scratch : Scratch n) :
    packedSize vs + (x.prepare vs hn scratch).1.1 ≤ 1 + mass G vs :=
  local_size x.inc (RankedParent.prepare vs hn scratch.marks scratch.clear scratch.ranks) hn

-- Sketch: The same representation's edge index is injective into the
-- original edges, and the packed vertex dimension never exceeds n.
theorem preparedDims_le (x : Input V G cuts L) (vs : List (Fin n)) (hn : vs.Nodup)
    (scratch : Scratch n) :
    packedSize vs ≤ n ∧ (x.prepare vs hn scratch).1.1 ≤ m := by
  obtain ⟨pack, _⟩ := x.prepare_rep vs hn scratch
  exact ⟨pack.vertex_le, by
    simpa using Fintype.card_le_of_injective pack.edge pack.edge.injective⟩


-- Sketch: A sparse-pair charge for both actual callbacks gives
-- the local node charge. The dimensions of the actual preparation
-- translate that fee to the parent's original incidence mass.
theorem Providers.bounded_of_sparse (x : Input V G cuts L) (calls : Providers V n m)
    (B r T hCost : ℕ) (hn : n ≤ B)
    (h : ∀ (vs : List (Fin n)) (hd : vs.Nodup) (scratch : Scratch n),
      let a := (x.prepare vs hd scratch).1
      let F := sparsePairFee B r (packedSize vs + 3)
        (a.1 + (packedSize vs + (packedSize vs + packedSize vs)))
      (∀ caps, ((calls a.2).1 caps).Within (BlockFlow.Spec.opFee hCost) F) ∧
      (∀ caps, ((calls a.2).2 caps).Within (BlockFlow.Spec.opFee hCost) F)) :
    Providers.Bounded x calls T hCost (2 * nodeUnit B r T) := by
  intro vs hd scratch
  let k := packedSize vs
  let l := (x.prepare vs hd scratch).1.1
  let F := sparsePairFee B r (k + 3) (l + (k + (k + k)))
  have hk := ((preparedDims_le x vs hd scratch).1).trans hn
  have hs := preparedSize_le x vs hd scratch
  obtain ⟨hg, hr⟩ := h vs hd scratch
  refine ⟨F, F, hg, hr, (nodeFee_le B r k l T hk).trans ?_⟩
  calc
    _ ≤ nodeUnit B r T * (2 * (1 + mass G vs)) :=
      Nat.mul_le_mul_left _ (by change k + l ≤ _ at hs; omega)
    _ = _ := by ring

end BlockFlow.Impl.Level
