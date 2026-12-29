import BlockFlow.MaxFlow.Bridge.GraphMeasuredInstalled
import BlockFlow.Impl.Services.TicketMeasureWork

/-!
# Measured deterministic seed and controller wrapper

The seed requests refer to the same compact graph and a bounded
midpoint. Each actual deterministic seed function is supplied once.
Its meter pays the local serialization, seed-table indexing,
integer setup, starting-vector records and bounded stage-control
visits. The compiled seed program's machine time is accounted by
the existing SeedBill theorem, separately from these wrapper visits.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Impl.Stage BlockFlow.Ipm.Driver

variable (P : Input) {V : Type} [Inhabited V]

/-- The stage limits as read from the front header. -/
def headerLimits (h : Front.Header) : Limits :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

-- Sketch: The front header stores the precise public stage limits.
theorem headerLimits_expected :
    headerLimits (Front.expected P) = loopLimits (scaleBits P.decisionScale) := rfl

/-- Wrapper allowance per actual seed call, including serialization
of the compact original graph, table decoding, exact grid exponent
setup and the complete stage-control fuel. -/
def seedWrapperBill (h : Front.Header) : ℕ :=
  512 * (1 + P.n + P.redEdges + h.2.2.2.1 + h.2.2.2.2.2.2.2) +
    64 * ((headerLimits h).fuel + 1)

/-- Supply the actual seed and retain its wrapper allowance. Numerical
requests are forwarded to the same online interface. -/
def seedMeasuredLower (h : Front.Header) (s : Stages) :
    ∀ q, Method (Online.Reply V) (SeedReplies V h q × ℕ)
  | .inl i => pure (P.buildAt h s.make i, P.seedWrapperBill h)
  | .inr q => do
    let out ← Method.ask (R := Online.Reply V) q
    pure (out, 0)

-- Sketch: Erasing each handler gives the existing deterministic
-- seed supplier, including unchanged forwarding of numerical calls.
theorem seedMeasuredLower_value (h : Front.Header) (s : Stages) (q) :
    Prod.fst <$> P.seedMeasuredLower (V := V) h s q =
      Method.Extra.supply (P.buildAt h s.make) q := by
  cases q <;> rfl

-- Sketch: Every seed request pays its local charge; a forwarded
-- numerical query has zero seed wrapper cost.
theorem seedMeasuredLower_work (h : Front.Header) (s : Stages) (q) :
    (P.seedMeasuredLower (V := V) h s q).Ensures (fun out =>
      out.2 ≤ Method.Extra.price (fun _ : Fin (h.1 + 1) => P.seedWrapperBill h) q) := by
  cases q
  · exact le_rfl
  · exact fun _ => le_rfl

/-- The live adaptive threshold search with measured seed handlers.
The complete numerical ticket channel remains open for subsequent
installation. -/
def seedMeasuredSearch (s : Stages) (hCost k : ℕ) (h : Front.Header) :
    Method (Online.Reply V) (Option (Proposal P.m) × ℕ) :=
  (P.callSearch hCost k h).measuredLink (P.seedMeasuredLower h s)

-- Sketch: Erase seed charges, preserving the exact sequence of
-- seeded threshold calls and cached witness updates.
theorem seedMeasuredSearch_value (s : Stages) (hCost k : ℕ) (h : Front.Header) :
    Prod.fst <$> P.seedMeasuredSearch (V := V) s hCost k h =
      P.seededSearch hCost k h s.make := by
  unfold seedMeasuredSearch
  rw [Method.measuredLink_value, show (fun q => Prod.fst <$> P.seedMeasuredLower h s q) =
    Method.Extra.supply (P.buildAt h s.make) from funext (P.seedMeasuredLower_value h s)]
  exact P.callSearch_eq hCost k h s.make

-- Sketch: The existing adaptive search bounds the number of seed
-- calls on all paths. Sum the uniform wrapper charge over these
-- calls, including the final readout step.
theorem seedMeasuredSearch_work (s : Stages) (hCost k : ℕ) :
    (P.normalized.seedMeasuredSearch (V := V) s hCost k (Front.expected P.normalized)).Ensures
      (fun out => out.2 ≤ (P.inputBits + 1) *
        P.normalized.seedWrapperBill (Front.expected P.normalized)) := by
  let Q := P.normalized
  let h := Front.expected Q
  let b := Q.seedWrapperBill h
  exact Method.measuredLink_work (Q.seedMeasuredLower h s) (Q.callSearch hCost k h)
    (Method.Extra.price (fun _ => b)) ((P.inputBits + 1) * b)
    (P.callSearch_within hCost k b) (Q.seedMeasuredLower_work h s)

-- Sketch: The supplied seed results satisfy the actual compiled
-- contract. Erasing the measured wrapper therefore gives the
-- original bounded online method, even on arbitrary numerical replies.
theorem seedMeasuredSearch_within (s : Stages) (hs : s.Valid) (hCost k c : ℕ) :
    (P.normalized.seedMeasuredSearch (V := V) s hCost k (Front.expected P.normalized)).Within
      (Online.price hCost c)
      (30000 * (k + 8000) * (P.m + 1) * P.inputBits ^ 30 + 7480 * P.inputBits ^ 3 * c) := by
  rw [← Method.within_map_iff _ Prod.fst, seedMeasuredSearch_value,
    P.normalized.seededSearch_eq hCost k s.make hs.make P.normalized_positive]
  have h := P.onlineM_within (V := V) hCost k c
  rw [onlineM, P.readGraph_pack _ (pack_valid _)] at h
  change ((fun z => Return.run (Check.graph P, P.normalized.sendFlow z)) <$>
    P.normalized.onlineSearch hCost k P.normalized.endpoints P.normalized.capacities).Within _ _ at h
  exact (Method.within_map_iff _ _ _ _).mp h

-- Sketch: The normalized graph has linear actual dimensions, and
-- both the scale and grid exponent are bounded by public input bits.
-- The stage-control fuel contributes a quadratic logarithmic term.
theorem seedWrapperBill_le :
    P.normalized.seedWrapperBill (Front.expected P.normalized) ≤
      300000 * (P.m + 1) * P.inputBits ^ 2 := by
  let e := P.inputBits
  let b := scaleBits P.normalized.decisionScale
  have he : 1 ≤ e := by dsimp [e]; unfold inputBits; omega
  have hb : b ≤ e := P.normalized_bits
  have hb1 : 1 ≤ b := scaleBits_pos P.normalized.decisionScale_two_le
  have hloop := loop_fuel_le b hb1
  have hn := P.normalized_size
  have hm : P.normalized.m = P.m := rfl
  unfold seedWrapperBill
  rw [headerLimits_expected]
  change 512 * (1 + P.normalized.n + P.normalized.redEdges + b + 100 * b) +
    64 * ((loopLimits b).fuel + 1) ≤ _
  have hsize : 1 + P.normalized.n + P.normalized.redEdges + b + 100 * b ≤
      12 * (P.m + 1) + 101 * e := by unfold redEdges; omega
  have hE : e ≤ (P.m + 1) * e ^ 2 := by
    have he2 : e ≤ e ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ he
    exact he2.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hM : P.m + 1 ≤ (P.m + 1) * e ^ 2 :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ he)
  have hpow : b ^ 2 ≤ (P.m + 1) * e ^ 2 :=
    (Nat.pow_le_pow_left hb _).trans (Nat.le_mul_of_pos_left _ (by omega))
  let W := (P.m + 1) * e ^ 2
  have h1 : 1 ≤ W := by change 1 ≤ (P.m + 1) * e ^ 2; omega
  change _ ≤ 300000 * (P.m + 1) * e ^ 2
  rw [Nat.mul_assoc]
  change _ ≤ 300000 * W
  calc
    _ ≤ 512 * (12 * (P.m + 1) + 101 * e) + 64 * (3740 * b ^ 2 + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hsize)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hloop _))
    _ ≤ 512 * (12 * W + 101 * W) + 64 * (3740 * W + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ hM) (Nat.mul_le_mul_left _ hE)))
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow) _))
    _ ≤ _ := by omega

end BlockFlow.MaxFlow.Input
