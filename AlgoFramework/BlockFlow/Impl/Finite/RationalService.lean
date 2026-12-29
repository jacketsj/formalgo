import BlockFlow.Spec.RationalLink
import BlockFlow.Impl.Finite.Serialization.PayloadWordsData
import Engine.RationalServiceWord
import BlockFlow.Gen.RationalWidth

/-! The exact rational scalar service used by the sparse builder has a
finite word implementation. A query tag and its raw rational fields
are sufficient to request any supported scalar reply. Unsupported
nonlinear questions retain the original interpreter's failure behavior. -/

namespace BlockFlow.Impl.Finite.RationalService
open BlockFlow.Spec BlockFlow.Gen
open Engine.RationalWords

/-- Source packing projects each rational numerator and denominator. -/
def query : OpQ ℚ → Service.Query
  | .const a => (0, encode a, zero)
  | .add a b => (1, encode a, encode b)
  | .sub a b => (2, encode a, encode b)
  | .mul a b => (3, encode a, encode b)
  | .div a b => (4, encode a, encode b)
  | .abs a => (5, encode a, zero)
  | .le a b => (6, encode a, encode b)
  | .H a => (7, encode a, zero)
  | .Hinv a => (8, encode a, zero)

/-- Decode a raw service request back to the source sum type. Unknown
machine tags are assigned a default constant outside the source image. -/
def decodeQuery (x : Service.Query) : OpQ ℚ :=
  match x.1 with
  | 0 => .const (decode x.2.1)
  | 1 => .add (decode x.2.1) (decode x.2.2)
  | 2 => .sub (decode x.2.1) (decode x.2.2)
  | 3 => .mul (decode x.2.1) (decode x.2.2)
  | 4 => .div (decode x.2.1) (decode x.2.2)
  | 5 => .abs (decode x.2.1)
  | 6 => .le (decode x.2.1) (decode x.2.2)
  | 7 => .H (decode x.2.1)
  | 8 => .Hinv (decode x.2.1)
  | _ => .const 0

private theorem decode_encode (r : ℚ) : decode (encode r) = r :=
  Engine.RationalWords.domain.left r

def queryDomain : Engine.Domain (OpQ ℚ) Service.Query where
  encode := query
  decode := decodeQuery
  left q := by cases q <;> simp [query, decodeQuery, decode_encode]

/-- Dependent replies retain the original distinction between a
rational scalar and a Boolean comparison. -/
def replyCode : (q : OpQ ℚ) → OpRet ℚ q → Service.Reply
  | .const _, a => Service.scalar (encode a)
  | .add _ _, a => Service.scalar (encode a)
  | .sub _ _, a => Service.scalar (encode a)
  | .mul _ _, a => Service.scalar (encode a)
  | .div _ _, a => Service.scalar (encode a)
  | .abs _, a => Service.scalar (encode a)
  | .le _ _, a => Service.comparison a
  | .H _, a => Service.scalar (encode a)
  | .Hinv _, a => Service.scalar (encode a)

def result (q : OpQ ℚ) : Service.Reply :=
  ((replyRat q).map (replyCode q)).getD Service.failure

theorem reply_eq (q : OpQ ℚ) : Service.reply (query q) = result q := by
  cases q <;> simp [Service.reply, query, result, replyRat, replyCode, add_encode,
    sub_encode, mul_encode, div_encode, abs_encode, le_encode]

/-- Direct machine theorem for the dependent source query vocabulary,
using the raw natural input domain and finite encoded reply. -/
theorem solves : Service.plan.kernel.SolvesOn queryDomain
    (fun q y => y = result q) Service.work := by
  intro q
  exact (Service.solves (query q)).weaken (fun _ hy => hy.trans (reply_eq q)) le_rfl

open MachineKit.Control

build_word compiled from (Mobile.domainCertificate Service.code queryDomain solves)

/-- The raw rational output encoding agrees definitionally with the
payload packer receiving actual sparse builder results. -/
theorem payload_encoding (r : ℚ) : Serialization.PayloadWords.ofRat r = encode r := rfl

theorem width_fits {r : ℚ} {w : Nat} (h : RatWidth w r) :
    Engine.SignedRatio.Fits (encode r) w := by
  refine ⟨?_, h.2.le⟩
  rw [encode_magnitude]
  exact h.1.le

theorem width_iff (r : ℚ) (w : Nat) : RatWidth w r ↔
    Engine.FixedGrid.magnitude (encode r).1 < 2^w ∧ (encode r).2 < 2^w := by
  rw [encode_magnitude]
  rfl

/-- Width on the source operands for every question, independently
of whether the rational interpreter supports that question. -/
def QueryWidth (w : Nat) : OpQ ℚ → Prop
  | .const a | .abs a | .H a | .Hinv a => RatWidth w a
  | .add a b | .sub a b | .mul a b | .div a b | .le a b => RatWidth w a ∧ RatWidth w b

private theorem zero_fits (w : Nat) : Engine.SignedRatio.Fits zero w :=
  ⟨by simp [zero,Engine.FixedGrid.magnitude], Nat.pow_pos (by decide)⟩

theorem query_fits {q : OpQ ℚ} {w : Nat} (h : QueryWidth w q) :
    Engine.SignedRatio.Fits (query q).2.1 w ∧ Engine.SignedRatio.Fits (query q).2.2 w := by
  cases q <;> simp only [QueryWidth, query] at h ⊢
  all_goals first | exact ⟨width_fits h, zero_fits w⟩ | exact ⟨width_fits h.1, width_fits h.2⟩

theorem work_le_bits {q : OpQ ℚ} {w : Nat} (h : QueryWidth w q) :
    Service.work (query q) ≤ 24*w+69 := by
  obtain ⟨ha,hb⟩ := query_fits h
  have h := Service.work_le_bits ha hb
  omega

open Formalgo.Lib.IR

/-- The finite query tag is at most eight, and the stored operands have
only their projected fields. The word size selector therefore uses at
most an affine function of the established rational width. -/
theorem metric_le_bits {q : OpQ ℚ} {w : Nat} (h : QueryWidth w q) :
    inputMetric (query q) ≤ 2^(w+3) := by
  obtain ⟨ha,hb⟩ := query_fits h
  have hp := Engine.WordMetric.fits_metric (query q).2
  have hbnd := binaryMetric_le ha hb
  have htag : (query q).1 ≤ 8 := by cases q <;> simp [query]
  have hbase : 8 ≤ 2^(w+3) := by
    rw [Nat.pow_add]
    have := Nat.pow_pos (by decide : 0<2) (n := w)
    omega
  apply Engine.WordMetric.metric_le (Engine.WordMetric.prod
    (Engine.WordMetric.nat (htag.trans hbase)) (fun e he => (hp e he).trans hbnd))
  change 7 ≤ 2^(w+3)
  omega

end BlockFlow.Impl.Finite.RationalService
