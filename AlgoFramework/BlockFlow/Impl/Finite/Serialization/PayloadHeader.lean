import BlockFlow.Impl.Finite.Serialization.PayloadWord
import BlockFlow.Impl.Finite.Serialization.HeaderWord

/-! Compose the rational payload serialization with the verified
header assembly. The common grid is read from the scalar settings.
The header computation consumes the packed output directly, with no
intermediate public serialization or fresh numeric data. -/

namespace BlockFlow.Impl.Finite.Serialization.PayloadHeader
open Engine Engine.FixedGrid.Storage
open Formalgo Formalgo.Lib.IR MachineKit.Control

abbrev Input := HeaderWords.Scalars × PayloadWords.Raw

def request (x : Input) : PayloadWords.Input := (HeaderWords.grid x.1, x.2)

def build (x : Input) : Retry.Header :=
  HeaderWords.build (x.1, PayloadWords.build (request x))

def prefixPlan : Algorithm (fun x : Input => (x.1, PayloadWords.build (request x))) :=
  ((PayloadWords.plan.first HeaderWords.Scalars).prepare (fun x => (request x, x.1))).map
    Prod.swap

def plan : Algorithm build := prefixPlan.thenDo HeaderWords.plan

theorem cost_le_bits {x : Input} {w : Nat} (hf : WordMetric.Fits (2 ^ w) x) :
    plan.cost x ≤ PayloadWords.count (request x) * (64 * (w + 2) + 3) +
      2 * w + 512 * (w + 1) + 19 := by
  have h := (WordMetric.prod_iff _ _ _).mp hf
  have hs : WordMetric.Fits (2 ^ w) (HeaderWords.grid x.1) :=
    ((WordMetric.prod_iff _ _ _).mp ((WordMetric.prod_iff _ _ _).mp h.1).1).1
  have hreq : WordMetric.Fits (2 ^ w) (request x) := WordMetric.prod hs h.2
  have hp := PayloadWords.cost_le_bits hreq
  have hh := HeaderWords.work_le_bits (x := (x.1, PayloadWords.build (request x))) h.1
  have hc := HeaderWords.cost_le (x.1, PayloadWords.build (request x))
  change 1 + PayloadWords.plan.cost (request x) + 1 +
    HeaderWords.plan.cost (x.1, PayloadWords.build (request x)) ≤ _
  omega

def work (x : Input) : Nat :=
  let w := (inputMetric x).log2 + 1
  PayloadWords.count (request x) * (64 * (w + 2) + 3) + 2 * w + 512 * (w + 1) + 19

theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  have hm : inputMetric x ≤ 2 ^ ((inputMetric x).log2 + 1) := Nat.lt_log2_self.le
  have hf : WordMetric.Fits (2 ^ ((inputMetric x).log2 + 1)) x :=
    fun a ha => (WordMetric.fits_metric x a ha).trans hm
  exact cost_le_bits hf

private theorem count_le_metric (x : Input) : PayloadWords.count (request x) ≤ inputMetric x := by
  let m := inputMetric x
  have hf := (WordMetric.prod_iff m x.1 x.2).mp (WordMetric.fits_metric x)
  have hg := ((WordMetric.prod_iff _ _ _).mp ((WordMetric.prod_iff _ _ _).mp hf.1).1).1
  have hr : WordMetric.Fits m (request x) := WordMetric.prod hg hf.2
  have hlen : (Code.encode (Value := Nat) (request x)).length ≤ m := by
    apply le_trans _ (length_le_inputMetric x)
    change ([HeaderWords.grid x.1] ++ Code.encode (Value := Nat) x.2).length ≤
      (Code.encode (Value := Nat) x.1 ++ Code.encode (Value := Nat) x.2).length
    simp only [List.length_append, List.length_singleton]
    have hmem : HeaderWords.grid x.1 ∈ Code.encode (Value := Nat) x.1 := by
      rcases x with ⟨⟨⟨n, e, k, g, cap⟩, fr, dims, counts⟩, raw⟩
      change n ∈ n :: _
      simp
    have h := List.length_pos_of_mem hmem
    omega
  exact (PayloadWords.count_le_metric _).trans (WordMetric.metric_le hr hlen)

instance : Growth work where
  bound := ⟨1000, 2, fun x => by
    let m := inputMetric x
    have hc : PayloadWords.count (request x) ≤ m := count_le_metric x
    have hl : m.log2 ≤ m := Nat.log2_le_self _
    have hprod : PayloadWords.count (request x) * (64 * (m.log2 + 3) + 3) ≤
        m * (64 * (m + 3) + 3) := Nat.mul_le_mul hc (by omega)
    unfold work
    change PayloadWords.count (request x) * (64 * (m.log2 + 1 + 2) + 3) +
      2 * (m.log2 + 1) + 512 * (m.log2 + 1 + 1) + 19 ≤ 1000 * (m + 2)^2
    rw [show m.log2 + 1 + 2 = m.log2 + 3 by omega]
    calc
      _ ≤ m * (64 * (m + 3) + 3) + 2 * (m + 1) + 512 * (m + 2) + 19 := by omega
      _ ≤ _ := by nlinarith⟩

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  plan.correct.bound cost_le

open BlockFlow.Impl.Settings

theorem build_pack {N p q : Nat} (d : SysData ℚ N p q) (f : FCoefs ℚ N)
    (cap ell k g n : Nat) (z : SettingsData)
    (h : HeaderWords.adequacy (HeaderWords.pack cap ell k g n z)) :
    build (HeaderWords.pack cap ell k g n z, PayloadWords.pack d f) =
      header ell k g n z (payload d f n) := by
  change HeaderWords.build (HeaderWords.pack cap ell k g n z,
    PayloadWords.build (n, PayloadWords.pack d f)) = _
  rw [PayloadWords.build_pack, HeaderWords.setup_pack _ _ _ _ _ _ h]

open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Ipm.Driver
variable {S : SaddleSystem} {b : Nat} {c : AttemptSpec S (2 ^ b)} {z : SettingsData}

/-- Direct bridge from the same rational sparse builder data and
public settings to the exact finite retry header. -/
theorem build_attemptHeader (d : SysData ℚ S.N S.p S.q) (f : FCoefs ℚ S.N)
    (hd : d.real.Rep S) (hf : Coefficients c.a f) (he : c.d = d.real) (hm : Matches c z) :
    build (HeaderWords.pack (max (blockMetricCap c.R c.k c.g) (2 ^ b))
      (scaleBits c.R) c.k c.g c.n z, PayloadWords.pack d f) = c.header := by
  change HeaderWords.build (_, PayloadWords.build (c.n, PayloadWords.pack d f)) = _
  rw [PayloadWords.build_pack]
  apply HeaderWords.build_attemptHeader hm
  rw [payload_eq c.a d f hd hf c.R c.k c.g c.n (2 ^ b)
    c.U c.s c.Bmin c.Bmax, ← he]
  rfl

end BlockFlow.Impl.Finite.Serialization.PayloadHeader
