import BlockFlow.Impl.Finite.Serialization.Payload
import Engine.SignedRatio

/-! Raw words for the rational sparse builder's output. The pack
function only enumerates finite indices and projects signed numerator
and denominator fields. In particular, prefix differences and
barrier coefficient products are evaluated by the serialization plan,
after packing. Both column and row orders are preserved. -/

namespace BlockFlow.Impl.Finite.Serialization.PayloadWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Gen.NaturalSampler BlockFlow.Impl

abbrev Ratio := SignedRatio.Ratio
abbrev Prefix := Ratio × Ratio
abbrev RowEntry := Nat × Ratio
abbrev BlockEntry := Nat × Ratio × Ratio × Ratio
abbrev ColumnsRaw := Nat × List Nat × List Nat × List Prefix
abbrev RowsRaw := List Nat × List RowEntry
abbrev Raw := ColumnsRaw × List Ratio × RowsRaw × List BlockEntry
abbrev Input := Nat × Raw

def ofRat (r : ℚ) : Ratio := (signedNumerator r, r.den)

theorem ofRat_valid (r : ℚ) : SignedRatio.valid (ofRat r) := r.den_pos

theorem model_ofRat (r : ℚ) : SignedRatio.model (ofRat r) = (r : ℝ) := by
  rw [SignedRatio.model, ofRat, signedNumerator_eq, Rat.cast_def]

theorem convert_ofRat (S : Nat) (r : ℚ) :
    SignedRatio.convert S (ofRat r) = encode S r := rfl

/-- The stored adjacent prefix pair, without subtracting the two. -/
def prefixPair {N p q : Nat} (d : SysData ℚ N p q) (j : Fin p) (i : Fin (d.colLen j)) :
    Prefix := (ofRat (d.colPre j i.succ), ofRat (d.colPre j i.castSucc))

def rowRaw {N p q : Nat} (d : SysData ℚ N p q) (i : Fin q) : List RowEntry :=
  let c := d.coord i
  List.ofFn fun l => ((d.rowCol c l).val, ofRat (d.rowVal c l))

/-- Retain the three actual builder coefficients, not their products. -/
def blockRaw {N p q : Nat} (d : SysData ℚ N p q) (f : FCoefs ℚ N) (i : Fin q) :
    BlockEntry :=
  let c := d.coord i
  (c.val, ofRat (f.1 c), ofRat (f.2.1 c), ofRat (f.2.2 c))

def pack {N p q : Nat} (d : SysData ℚ N p q) (f : FCoefs ℚ N) : Raw :=
  ((q, List.ofFn d.colLen,
    (List.ofFn fun j => List.ofFn fun i => (d.colBlk j i).val).flatten,
    (List.ofFn fun j => List.ofFn (prefixPair d j)).flatten),
    List.ofFn fun j => ofRat (d.g j),
    Segments.countEncode (List.ofFn (rowRaw d)), List.ofFn (blockRaw d f))

def weight (S : Nat) (a : Prefix) : Nat :=
  magnitude (SignedRatio.convert S (SignedRatio.sub a.1 a.2))

def entry (S : Nat) (a : RowEntry) : Entry :=
  (a.1, SignedRatio.convert S a.2)

def blockMeta (S : Nat) (a : BlockEntry) : Assemble.Meta :=
  (a.1, SignedRatio.convert S (SignedRatio.mul a.2.1 (SignedRatio.sub a.2.2.1 a.2.2.2)),
    SignedRatio.convert S (SignedRatio.mul a.2.1 a.2.2.2))

def build (x : Input) : Payload :=
  let S := x.1
  let r := x.2
  (((height r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.map (weight S)),
      r.2.1.map (SignedRatio.convert S)),
    ((r.2.2.1.1, r.2.2.1.2.map (entry S)), r.2.2.2.map (blockMeta S)))

private theorem weight_prefix {N p q : Nat} (d : SysData ℚ N p q) (S : Nat)
    (j : Fin p) (i : Fin (d.colLen j)) :
    weight S (prefixPair d j i) = (columns d S).weight j i := by
  unfold weight prefixPair
  rw [SignedRatio.convert_eq, SignedRatio.model_sub (ofRat_valid _) (ofRat_valid _),
    model_ofRat, model_ofRat]
  simp [columns, delta, encode_eq, Rat.cast_sub]

private theorem row_map {N p q : Nat} (d : SysData ℚ N p q) (S : Nat) (i : Fin q) :
    (rowRaw d i).map (entry S) = row d S i := by
  simp [rowRaw, entry, row, List.map_ofFn, Function.comp_def, convert_ofRat]

private theorem meta_block {N p q : Nat} (d : SysData ℚ N p q) (f : FCoefs ℚ N)
    (S : Nat) (i : Fin q) : blockMeta S (blockRaw d f i) = block d f S i := by
  unfold blockMeta blockRaw block
  simp only [SignedRatio.convert_eq, SignedRatio.model_mul,
    SignedRatio.model_sub (ofRat_valid _) (ofRat_valid _), model_ofRat,
    encode_eq, origin, barrier, Rat.cast_mul, Rat.cast_sub]

/-- The actual serialized payload agrees in every field with the
rational reference, including its unnormalized prefix arithmetic. -/
theorem build_pack {N p q : Nat} (d : SysData ℚ N p q) (f : FCoefs ℚ N) (S : Nat) :
    build (S, pack d f) = payload d f S := by
  simp only [build, pack, payload, Columns.words, Columns.keys, Columns.rows,
    columns, Segments.countEncode, List.map_ofFn, Function.comp_def, List.map_flatten,
    convert_ofRat, row_map, meta_block, weight_prefix]
  simp only [rowRaw, row, List.length_ofFn]
  rfl

end BlockFlow.Impl.Finite.Serialization.PayloadWords
