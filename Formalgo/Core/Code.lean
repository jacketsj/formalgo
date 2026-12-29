import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Formalgo.Core.Tape

/-!
# Codes
Model-agnostic ways to write data as a sequence of values, and read it back.
-/

namespace Formalgo

/-- A way to write `α` as a sequence of values, and read it back from the start of a stream. -/
class Code (α Value : Type*) where
  /-- The values representing `a`. -/
  encode : α → List Value
  /-- The element at the start of a stream, and the rest of the stream. -/
  decode : (ℕ → Value) → α × (ℕ → Value)

namespace Code

variable {α β Value : Type*}

/-- A value is written as itself. -/
instance value : Code Value Value where
  encode value := [value]
  decode stream := (stream 0, fun i => stream (i + 1))

/-- A pair is written as its first component, then its second. -/
instance prod [Code α Value] [Code β Value] : Code (α × β) Value where
  encode pair := encode pair.1 ++ encode pair.2
  decode stream :=
    let (a, stream) : α × _ := decode stream
    let (b, stream) : β × _ := decode stream
    ((a, b), stream)

/-- A dependent pair `⟨a, b⟩` is a pair where the type of `b` depends on `a`, e.g. a number `n`
and a graph on `n` vertices. It is written as its first component, then its second. -/
instance sigma {β : α → Type*} [Code α Value] [∀ a, Code (β a) Value] :
    Code (Σ a, β a) Value where
  encode pair := encode pair.1 ++ encode pair.2
  decode stream :=
    let (a, stream) : α × _ := decode stream
    let (b, stream) : β a × _ := decode stream
    (⟨a, b⟩, stream)

/-- Read `n` elements from the start of a stream. -/
def decodeMany [Code α Value] : ℕ → (ℕ → Value) → List α × (ℕ → Value)
  | 0, stream => ([], stream)
  | n + 1, stream =>
    let (a, stream) : α × _ := decode stream
    let (rest, stream) := decodeMany n stream
    (a :: rest, stream)

/-- A list is written as its length, then its elements. -/
instance list [Code ℕ Value] [Code α Value] : Code (List α) Value where
  encode list := encode list.length ++ list.flatMap encode
  decode stream :=
    let (n, stream) : ℕ × _ := decode stream
    decodeMany n stream

/-- The position of `a` in a finite linear order, counting from `0`. -/
noncomputable def position [Finite α] [LinearOrder α] (a : α) : ℕ :=
  (Set.finite_univ.toFinset : Finset α).sort.idxOf a

/-- A function on a finite linear order (e.g. a labelling of `Fin n`) is written as the list of its
values, in increasing order of the argument. -/
noncomputable instance labels [Finite α] [LinearOrder α] [Inhabited β] [Code (List β) Value] :
    Code (α → β) Value where
  encode f := encode ((Set.finite_univ.toFinset : Finset α).sort.map f)
  decode stream :=
    let (values, stream) : List β × _ := decode stream
    (fun a => values.getD (position a) default, stream)

/-- A set in a finite linear order is written as the list of the positions of its elements, in
increasing order. -/
noncomputable instance set [Finite α] [LinearOrder α] [Code ℕ Value] : Code (Set α) Value where
  encode s := encode (s.toFinite.toFinset.sort.map position)
  decode stream :=
    let (positions, stream) : List ℕ × _ := decode stream
    ({a | position a ∈ positions}, stream)

/-- Unordered pairs `s(a, b)` with `a ≤ b`, ordered lexicographically by `(a, b)`. -/
abbrev sym2LinearOrder (α : Type*) [LinearOrder α] : LinearOrder (Sym2 α) :=
  LinearOrder.lift' (fun z => toLex (Sym2.sortEquiv z : α × α))
    fun _ _ h => Sym2.sortEquiv.injective (Subtype.ext (toLex.injective h))

/-- A function on a set of unordered pairs (e.g. on the edges of a graph) is written as with
`labels`, ordered by `sym2LinearOrder`. -/
noncomputable instance sym2SetLabels [Finite α] [LinearOrder α] {s : Set (Sym2 α)}
    [Inhabited β] [Code (List β) Value] : Code (s → β) Value :=
  letI := sym2LinearOrder α
  labels

/-- The code that writes data determining each element (`data` is injective), and reads back the
element with the data read. -/
noncomputable abbrev ofInj [Nonempty α] [Code β Value] (data : α → β)
    (_ : Function.Injective data) : Code α Value where
  encode a := encode (data a)
  decode stream :=
    let (b, stream) : β × _ := decode stream
    (Classical.epsilon fun a => data a = b, stream)

/-- A natural number is written in base `base`, least significant digit first. Each digit is
preceded by `true`, meaning "a digit follows", and the end by `false`. -/
@[reducible] noncomputable def digits (base : ℕ) [NeZero base] [Code Bool Value]
    [Code (Fin base) Value] : Code ℕ Value where
  encode n := ((List.range (Nat.log base n + 1)).flatMap
    fun i => encode true ++ encode (Fin.ofNat base (n / base ^ i))) ++ encode false
  decode stream :=
    -- The first `k` digits, each with the `true` before it, and the stream after them.
    let digits (k : ℕ) := decodeMany (α := Bool × Fin base) k stream
    -- Whether another digit follows the first `k`.
    let follows (k : ℕ) : Bool := (decode (α := Bool) (digits k).2).1
    -- The number of digits: the first `k` not followed by another digit.
    let count := open Classical in if h : ∃ k, follows k = false then Nat.find h else 0
    let (pairs, rest) := digits count
    let n := (pairs.map (·.2)).foldr (fun digit n => base * n + digit) 0
    -- Skip the final `false`.
    (n, (decode (α := Bool) rest).2)

/-- A natural number is written in binary, on any tape with a code for bits. -/
noncomputable instance (priority := low) nat [Code Bool Value] : Code ℕ Value :=
  letI : Code (Fin 2) Value :=
    ⟨fun digit => encode (digit = 1 : Bool), fun stream =>
      let (bit, stream) : Bool × _ := decode stream
      (if bit then 1 else 0, stream)⟩
  digits 2

/-- `nat`, specialized to integer tapes: a natural number is written as a single integer. -/
instance singleIntCell : Code ℕ ℤ where
  encode n := [n]
  decode stream := ((stream 0).toNat, fun i => stream (i + 1))

/-- A Boolean is written as `1` for `true` and `0` for `false`. -/
instance (priority := low) bool [Code ℕ Value] : Code Bool Value where
  encode bit := encode (if bit then (1 : ℕ) else 0)
  decode stream :=
    let (n, stream) : ℕ × _ := decode stream
    (n != 0, stream)

/-- A sum is written as `false` then the left value, or `true` then the right value. -/
instance sum [Code Bool Value] [Code α Value] [Code β Value] : Code (α ⊕ β) Value where
  encode
    | .inl a => encode false ++ encode a
    | .inr b => encode true ++ encode b
  decode stream :=
    let (isRight, stream) : Bool × _ := decode stream
    if isRight then
      let (b, stream) : β × _ := decode stream
      (.inr b, stream)
    else
      let (a, stream) : α × _ := decode stream
      (.inl a, stream)

/-- An optional value is written as a list of length `0` or `1`. -/
instance option [Code (List α) Value] : Code (Option α) Value where
  encode o := encode o.toList
  decode stream :=
    let (list, stream) : List α × _ := decode stream
    (list.head?, stream)

/-- An integer is written as a sign bit (`true` if negative), then its absolute value. -/
instance (priority := low) int [Code Bool Value] [Code ℕ Value] : Code ℤ Value where
  encode z := encode (decide (z < 0)) ++ encode z.natAbs
  decode stream :=
    let (isNeg, stream) : Bool × _ := decode stream
    let (mag, stream) : ℕ × _ := decode stream
    (if isNeg then -(mag : ℤ) else (mag : ℤ), stream)

/-- A rational number is written as its numerator, then its denominator. -/
instance (priority := low) rat [Code ℤ Value] [Code ℕ Value] : Code ℚ Value where
  encode q := encode q.num ++ encode q.den
  decode stream :=
    let (num, stream) : ℤ × _ := decode stream
    let (den, stream) : ℕ × _ := decode stream
    (mkRat num den, stream)

end Code

/-- How inputs are written to a tape, and how outputs are read from it. -/
structure TapeCoding (Input Output Address Value : Type*) where
  /-- The tape holding an input. -/
  encode : Input → Tape Address Value
  /-- The output held by a tape. Note that the tape could also contain other things. -/
  decode : Tape Address Value → Output

/-- The standard tape coding: the input is written from cell `0`, followed by blanks (`default`),
and the output is read from just after the input. -/
def TapeCoding.standard {Input Output Address Value : Type*} [Code Input Value] [Code Output Value]
    [NatCast Address] [DecidableEq Address] [Inhabited Value] :
    TapeCoding Input Output Address Value where
  encode input := (Code.encode input).zipIdx.foldr (fun (value, i) tape => tape.write i value)
    ⟨fun _ => default⟩
  decode tape := (Code.decode (Code.decode (α := Input) fun i => tape.read i).2).1

end Formalgo
