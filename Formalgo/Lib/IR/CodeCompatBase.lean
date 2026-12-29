import Formalgo.Core.Code
import Formalgo.Core.WordRAM

/-!
# Stream Encoding Compatibility Between `ℕ` and `BitVec w` (`Formalgo/Lib/IR/CodeCompat`)

LLM-generated; not checked by a human.

Bridges Formalgo's `Code α ℕ` (used by `AlgoIR` abstract input/output streams) and
`Code α (BitVec w)` (used by `tdWordRAM`).

When `1 ≤ w` and every natural number in `Code.encode (Value := ℕ) a` is `< 2 ^ w`:
- Each `n : ℕ` encodes on `BitVec w` as the 3-word packet `[1, BitVec.ofNat w n, 0]`.
- `Code.decode` round-trips cleanly back to `(a, rest)` for every standard Formalgo type
  (`ℕ`, `Prod`, `Sigma`, `List`, `α → β`, `Set α`, `SimpleGraph α`, `Digraph α`).

Algorithm authors never need to interact with `Code.digits (2 ^ w)` or `BitVec` encodings.
-/

namespace Formalgo.Lib.IR

/-- Encode a single `ℕ` as its 3-word `BitVec w` packet `[1, BitVec.ofNat w n, 0]`. -/
def wordPacket (w n : ℕ) : List (BitVec w) :=
  [1, BitVec.ofNat w n, 0]

/-- Encode a stream of naturals as concatenated 3-word `BitVec w` packets. -/
def encodeWordStream (w : ℕ) (xs : List ℕ) : List (BitVec w) :=
  xs.flatMap (wordPacket w)

theorem encodeWordStream_length (w : ℕ) (xs : List ℕ) :
    (encodeWordStream w xs).length = 3 * xs.length := by
  induction xs with
  | nil => simp [encodeWordStream]
  | cons x xs ih =>
      simp only [encodeWordStream, List.flatMap_cons, List.length_append, wordPacket,
        List.length_cons, List.length_nil] at ih ⊢
      omega

theorem encodeWordStream_append (w : ℕ) (xs ys : List ℕ) :
    encodeWordStream w (xs ++ ys) = encodeWordStream w xs ++ encodeWordStream w ys := by
  simp [encodeWordStream]

/-- Prepend a finite list `xs` onto an infinite stream `rest`. -/
def prependStream {V : Type*} (xs : List V) (rest : ℕ → V) : ℕ → V :=
  fun i => if h : i < xs.length then xs[i] else rest (i - xs.length)

@[simp] theorem prependStream_nil {V : Type*} (rest : ℕ → V) :
    prependStream [] rest = rest := by
  funext i; simp [prependStream]

theorem prependStream_append {V : Type*} (xs ys : List V) (rest : ℕ → V) :
    prependStream (xs ++ ys) rest = prependStream xs (prependStream ys rest) := by
  funext i
  simp only [prependStream, List.length_append]
  by_cases h1 : i < xs.length
  · have h2 : i < xs.length + ys.length := by omega
    simp [h1, h2, List.getElem_append_left h1]
  · by_cases h2 : i < xs.length + ys.length
    · have h3 : i - xs.length < ys.length := by omega
      simp [h1, h2, h3, List.getElem_append_right (Nat.not_lt.mp h1)]
    · have h3 : ¬ (i - xs.length < ys.length) := by omega
      have hsub : i - xs.length - ys.length = i - (xs.length + ys.length) := by omega
      simp [h1, h2, h3, hsub]

/-- A type `α` whose `Code α (BitVec w)` encoding matches `encodeWordStream w (Code.encode a)`
and decodes back cleanly whenever all naturals in `Code.encode a` fit in `w` bits (`1 ≤ w`). -/
class WordCodeCompat (α : Type*) [Code α ℕ] [∀ w, Code α (BitVec w)] : Prop where
  encode_eq : ∀ (w : ℕ) (a : α), 1 ≤ w →
    (∀ n ∈ Code.encode (Value := ℕ) a, n < 2 ^ w) →
    Code.encode (Value := BitVec w) a = encodeWordStream w (Code.encode (Value := ℕ) a)
  decode_prepend : ∀ (w : ℕ) (a : α) (rest : ℕ → BitVec w), 1 ≤ w →
    (∀ n ∈ Code.encode (Value := ℕ) a, n < 2 ^ w) →
    Code.decode (α := α) (prependStream (Code.encode (Value := BitVec w) a) rest) = (a, rest)

private theorem nat_one_ne_zero_bv {w : ℕ} (hw : 1 ≤ w) : (1 : BitVec w) ≠ 0 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  have hpow : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h1' : (1 : BitVec w).toNat = 1 := by
    change (BitVec.ofNat w 1).toNat = 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]
  have h0' : (0 : BitVec w).toNat = 0 := by simp
  omega

private theorem encode_nat_bv {w n : ℕ} (hn : n < 2 ^ w) :
    Code.encode (Value := BitVec w) n = [1, BitVec.ofNat w n, 0] := by
  have hlog : Nat.log (2 ^ w) n = 0 := Nat.log_eq_zero_iff.mpr (.inl hn)
  have hbv : BitVec.ofFin (Fin.ofNat (2 ^ w) n) = BitVec.ofNat w n := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt hn]
  change ((List.range (Nat.log (2 ^ w) n + 1)).flatMap
    fun i => [if true then (1 : BitVec w) else 0] ++
      [BitVec.ofFin (Fin.ofNat (2 ^ w) (n / (2 ^ w) ^ i))]) ++
      [if false then (1 : BitVec w) else 0] = _
  rw [hlog]
  simp

/-- Base instance: `ℕ` with `Code.value` (for `ℕ`) and `WordRAM.code w` (for `BitVec w`). -/
instance WordCodeCompat.nat : WordCodeCompat ℕ where
  encode_eq w n _ hn := by
    have hlt : n < 2 ^ w := hn n (by simp [Code.encode])
    rw [encode_nat_bv hlt]
    simp [Code.encode, encodeWordStream, wordPacket]
  decode_prepend w n rest hw hn := by
    classical
    have hlt : n < 2 ^ w := hn n (by simp [Code.encode])
    rw [encode_nat_bv hlt]
    let s := prependStream ([1, BitVec.ofNat w n, 0] : List (BitVec w)) rest
    have hs0 : s 0 = 1 := rfl
    have hs1 : s 1 = BitVec.ofNat w n := rfl
    have hs2 : s 2 = 0 := rfl
    have hs3 : ∀ i, s (i + 3) = rest i := fun i => by
      simp [s, prependStream]
    have h1ne0 : ((1 : BitVec w) != 0) = true := bne_iff_ne.mpr (nat_one_ne_zero_bv hw)
    letI cBool : Code Bool (BitVec w) := ⟨fun bit => [if bit then 1 else 0], fun stream =>
      (stream 0 != 0, fun i => stream (i + 1))⟩
    letI cFin : Code (Fin (2 ^ w)) (BitVec w) := ⟨fun digit => [.ofFin digit], fun stream =>
      ((stream 0).toFin, fun i => stream (i + 1))⟩
    have hf0 : ((Code.decodeMany (α := Bool × Fin (2 ^ w)) 0 s).2 0 != 0) = true := by
      change (s 0 != 0) = true
      rw [hs0]; exact h1ne0
    have hf1 : ((Code.decodeMany (α := Bool × Fin (2 ^ w)) 1 s).2 0 != 0) = false := by
      change (s (0 + 1 + 1) != 0) = false
      rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, hs2]; simp
    have hex : ∃ k, ((Code.decodeMany (α := Bool × Fin (2 ^ w)) k s).2 0 != 0) = false :=
      ⟨1, hf1⟩
    have hfind : Nat.find hex = 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨hf1, fun m hm => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0; rw [hf0]; decide
    unfold Code.decode WordRAM.code Code.digits
    dsimp only
    rw [show prependStream [1, BitVec.ofNat w n, 0] rest = s from rfl, dif_pos hex, hfind]
    have hval : (BitVec.ofNat w n).toNat = n := by
      simp [Nat.mod_eq_of_lt hlt]
    apply Prod.ext
    · change 2 ^ w * 0 + (s (0 + 1)).toNat = n
      rw [show (0 + 1 : ℕ) = 1 by rfl, hs1, hval]; omega
    · funext i
      change s (i + 1 + 1 + 1) = rest i
      rw [show i + 1 + 1 + 1 = i + 3 by omega, hs3]

instance WordCodeCompat.prod {α β : Type*} [Code α ℕ] [Code β ℕ]
    [∀ w, Code α (BitVec w)] [∀ w, Code β (BitVec w)]
    [WordCodeCompat α] [WordCodeCompat β] : WordCodeCompat (α × β) where
  encode_eq w p hw hp := by
    have h1 : ∀ n ∈ Code.encode (Value := ℕ) p.1, n < 2 ^ w :=
      fun n hn => hp n (List.mem_append_left _ hn)
    have h2 : ∀ n ∈ Code.encode (Value := ℕ) p.2, n < 2 ^ w :=
      fun n hn => hp n (List.mem_append_right _ hn)
    change Code.encode (Value := BitVec w) p.1 ++ Code.encode (Value := BitVec w) p.2 =
      encodeWordStream w (Code.encode (Value := ℕ) p.1 ++ Code.encode (Value := ℕ) p.2)
    rw [encodeWordStream_append, WordCodeCompat.encode_eq w p.1 hw h1,
      WordCodeCompat.encode_eq w p.2 hw h2]
  decode_prepend w p rest hw hp := by
    rcases p with ⟨a, b⟩
    have h1 : ∀ n ∈ Code.encode (Value := ℕ) a, n < 2 ^ w :=
      fun n hn => hp n (List.mem_append_left _ hn)
    have h2 : ∀ n ∈ Code.encode (Value := ℕ) b, n < 2 ^ w :=
      fun n hn => hp n (List.mem_append_right _ hn)
    change ((Code.decode (α := α) (prependStream
        (Code.encode (Value := BitVec w) a ++ Code.encode (Value := BitVec w) b) rest)).1,
      (Code.decode (α := β) (Code.decode (α := α) (prependStream
        (Code.encode (Value := BitVec w) a ++ Code.encode (Value := BitVec w) b) rest)).2).1) |>
      fun pair => (pair, (Code.decode (α := β) (Code.decode (α := α) (prependStream
        (Code.encode (Value := BitVec w) a ++ Code.encode (Value := BitVec w) b) rest)).2).2) =
      ((a, b), rest)
    rw [prependStream_append, WordCodeCompat.decode_prepend (α := α) w a _ hw h1,
      WordCodeCompat.decode_prepend (α := β) w b rest hw h2]

instance WordCodeCompat.sigma {α : Type*} {β : α → Type*}
    [Code α ℕ] [∀ a, Code (β a) ℕ]
    [∀ w, Code α (BitVec w)] [∀ w a, Code (β a) (BitVec w)]
    [WordCodeCompat α] [∀ a, WordCodeCompat (β a)] : WordCodeCompat (Σ a, β a) where
  encode_eq w p hw hp := by
    have h1 : ∀ n ∈ Code.encode (Value := ℕ) p.1, n < 2 ^ w :=
      fun n hn => hp n (List.mem_append_left _ hn)
    have h2 : ∀ n ∈ Code.encode (Value := ℕ) p.2, n < 2 ^ w :=
      fun n hn => hp n (List.mem_append_right _ hn)
    change Code.encode (Value := BitVec w) p.1 ++ Code.encode (Value := BitVec w) p.2 =
      encodeWordStream w (Code.encode (Value := ℕ) p.1 ++ Code.encode (Value := ℕ) p.2)
    rw [encodeWordStream_append, WordCodeCompat.encode_eq w p.1 hw h1,
      WordCodeCompat.encode_eq w p.2 hw h2]
  decode_prepend w p rest hw hp := by
    rcases p with ⟨a, b⟩
    have h1 : ∀ n ∈ Code.encode (Value := ℕ) a, n < 2 ^ w :=
      fun n hn => hp n (List.mem_append_left _ hn)
    have h2 : ∀ n ∈ Code.encode (Value := ℕ) b, n < 2 ^ w :=
      fun n hn => hp n (List.mem_append_right _ hn)
    have hd1 := WordCodeCompat.decode_prepend (α := α) w a
      (prependStream (Code.encode (Value := BitVec w) b) rest) hw h1
    have hd2 := WordCodeCompat.decode_prepend (α := β a) w b rest hw h2
    change (let x := Code.decode (α := α) (prependStream
          (Code.encode (Value := BitVec w) a ++ Code.encode (Value := BitVec w) b) rest)
        let y := Code.decode (α := β x.1) x.2
        (Sigma.mk x.1 y.1, y.2)) = (Sigma.mk a b, rest)
    rw [prependStream_append, hd1]
    dsimp only
    rw [hd2]

private theorem decodeMany_prepend {α : Type*} [Code α ℕ] [∀ w, Code α (BitVec w)]
    [WordCodeCompat α] (w : ℕ) (xs : List α) (rest : ℕ → BitVec w) (hw : 1 ≤ w)
    (hxs : ∀ x ∈ xs, ∀ n ∈ Code.encode (Value := ℕ) x, n < 2 ^ w) :
    Code.decodeMany (α := α) xs.length
      (prependStream (xs.flatMap (Code.encode (Value := BitVec w))) rest) = (xs, rest) := by
  induction xs with
  | nil => simp [Code.decodeMany]
  | cons x xs ih =>
      simp only [List.length_cons, List.flatMap_cons, Code.decodeMany]
      rw [prependStream_append,
        WordCodeCompat.decode_prepend (α := α) w x _ hw (hxs x List.mem_cons_self)]
      dsimp only
      rw [ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))]

instance WordCodeCompat.list {α : Type*} [Code α ℕ] [∀ w, Code α (BitVec w)]
    [WordCodeCompat α] : WordCodeCompat (List α) where
  encode_eq w xs hw hxs := by
    have hlen : xs.length < 2 ^ w :=
      hxs xs.length (List.mem_append_left _ (by simp [Code.encode]))
    have hmem : ∀ x ∈ xs, ∀ n ∈ Code.encode (Value := ℕ) x, n < 2 ^ w := fun x hx n hn =>
      hxs n (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, hn⟩))
    change Code.encode (Value := BitVec w) xs.length ++
        xs.flatMap (Code.encode (Value := BitVec w)) =
      encodeWordStream w (Code.encode (Value := ℕ) xs.length ++
        xs.flatMap (Code.encode (Value := ℕ)))
    rw [encodeWordStream_append,
      WordCodeCompat.encode_eq (α := ℕ) w xs.length hw (by simpa [Code.encode] using hlen)]
    congr 1
    induction xs with
    | nil => simp [encodeWordStream]
    | cons x rest ih =>
        simp only [List.flatMap_cons, encodeWordStream_append]
        rw [WordCodeCompat.encode_eq (α := α) w x hw (hmem x List.mem_cons_self),
          ih (fun y hy => by
            rcases List.mem_append.mp hy with h | h
            · have hyEq : y = rest.length := by simpa [Code.encode] using h
              rw [hyEq]; exact lt_of_le_of_lt (Nat.le_succ _) hlen
            · rcases List.mem_flatMap.mp h with ⟨a, ha, hna⟩
              exact hmem a (List.mem_cons_of_mem x ha) y hna)
            (Nat.lt_of_succ_lt hlen)
            (fun a ha => hmem a (List.mem_cons_of_mem x ha))]
  decode_prepend w xs rest hw hxs := by
    have hlen : xs.length < 2 ^ w :=
      hxs xs.length (List.mem_append_left _ (by simp [Code.encode]))
    have hmem : ∀ x ∈ xs, ∀ n ∈ Code.encode (Value := ℕ) x, n < 2 ^ w := fun x hx n hn =>
      hxs n (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, hn⟩))
    have hdLen := WordCodeCompat.decode_prepend (α := ℕ) w xs.length
      (prependStream (xs.flatMap (Code.encode (Value := BitVec w))) rest) hw
      (by simpa [Code.encode] using hlen)
    change (let x := Code.decode (α := ℕ) (prependStream
          (Code.encode (Value := BitVec w) xs.length ++
            xs.flatMap (Code.encode (Value := BitVec w))) rest)
        Code.decodeMany (α := α) x.1 x.2) = (xs, rest)
    rw [prependStream_append, hdLen]
    exact decodeMany_prepend w xs rest hw hmem

/-- `Code.ofInj` preserves `WordCodeCompat`. -/
theorem WordCodeCompat.ofInj {α β : Type*} [Nonempty α] [Code β ℕ] [∀ w, Code β (BitVec w)]
    [WordCodeCompat β] (data : α → β) (hinj : Function.Injective data) :
    letI : Code α ℕ := Code.ofInj data hinj
    letI : ∀ w, Code α (BitVec w) := fun _ => Code.ofInj data hinj
    WordCodeCompat α := by
  letI : Code α ℕ := Code.ofInj data hinj
  letI : ∀ w, Code α (BitVec w) := fun _ => Code.ofInj data hinj
  refine ⟨fun w a hw ha => ?_, fun w a rest hw ha => ?_⟩
  · exact WordCodeCompat.encode_eq (α := β) w (data a) hw ha
  · have hd := WordCodeCompat.decode_prepend (α := β) w (data a) rest hw ha
    change (let x := (Code.decode (α := β)
              (prependStream (Code.encode (Value := BitVec w) (data a)) rest))
          (Classical.epsilon (fun y => data y = x.1), x.2)) = (a, rest)
    dsimp only
    rw [hd]
    congr 1
    exact hinj (Classical.epsilon_spec (p := fun y => data y = data a) ⟨a, rfl⟩)

/-- Labels `α → β` over a finite linear order preserve `WordCodeCompat`. -/
instance WordCodeCompat.labels {α β : Type*} [Finite α] [LinearOrder α] [Inhabited β]
    [Code (List β) ℕ] [∀ w, Code (List β) (BitVec w)] [WordCodeCompat (List β)] :
    WordCodeCompat (α → β) where
  encode_eq w f hw hf :=
    WordCodeCompat.encode_eq (α := List β) w
      ((Set.finite_univ.toFinset : Finset α).sort.map f) hw hf
  decode_prepend w f rest hw hf := by
    let vals : List β := (Set.finite_univ.toFinset : Finset α).sort.map f
    have hd := WordCodeCompat.decode_prepend (α := List β) w vals rest hw hf
    change (let x := (Code.decode (α := List β)
              (prependStream (Code.encode (Value := BitVec w) vals) rest))
          (fun a => x.1.getD (Code.position a) default, x.2)) = (f, rest)
    dsimp only
    rw [hd]
    refine Prod.ext ?_ rfl
    funext a
    have hmem : a ∈ (Set.finite_univ.toFinset : Finset α).sort := by
      simp [Finset.mem_sort]
    have hlt : Code.position a < (Set.finite_univ.toFinset : Finset α).sort.length :=
      List.idxOf_lt_length_of_mem hmem
    have hget : ((Set.finite_univ.toFinset : Finset α).sort)[Code.position a] = a :=
      List.getElem_idxOf hlt
    simp [vals, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, hget]

private theorem encode_set_eq {α V : Type*} [Finite α] [LinearOrder α] [Code ℕ V] (s : Set α) :
    Code.encode (Value := V) s =
      Code.encode (Value := V) (s.toFinite.toFinset.sort.map Code.position) := rfl

private theorem decode_set_eq {α V : Type*} [Finite α] [LinearOrder α] [Code ℕ V]
    (stream : ℕ → V) :
    Code.decode (α := Set α) stream =
      ({a | Code.position a ∈ (Code.decode (α := List ℕ) stream).1},
       (Code.decode (α := List ℕ) stream).2) := rfl

/-- Sets over a finite linear order preserve `WordCodeCompat`. -/
instance WordCodeCompat.set {α : Type*} [Finite α] [LinearOrder α] :
    WordCodeCompat (Set α) where
  encode_eq w s hw hs := by
    rw [encode_set_eq (V := ℕ) s] at hs
    rw [encode_set_eq (V := BitVec w) s, encode_set_eq (V := ℕ) s]
    exact WordCodeCompat.encode_eq (α := List ℕ) w _ hw hs
  decode_prepend w s rest hw hs := by
    rw [encode_set_eq (V := ℕ) s] at hs
    have hd := WordCodeCompat.decode_prepend (α := List ℕ) w
      (s.toFinite.toFinset.sort.map Code.position) rest hw hs
    rw [encode_set_eq (V := BitVec w) s, decode_set_eq (V := BitVec w), hd]
    refine Prod.ext ?_ rfl
    ext a
    simp only [Set.mem_setOf_eq, List.mem_map, Finset.mem_sort, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨b, hb, hpos⟩
      have hmemA : a ∈ (Set.finite_univ.toFinset : Finset α).sort := by simp [Finset.mem_sort]
      have hmemB : b ∈ (Set.finite_univ.toFinset : Finset α).sort := by simp [Finset.mem_sort]
      have hltA := List.idxOf_lt_length_of_mem hmemA
      have hltB := List.idxOf_lt_length_of_mem hmemB
      have heq : b = a := by
        have h1 := List.getElem_idxOf hltB
        have h2 := List.getElem_idxOf hltA
        change _[Code.position b] = b at h1
        change _[Code.position a] = a at h2
        rw [← h1, ← h2]
        congr 1
      rwa [← heq]
    · intro ha
      exact ⟨a, ha, rfl⟩

/-- `Bool` preserves `WordCodeCompat`. -/
instance WordCodeCompat.bool : WordCodeCompat Bool where
  encode_eq w b hw hb := by
    have hn : ∀ n ∈ Code.encode (Value := ℕ) (if b then (1 : ℕ) else 0), n < 2 ^ w := hb
    exact WordCodeCompat.encode_eq (α := ℕ) w (if b then (1 : ℕ) else 0) hw hn
  decode_prepend w b rest hw hb := by
    have hn : ∀ n ∈ Code.encode (Value := ℕ) (if b then (1 : ℕ) else 0), n < 2 ^ w := hb
    have hd := WordCodeCompat.decode_prepend (α := ℕ) w (if b then (1 : ℕ) else 0) rest hw hn
    have hdec : Code.decode (α := Bool) (prependStream
        (Code.encode (Value := BitVec w) b) rest) =
      let x := Code.decode (α := ℕ)
        (prependStream (Code.encode (Value := BitVec w) (if b then (1 : ℕ) else 0)) rest)
      (x.1 != 0, x.2) := rfl
    rw [hdec, hd]
    cases b <;> rfl

/-- `Option α` preserves `WordCodeCompat`. -/
instance WordCodeCompat.option {α : Type*} [Code α ℕ] [∀ w, Code α (BitVec w)]
    [WordCodeCompat α] : WordCodeCompat (Option α) where
  encode_eq w o hw ho :=
    WordCodeCompat.encode_eq (α := List α) w o.toList hw ho
  decode_prepend w o rest hw ho := by
    have hd := WordCodeCompat.decode_prepend (α := List α) w o.toList rest hw ho
    have hdec : Code.decode (α := Option α) (prependStream
        (Code.encode (Value := BitVec w) o) rest) =
      let x := Code.decode (α := List α)
        (prependStream (Code.encode (Value := BitVec w) o.toList) rest)
      (x.1.head?, x.2) := rfl
    rw [hdec, hd]
    cases o <;> rfl

/-- `α ⊕ β` preserves `WordCodeCompat`. -/
instance WordCodeCompat.sum {α β : Type*} [Code α ℕ] [Code β ℕ]
    [∀ w, Code α (BitVec w)] [∀ w, Code β (BitVec w)]
    [WordCodeCompat α] [WordCodeCompat β] : WordCodeCompat (α ⊕ β) where
  encode_eq w s hw hs := by
    cases s with
    | inl a =>
      have h1 : ∀ n ∈ Code.encode (Value := ℕ) false, n < 2 ^ w :=
        fun n hn => hs n (List.mem_append_left _ hn)
      have h2 : ∀ n ∈ Code.encode (Value := ℕ) a, n < 2 ^ w :=
        fun n hn => hs n (List.mem_append_right _ hn)
      change Code.encode (Value := BitVec w) false ++ Code.encode (Value := BitVec w) a =
        encodeWordStream w (Code.encode (Value := ℕ) false ++ Code.encode (Value := ℕ) a)
      rw [encodeWordStream_append, WordCodeCompat.encode_eq w false hw h1,
        WordCodeCompat.encode_eq w a hw h2]
    | inr b =>
      have h1 : ∀ n ∈ Code.encode (Value := ℕ) true, n < 2 ^ w :=
        fun n hn => hs n (List.mem_append_left _ hn)
      have h2 : ∀ n ∈ Code.encode (Value := ℕ) b, n < 2 ^ w :=
        fun n hn => hs n (List.mem_append_right _ hn)
      change Code.encode (Value := BitVec w) true ++ Code.encode (Value := BitVec w) b =
        encodeWordStream w (Code.encode (Value := ℕ) true ++ Code.encode (Value := ℕ) b)
      rw [encodeWordStream_append, WordCodeCompat.encode_eq w true hw h1,
        WordCodeCompat.encode_eq w b hw h2]
  decode_prepend w s rest hw hs := by
    cases s with
    | inl a =>
      have h1 : ∀ n ∈ Code.encode (Value := ℕ) false, n < 2 ^ w :=
        fun n hn => hs n (List.mem_append_left _ hn)
      have h2 : ∀ n ∈ Code.encode (Value := ℕ) a, n < 2 ^ w :=
        fun n hn => hs n (List.mem_append_right _ hn)
      have hd1 := WordCodeCompat.decode_prepend (α := Bool) w false
        (prependStream (Code.encode (Value := BitVec w) a) rest) hw h1
      have hd2 := WordCodeCompat.decode_prepend (α := α) w a rest hw h2
      have hdec : Code.decode (α := α ⊕ β) (prependStream
          (Code.encode (Value := BitVec w) (Sum.inl a : α ⊕ β)) rest) =
        let x := Code.decode (α := Bool) (prependStream
          (Code.encode (Value := BitVec w) false ++ Code.encode (Value := BitVec w) a) rest)
        if x.1 then
          let y := Code.decode (α := β) x.2
          (Sum.inr y.1, y.2)
        else
          let y := Code.decode (α := α) x.2
          (Sum.inl y.1, y.2) := rfl
      rw [hdec, prependStream_append, hd1]
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      rw [hd2]
      rfl
    | inr b =>
      have h1 : ∀ n ∈ Code.encode (Value := ℕ) true, n < 2 ^ w :=
        fun n hn => hs n (List.mem_append_left _ hn)
      have h2 : ∀ n ∈ Code.encode (Value := ℕ) b, n < 2 ^ w :=
        fun n hn => hs n (List.mem_append_right _ hn)
      have hd1 := WordCodeCompat.decode_prepend (α := Bool) w true
        (prependStream (Code.encode (Value := BitVec w) b) rest) hw h1
      have hd2 := WordCodeCompat.decode_prepend (α := β) w b rest hw h2
      have hdec : Code.decode (α := α ⊕ β) (prependStream
          (Code.encode (Value := BitVec w) (Sum.inr b : α ⊕ β)) rest) =
        let x := Code.decode (α := Bool) (prependStream
          (Code.encode (Value := BitVec w) true ++ Code.encode (Value := BitVec w) b) rest)
        if x.1 then
          let y := Code.decode (α := β) x.2
          (Sum.inr y.1, y.2)
        else
          let y := Code.decode (α := α) x.2
          (Sum.inl y.1, y.2) := rfl
      rw [hdec, prependStream_append, hd1]
      dsimp only [↓reduceIte]
      rw [hd2]
      rfl

/-- `ℤ` preserves `WordCodeCompat`. -/
instance WordCodeCompat.int : WordCodeCompat ℤ where
  encode_eq w z hw hz := by
    have h1 : ∀ n ∈ Code.encode (Value := ℕ) (decide (z < 0)), n < 2 ^ w :=
      fun n hn => hz n (List.mem_append_left _ hn)
    have h2 : ∀ n ∈ Code.encode (Value := ℕ) z.natAbs, n < 2 ^ w :=
      fun n hn => hz n (List.mem_append_right _ hn)
    change Code.encode (Value := BitVec w) (decide (z < 0)) ++
        Code.encode (Value := BitVec w) z.natAbs =
      encodeWordStream w (Code.encode (Value := ℕ) (decide (z < 0)) ++
        Code.encode (Value := ℕ) z.natAbs)
    rw [encodeWordStream_append, WordCodeCompat.encode_eq w (decide (z < 0)) hw h1,
      WordCodeCompat.encode_eq w z.natAbs hw h2]
  decode_prepend w z rest hw hz := by
    have h1 : ∀ n ∈ Code.encode (Value := ℕ) (decide (z < 0)), n < 2 ^ w :=
      fun n hn => hz n (List.mem_append_left _ hn)
    have h2 : ∀ n ∈ Code.encode (Value := ℕ) z.natAbs, n < 2 ^ w :=
      fun n hn => hz n (List.mem_append_right _ hn)
    have hd1 := WordCodeCompat.decode_prepend (α := Bool) w (decide (z < 0))
      (prependStream (Code.encode (Value := BitVec w) z.natAbs) rest) hw h1
    have hd2 := WordCodeCompat.decode_prepend (α := ℕ) w z.natAbs rest hw h2
    have hdec : Code.decode (α := ℤ) (prependStream (Code.encode (Value := BitVec w) z) rest) =
      let x := Code.decode (α := Bool) (prependStream
        (Code.encode (Value := BitVec w) (decide (z < 0)) ++
          Code.encode (Value := BitVec w) z.natAbs) rest)
      let y := Code.decode (α := ℕ) x.2
      (if x.1 then -(y.1 : ℤ) else (y.1 : ℤ), y.2) := rfl
    rw [hdec, prependStream_append, hd1]
    dsimp only
    rw [hd2]
    dsimp only
    refine Prod.ext ?_ rfl
    by_cases hneg : z < 0
    · simp only [decide_eq_true hneg, ↓reduceIte]; omega
    · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]; omega

/-- `ℚ` preserves `WordCodeCompat`. -/
instance WordCodeCompat.rat : WordCodeCompat ℚ where
  encode_eq w q hw hq := by
    have h1 : ∀ n ∈ Code.encode (Value := ℕ) q.num, n < 2 ^ w :=
      fun n hn => hq n (List.mem_append_left _ hn)
    have h2 : ∀ n ∈ Code.encode (Value := ℕ) q.den, n < 2 ^ w :=
      fun n hn => hq n (List.mem_append_right _ hn)
    change Code.encode (Value := BitVec w) q.num ++ Code.encode (Value := BitVec w) q.den =
      encodeWordStream w (Code.encode (Value := ℕ) q.num ++ Code.encode (Value := ℕ) q.den)
    rw [encodeWordStream_append, WordCodeCompat.encode_eq w q.num hw h1,
      WordCodeCompat.encode_eq w q.den hw h2]
  decode_prepend w q rest hw hq := by
    have h1 : ∀ n ∈ Code.encode (Value := ℕ) q.num, n < 2 ^ w :=
      fun n hn => hq n (List.mem_append_left _ hn)
    have h2 : ∀ n ∈ Code.encode (Value := ℕ) q.den, n < 2 ^ w :=
      fun n hn => hq n (List.mem_append_right _ hn)
    have hd1 := WordCodeCompat.decode_prepend (α := ℤ) w q.num
      (prependStream (Code.encode (Value := BitVec w) q.den) rest) hw h1
    have hd2 := WordCodeCompat.decode_prepend (α := ℕ) w q.den rest hw h2
    have hdec : Code.decode (α := ℚ) (prependStream (Code.encode (Value := BitVec w) q) rest) =
      let x := Code.decode (α := ℤ) (prependStream
        (Code.encode (Value := BitVec w) q.num ++ Code.encode (Value := BitVec w) q.den) rest)
      let y := Code.decode (α := ℕ) x.2
      (mkRat x.1 y.1, y.2) := rfl
    rw [hdec, prependStream_append, hd1]
    dsimp only
    rw [hd2]
    dsimp only
    refine Prod.ext ?_ rfl
    exact Rat.mkRat_self q

end Formalgo.Lib.IR
