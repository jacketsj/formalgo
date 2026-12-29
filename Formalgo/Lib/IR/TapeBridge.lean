import Formalgo.Lib.IR.CodeCompat
import Formalgo.Core.Algorithm

/-!
# Standard tape I/O for a compiled execution

LLM-generated; not checked by a human.

Only this bridge needs to know the physical layout of the input and output packets.
-/

namespace Formalgo.Lib.IR.TapeBridge

variable {w : ℕ}

private def Starts (s : ℕ → BitVec w) (xs : List (BitVec w)) : Prop :=
  ∀ i (hi : i < xs.length), s i = xs[i]

private theorem prepend {s : ℕ → BitVec w} {xs : List (BitVec w)} (h : Starts s xs) :
    s = prependStream xs (fun i => s (xs.length + i)) := by
  funext i
  unfold prependStream
  split
  · exact h i ‹_›
  · congr 1
    omega

private theorem packet_cons (s : ℕ → BitVec w) (x : ℕ) (xs : List ℕ) :
    Starts s (encodeWordStream w (x :: xs)) ↔
    (s 0 = 1 ∧ s 1 = BitVec.ofNat w x ∧ s 2 = 0) ∧
      Starts (fun i => s (3 + i)) (encodeWordStream w xs) := by
  change Starts s (1 :: BitVec.ofNat w x :: 0 :: encodeWordStream w xs) ↔ _
  constructor
  · intro h
    refine ⟨⟨h 0 (by simp), h 1 (by simp), h 2 (by simp)⟩, fun i hi => ?_⟩
    dsimp only
    rw [Nat.add_comm]
    exact h (i + 3) (by simp; omega)
  · rintro ⟨⟨h₀, h₁, h₂⟩, ht⟩ i hi
    match i with
    | 0 => exact h₀
    | 1 => exact h₁
    | 2 => exact h₂
    | i + 3 =>
      have hh := ht i (by simp at hi; omega)
      dsimp only at hh
      rwa [Nat.add_comm 3 i] at hh

private theorem packets (xs : List ℕ) (s : ℕ → BitVec w) :
    Starts s (encodeWordStream w xs) ↔
    ∀ i (hi : i < xs.length), s (3 * i) = 1 ∧
      s (3 * i + 1) = BitVec.ofNat w xs[i] ∧ s (3 * i + 2) = 0 := by
  induction xs generalizing s with
  | nil => simp [Starts, encodeWordStream]
  | cons x xs ih =>
    rw [packet_cons, ih]
    constructor
    · rintro ⟨h, ht⟩ (_ | i) hi
      · exact h
      · simpa only [List.getElem_cons_succ, Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using ht i (by simpa using hi)
    · intro h
      refine ⟨h 0 (by simp), fun i hi => ?_⟩
      have hv := h (i + 1) (by simpa using hi)
      rw [List.getElem_cons_succ] at hv
      simpa only [Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hv

private theorem zipRead (xs : List (BitVec w)) (a i : ℕ)
    (ha : a ≤ i) (hs : a + xs.length ≤ 2 ^ w) (hi : i < 2 ^ w) :
    ((xs.zipIdx a).foldr (fun (v, j) t => t.write (BitVec.ofNat w j) v)
      (⟨fun _ => 0⟩ : Tape (BitVec w) (BitVec w))).read (BitVec.ofNat w i) =
        (xs[i - a]?).getD 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.foldr_cons]
    by_cases h : i = a
    · subst i
      simp [Tape.write]
    have hne : BitVec.ofNat w i ≠ BitVec.ofNat w a := by
      intro he
      have := congrArg BitVec.toNat he
      simp [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show a < 2 ^ w by omega), h] at this
    have ht := ih (a + 1) (by omega) (by simp at hs; omega)
    simp only [Tape.write, if_neg hne] at ht ⊢
    rw [ht, show i - a = i - (a + 1) + 1 by omega, List.getElem?_cons_succ]

variable {Input Output : Type*} [Code Input ℕ] [∀ w, Code Input (BitVec w)]
    [WordCodeCompat Input] [Code Output ℕ] [∀ w, Code Output (BitVec w)]
    [WordCodeCompat Output]

private theorem readPrefix (a : Input) (s : ℕ → BitVec w) (hw : 1 ≤ w)
    (hb : ∀ n ∈ Code.encode (Value := ℕ) a, n < 2 ^ w)
    (hp : Starts s (encodeWordStream w (Code.encode (Value := ℕ) a))) :
    Code.decode (α := Input) s =
      (a, fun i => s (3 * (Code.encode (Value := ℕ) a).length + i)) := by
  rw [← WordCodeCompat.encode_eq w a hw hb] at hp
  refine (congrArg (Code.decode (α := Input)) (prepend hp)).trans ?_
  rw [WordCodeCompat.decode_prepend w a _ hw hb, WordCodeCompat.encode_eq w a hw hb,
    encodeWordStream_length]

omit [∀ w, Code Input (BitVec w)] [WordCodeCompat Input] in
private theorem pairBound (x : Input)
    (hx : ∀ n ∈ Code.encode (Value := ℕ) x, n < 2 ^ w) :
    ∀ n ∈ Code.encode (Value := ℕ) (w, x), n < 2 ^ w := by
  intro n hn
  change n ∈ w :: Code.encode (Value := ℕ) x at hn
  rcases List.mem_cons.mp hn with rfl | h
  · exact Nat.lt_two_pow_self
  · exact hx n h

/-- The physical tape used by the standard TD calling convention. -/
noncomputable def initial (w : ℕ) (x : Input) : Tape (BitVec w) (BitVec w) :=
  (TapeCoding.standard (Output := ℕ)).encode (w, x)

private theorem initialRead (x : Input) (hw : 1 ≤ w)
    (hx : ∀ n ∈ Code.encode (Value := ℕ) x, n < 2 ^ w)
    (hsize : 3 + 3 * (Code.encode (Value := ℕ) x).length ≤ 2 ^ w)
    (i : ℕ) (hi : i < 2 ^ w) :
    (initial w x).read (BitVec.ofNat w i) =
      ((encodeWordStream w (w :: Code.encode (Value := ℕ) x))[i]?).getD 0 := by
  have he := WordCodeCompat.encode_eq w (w, x) hw (pairBound x hx)
  change Code.encode (Value := BitVec w) (w, x) =
    encodeWordStream w (w :: Code.encode (Value := ℕ) x) at he
  rw [← he]
  exact zipRead _ 0 i (Nat.zero_le _) (by
    rw [he, encodeWordStream_length, List.length_cons]; omega) hi

/-- Read the header and payload and check that the rest of the tape is blank. -/
theorem prepare (x : Input) (hw : 1 ≤ w)
    (hx : ∀ n ∈ Code.encode (Value := ℕ) x, n < 2 ^ w)
    {size : ℕ} (hl : 3 + 3 * (Code.encode (Value := ℕ) x).length ≤ size)
    (hu : size ≤ 2 ^ w) :
    ∃ t : ℕ → ℕ, (t 0 = 1 ∧ t 1 = w ∧ t 2 = 0) ∧
      (∀ i (hi : i < (Code.encode (Value := ℕ) x).length),
        t (3 + 3 * i) = 1 ∧ t (3 + 3 * i + 1) = (Code.encode (Value := ℕ) x)[i] ∧
        t (3 + 3 * i + 2) = 0) ∧
      (∀ i < size, (initial w x).read (BitVec.ofNat w i) = BitVec.ofNat w (t i)) ∧
      (∀ i, size ≤ i → i < 2 ^ w → (initial w x).read (BitVec.ofNat w i) = 0) := by
  let s := fun i => (initial w x).read (BitVec.ofNat w i)
  have hread := initialRead x hw hx (hl.trans hu)
  have h : Starts s (encodeWordStream w (w :: Code.encode (Value := ℕ) x)) := by
    intro i hi
    have hi' := hi
    rw [encodeWordStream_length, List.length_cons] at hi'
    unfold s
    rw [hread i (by omega), List.getElem?_eq_getElem hi, Option.getD_some]
  obtain ⟨⟨h₀, h₁, h₂⟩, ht⟩ := (packet_cons _ _ _).mp h
  have hsmall : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  refine ⟨fun i => (s i).toNat, ?_, ?_, fun i _ => by simp [s], ?_⟩
  · simp [h₀, h₁, h₂, Nat.mod_eq_of_lt (Nat.lt_two_pow_self (n := w)),
      Nat.mod_eq_of_lt hsmall]
  · intro i hi
    obtain ⟨a, b, c⟩ := (packets _ _).mp ht i hi
    have hv := hx _ (List.getElem_mem hi)
    simp only [← Nat.add_assoc] at a b c
    simp [a, b, c, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hsmall]
  · intro i hi hi'
    rw [hread i hi', List.getElem?_eq_none (by
      rw [encodeWordStream_length, List.length_cons]; omega)]
    rfl

/-- Preserving the input prefix and writing output packets after it suffices to decode. -/
theorem finish (x : Input) (y : Output) (hw : 1 ≤ w)
    (hx : ∀ n ∈ Code.encode (Value := ℕ) x, n < 2 ^ w)
    (hy : ∀ n ∈ Code.encode (Value := ℕ) y, n < 2 ^ w)
    (pt : Tape (BitVec w) (BitVec w))
    {size : ℕ} (hl : 3 + 3 * (Code.encode (Value := ℕ) x).length +
      3 * (Code.encode (Value := ℕ) y).length ≤ size) (hu : size ≤ 2 ^ w)
    {t t' : ℕ → ℕ}
    (hin : ∀ i < size, (initial w x).read (BitVec.ofNat w i) = BitVec.ofNat w (t i))
    (hout : ∀ i < size, pt.read (BitVec.ofNat w i) = BitVec.ofNat w (t' i))
    (hpre : ∀ i < 3 + 3 * (Code.encode (Value := ℕ) x).length, t' i = t i)
    (hpost : ∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
      let base := 3 + 3 * (Code.encode (Value := ℕ) x).length
      t' (base + 3 * j) = 1 ∧ t' (base + 3 * j + 1) = (Code.encode (Value := ℕ) y)[j] ∧
      t' (base + 3 * j + 2) = 0) :
    (TapeCoding.standard (Input := ℕ × Input)).decode pt = y := by
  let s := fun i => pt.read (BitVec.ofNat w i)
  have hp : Starts s (encodeWordStream w (w :: Code.encode (Value := ℕ) x)) := by
    intro i hi
    have hi' := hi
    rw [encodeWordStream_length, List.length_cons] at hi'
    unfold s
    rw [hout i (by omega), hpre i (by omega), ← hin i (by omega),
      initialRead x hw hx (by omega) i (by omega), List.getElem?_eq_getElem hi, Option.getD_some]
  let base := 3 + 3 * (Code.encode (Value := ℕ) x).length
  have hq : Starts (fun i => s (base + i)) (encodeWordStream w (Code.encode (Value := ℕ) y)) := by
    apply (packets _ _).mpr
    intro j hj
    obtain ⟨h₀, h₁, h₂⟩ := hpost j hj
    dsimp only [s, base]
    rw [← Nat.add_assoc, ← Nat.add_assoc, hout _ (by omega), hout _ (by omega),
      hout _ (by omega), h₀, h₁, h₂]
    simp
  have h := readPrefix (w, x) s hw (pairBound x hx) hp
  have hlen : 3 * (Code.encode (Value := ℕ) (w, x)).length = base := by
    change 3 * ((Code.encode (Value := ℕ) x).length + 1) = base
    unfold base
    omega
  change (Code.decode (Code.decode (α := ℕ × Input) s).2).1 = y
  rw [h, hlen]
  exact congrArg Prod.fst (readPrefix y _ hw hy hq)

end Formalgo.Lib.IR.TapeBridge
