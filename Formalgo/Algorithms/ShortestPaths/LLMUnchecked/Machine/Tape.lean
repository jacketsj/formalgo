import Formalgo.Core.TDWordRAM
import Formalgo.Core.Code

set_option linter.all false

/-!
# Tapes of the word RAM

LLM-generated; not checked by a human.

When every number fits in a word, the word RAM code of a value is its code over natural numbers
with each number `v` written as `[1, v, 0]`; decoding reads it back.
-/

namespace Formalgo.Algorithms.ShortestPaths.LLMUnchecked

open Code

/-- A number written as words: `[1, v, 0]`. -/
def triple (w v : ℕ) : List (BitVec w) := [1, BitVec.ofNat w v, 0]

/-- Numbers written as words. -/
def triples (w : ℕ) (l : List ℕ) : List (BitVec w) := l.flatMap (triple w)

@[simp] theorem length_triples (w : ℕ) (l : List ℕ) : (triples w l).length = 3 * l.length := by
  induction l <;> simp_all [triples, triple]; omega

/-! ### Decoding numbers in base `b` with markers -/

section Digits

variable {V : Type*} {b : ℕ} [cb : Code Bool V] [cf : Code (Fin b) V]
  {bit : V → Bool} {dig : V → Fin b}

theorem decode_pair (hb : ∀ s : ℕ → V, cb.decode s = (bit (s 0), fun i => s (i + 1)))
    (hf : ∀ s : ℕ → V, cf.decode s = (dig (s 0), fun i => s (i + 1))) (s : ℕ → V) :
    (Code.decode s : (Bool × Fin b) × (ℕ → V)) = ((bit (s 0), dig (s 1)), fun i => s (i + 2)) := by
  simp [Code.decode, hb, hf]

theorem decodeMany_pair (hb : ∀ s : ℕ → V, cb.decode s = (bit (s 0), fun i => s (i + 1)))
    (hf : ∀ s : ℕ → V, cf.decode s = (dig (s 0), fun i => s (i + 1))) (k : ℕ) (s : ℕ → V) :
    (Code.decodeMany (α := Bool × Fin b) k s).2 = fun i => s (i + 2 * k) := by
  induction k generalizing s with
  | zero => simp [Code.decodeMany]
  | succ k ih =>
    simp only [Code.decodeMany, decode_pair hb hf, ih]
    funext i; congr 1

theorem decode_digits_single [NeZero b] (hb : ∀ s : ℕ → V, cb.decode s = (bit (s 0), fun i => s
    (i + 1)))
    (hf : ∀ s : ℕ → V, cf.decode s = (dig (s 0), fun i => s (i + 1))) (s : ℕ → V)
    (h0 : bit (s 0) = true) (h2 : bit (s 2) = false) :
    (Code.digits b).decode s = ((dig (s 1)).val, fun i => s (i + 3)) := by
  have hstep : ∀ k, ((Code.decode (α := Bool) (Code.decodeMany (α := Bool × Fin b) k s).2).1) =
      bit (s (2 * k)) := by
    intro k; rw [decodeMany_pair hb hf, hb]; simp
  have hex : ∃ k, (Code.decode (α := Bool) (Code.decodeMany (α := Bool × Fin b) k s).2).1 =
      false := ⟨1, by rw [hstep]; simpa using h2⟩
  have hfind : Nat.find hex = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨by rw [hstep]; simpa using h2, fun n hn => ?_⟩
    obtain rfl : n = 0 := by omega
    rw [hstep]; simp [h0]
  unfold Code.digits
  simp only []
  rw [dif_pos hex, hfind]
  simp [Code.decodeMany, decode_pair hb hf, hb]

end Digits

/-! ### Numbers as words -/

section Word

variable {w : ℕ}

theorem one_ne_zero_bitVec (hw : 0 < w) : (1 : BitVec w) ≠ 0 := by
  intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_one hw] at this

theorem encode_nat_word (_hw : 0 < w) {v : ℕ} (hv : v < 2 ^ w) :
    (Code.encode v : List (BitVec w)) = triple w v := by
  have hlog : Nat.log (2 ^ w) v = 0 := Nat.log_eq_zero_iff.2 (.inl hv)
  simp [Code.encode, hlog, triple]

theorem decode_nat_word (hw : 0 < w) {v : ℕ} (hv : v < 2 ^ w) (s : ℕ → BitVec w)
    (h0 : s 0 = 1) (h1 : s 1 = BitVec.ofNat w v) (h2 : s 2 = 0) :
    (Code.decode s : ℕ × (ℕ → BitVec w)) = (v, fun i => s (i + 3)) := by
  have := decode_digits_single (V := BitVec w) (b := 2 ^ w)
    (cb := ⟨fun bit => [if bit then 1 else 0], fun stream => (stream 0 != 0, fun i => stream
        (i + 1))⟩)
    (cf := ⟨fun digit => [.ofFin digit], fun stream => ((stream 0).toFin, fun i => stream (i + 1))⟩)
    (bit := fun x => x != 0) (dig := BitVec.toFin) (fun _ => rfl) (fun _ => rfl) s
    (by simp [h0, Nat.pos_iff_ne_zero.1 hw]) (by simp [h2])
  refine this.trans ?_
  simp [h1, Nat.mod_eq_of_lt hv]

end Word

/-! ### Layout of codes -/

section Layout

variable {α β : Type*} [Code α ℕ] [∀ w, Code α (BitVec w)] [Code β ℕ] [∀ w, Code β (BitVec w)]

/-- The code of `x` over natural numbers. -/
def ncode (x : α) : List ℕ := Code.encode x

/-- The code of `x` with `w`-bit words. -/
def wcode (w : ℕ) (x : α) : List (BitVec w) := Code.encode x

theorem ncode_nat (v : ℕ) : ncode v = [v] := rfl
omit [(w : ℕ) → Code α (BitVec w)] [(w : ℕ) → Code β (BitVec w)] in
theorem ncode_prod (a : α) (b : β) : ncode (a, b) = ncode a ++ ncode b := rfl
omit [(w : ℕ) → Code α (BitVec w)] in
theorem ncode_list (l : List α) : ncode l = l.length :: l.flatMap ncode := rfl
omit [Code α ℕ] [Code β ℕ] in
theorem wcode_prod (w : ℕ) (a : α) (b : β) : wcode w (a, b) = wcode w a ++ wcode w b := rfl
omit [Code α ℕ] in
theorem wcode_list (w : ℕ) (l : List α) :
    wcode w l = wcode w l.length ++ l.flatMap (wcode w) := rfl

omit [Code α ℕ] [(w : ℕ) → Code α (BitVec w)] [Code β ℕ] [(w : ℕ) → Code β (BitVec w)] in
theorem decode_prod {V : Type*} [Code α V] [Code β V] (s : ℕ → V) :
    (Code.decode s : (α × β) × _) =
      (((Code.decode s : α × _).1, (Code.decode (Code.decode s : α × _).2 : β × _).1),
        (Code.decode (Code.decode s : α × _).2 : β × _).2) := rfl

omit [Code α ℕ] [(w : ℕ) → Code α (BitVec w)] in
theorem decode_list {V : Type*} [Code ℕ V] [Code α V] (s : ℕ → V) :
    (Code.decode s : List α × _) =
      Code.decodeMany (Code.decode s : ℕ × _).1 (Code.decode s : ℕ × _).2 := rfl

/-- Every number in the code of `x` is below `2 ^ w`. -/
def Fits (w : ℕ) (x : α) : Prop := ∀ v ∈ ncode x, v < 2 ^ w

/-- With `w`-bit words, `x` is written as its numbers, each as `[1, v, 0]`. -/
def Layout (x : α) : Prop := ∀ w, 0 < w → Fits w x → wcode w x = triples w (ncode x)

/-- `s` starts with `E`. -/
def StartsWith {V : Type*} (s : ℕ → V) (E : List V) : Prop := ∀ i (h : i < E.length), s i = E[i]

/-- Decoding a stream that starts with the word code of `x` gives `x`, and moves past it. -/
def ReadsBack (x : α) : Prop :=
  ∀ w, 0 < w → Fits w x → ∀ s : ℕ → BitVec w, StartsWith s (wcode w x) →
    (Code.decode s : α × _) = (x, fun i => s (i + (wcode w x).length))

/-- Decoding a stream that starts with the word code of `x` moves past it. -/
def Skips (x : α) : Prop :=
  ∀ w, 0 < w → Fits w x → ∀ s : ℕ → BitVec w, StartsWith s (wcode w x) →
    (Code.decode s : α × _).2 = fun i => s (i + (wcode w x).length)

theorem ReadsBack.skips {x : α} (h : ReadsBack x) : Skips x :=
  fun w hw hf s hs => by rw [h w hw hf s hs]

theorem triples_append (w : ℕ) (a b : List ℕ) :
    triples w (a ++ b) = triples w a ++ triples w b := by
  simp [triples]

theorem StartsWith.append_left {V : Type*} {s : ℕ → V} {a b : List V}
    (h : StartsWith s (a ++ b)) : StartsWith s a := fun i hi => by
  rw [h i (by simp; omega), List.getElem_append_left hi]

theorem StartsWith.append_right {V : Type*} {s : ℕ → V} {a b : List V}
    (h : StartsWith s (a ++ b)) : StartsWith (fun i => s (i + a.length)) b := fun i hi => by
  simp only
  rw [h (i + a.length) (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem fits_nat {w v : ℕ} : Fits w v ↔ v < 2 ^ w := by
  simp [Fits, ncode_nat]

omit [(w : ℕ) → Code α (BitVec w)] [(w : ℕ) → Code β (BitVec w)] in
theorem fits_prod {w : ℕ} {a : α} {b : β} : Fits w (a, b) ↔ Fits w a ∧ Fits w b := by
  simp [Fits, ncode_prod, or_imp, forall_and]

omit [(w : ℕ) → Code α (BitVec w)] in
theorem fits_list {w : ℕ} {l : List α} :
    Fits w l ↔ l.length < 2 ^ w ∧ ∀ a ∈ l, Fits w a := by
  simp only [Fits, ncode_list, List.mem_cons, List.mem_flatMap]
  constructor
  · intro h
    exact ⟨h _ (.inl rfl), fun a ha v hv => h v (.inr ⟨a, ha, hv⟩)⟩
  · rintro ⟨hl, ha⟩ v (rfl | ⟨a, hmem, hv⟩)
    · exact hl
    · exact ha a hmem v hv

theorem layout_nat (v : ℕ) : Layout v := fun w hw hf => by
  rw [fits_nat] at hf
  rw [wcode, encode_nat_word hw hf, ncode_nat]
  simp [triples]

theorem Layout.prod {a : α} {b : β} (ha : Layout a) (hb : Layout b) : Layout (a, b) :=
  fun w hw hf => by
    rw [fits_prod] at hf
    rw [wcode_prod, ncode_prod, ha w hw hf.1, hb w hw hf.2, triples_append]

theorem layout_list {l : List α} (h : ∀ a ∈ l, Layout a) : Layout l := fun w hw hf => by
  rw [fits_list] at hf
  rw [wcode_list, ncode_list, layout_nat _ w hw (fits_nat.2 hf.1), ← List.singleton_append,
    triples_append, ncode_nat]
  congr 1
  induction l with
  | nil => simp [triples]
  | cons a l ih =>
    simp only [List.flatMap_cons, triples_append]
    rw [h a (by simp) w hw (hf.2 a (by simp))]
    congr 1
    exact ih (fun a ha => h a (by simp [ha])) ⟨by simp at hf; omega,
      fun a ha => hf.2 a (by simp [ha])⟩

theorem readsBack_nat (v : ℕ) : ReadsBack v := fun w hw hf s hs => by
  rw [fits_nat] at hf
  have hc : wcode w v = triple w v := encode_nat_word hw hf
  rw [hc] at hs ⊢
  exact decode_nat_word hw hf s (hs 0 (by simp [triple])) (hs 1 (by simp [triple]))
    (hs 2 (by simp [triple]))

theorem ReadsBack.prod {a : α} {b : β} (ha : ReadsBack a) (hb : ReadsBack b) :
    ReadsBack (a, b) := fun w hw hf s hs => by
  rw [fits_prod] at hf
  rw [wcode_prod] at hs ⊢
  have h₁ := ha w hw hf.1 s hs.append_left
  have h₂ := hb w hw hf.2 _ hs.append_right
  rw [decode_prod, h₁]; simp only; rw [h₂, List.length_append]
  refine Prod.ext rfl ?_; funext i; simp only; congr 1; omega

theorem Skips.prod {a : α} {b : β} (ha : Skips a) (hb : Skips b) :
    Skips (a, b) := fun w hw hf s hs => by
  rw [fits_prod] at hf
  rw [wcode_prod] at hs ⊢
  have h₁ := ha w hw hf.1 s hs.append_left
  have h₂ := hb w hw hf.2 _ hs.append_right
  rw [decode_prod, h₁, h₂, List.length_append]
  funext i; congr 1; omega

theorem readsBack_list {l : List α} (h : ∀ a ∈ l, ReadsBack a) : ReadsBack l :=
  fun w hw hf s hs => by
  rw [fits_list] at hf
  rw [wcode_list] at hs ⊢
  have h₁ := readsBack_nat l.length w hw (fits_nat.2 hf.1) s hs.append_left
  have key : ∀ (l : List α) (s : ℕ → BitVec w), (∀ a ∈ l, ReadsBack a) → (∀ a ∈ l, Fits w a) →
      StartsWith s (l.flatMap (wcode w)) →
      Code.decodeMany l.length s = (l, fun i => s (i + (l.flatMap (wcode w)).length)) := by
    intro l
    induction l with
    | nil => intro s _ _ _; simp [Code.decodeMany]
    | cons a l ih =>
      intro s hr hfi hs
      simp only [List.flatMap_cons] at hs
      have ha := hr a (by simp) w hw (hfi a (by simp)) s hs.append_left
      have hl := ih _ (fun b hb => hr b (by simp [hb])) (fun b hb => hfi b (by simp [hb]))
        hs.append_right
      simp only [List.length_cons, Code.decodeMany, ha, hl, List.flatMap_cons, List.length_append]
      congr 1; funext i; congr 1; omega
  rw [decode_list, h₁]
  simp only
  rw [key l _ h hf.2 hs.append_right, List.length_append]
  congr 1; funext i; congr 1; omega

end Layout

/-! ### The standard tape coding with words -/

section Standard

variable {w : ℕ}

theorem Tape.read_write {A V : Type*} [DecidableEq A] (t : Tape A V) (x : A) (v : V) (a : A) :
    (t.write x v).read a = if a = x then v else t.read a := rfl

theorem read_foldr_zipIdx (L : List (BitVec w)) (k : ℕ) (hk : k + L.length ≤ 2 ^ w)
    (a : BitVec w) :
    ((L.zipIdx k).foldr (fun (p : BitVec w × ℕ) tape => tape.write (p.2 : BitVec w) p.1)
      (⟨fun _ => default⟩ : Tape (BitVec w) (BitVec w))).read a =
      if k ≤ a.toNat then L.getD (a.toNat - k) default else default := by
  induction L generalizing k with
  | nil => simp
  | cons v L ih =>
    simp only [List.zipIdx_cons, List.foldr_cons]
    rw [Tape.read_write, ih (k + 1) (by simp at hk; omega)]
    have hk' : k < 2 ^ w := by simp at hk; omega
    by_cases ha : a = (k : BitVec w)
    · subst ha
      simp [BitVec.natCast_eq_ofNat, Nat.mod_eq_of_lt hk']
    · have : a.toNat ≠ k := by
        intro h; apply ha; apply BitVec.eq_of_toNat_eq
        simp [BitVec.natCast_eq_ofNat, h, Nat.mod_eq_of_lt hk']
      simp only [ha, if_false]
      by_cases hle : k + 1 ≤ a.toNat
      · rw [if_pos hle, if_pos (by omega),
          show a.toNat - k = (a.toNat - (k + 1)) + 1 by omega]
        simp
      · rw [if_neg hle, if_neg (by omega)]

theorem standard_encode_read {I O : Type*} [Code I (BitVec w)] [Code O (BitVec w)] (x : I)
    (hlen : (Code.encode x : List (BitVec w)).length ≤ 2 ^ w) (a : BitVec w) :
    ((TapeCoding.standard : TapeCoding I O (BitVec w) (BitVec w)).encode x).read a =
      (Code.encode x : List (BitVec w)).getD a.toNat default := by
  have := read_foldr_zipIdx (Code.encode x : List (BitVec w)) 0 (by simpa using hlen) a
  simpa [TapeCoding.standard] using this

theorem standard_decode {I O : Type*} [Code I ℕ] [∀ w, Code I (BitVec w)] [Code O ℕ]
    [∀ w, Code O (BitVec w)] (hw : 0 < w) {x : I} {y : O} (hx : Skips x) (hy : ReadsBack y)
    (hfx : Fits w x) (hfy : Fits w y) (T : Tape (BitVec w) (BitVec w))
    (hT : ∀ i (h : i < (wcode w x ++ wcode w y).length),
      T.read (BitVec.ofNat w i) = (wcode w x ++ wcode w y)[i]) :
    (TapeCoding.standard : TapeCoding I O (BitVec w) (BitVec w)).decode T = y := by
  have hs : StartsWith (fun i : ℕ => T.read (i : BitVec w)) (wcode w x ++ wcode w y) :=
    fun i hi => by simp only [BitVec.natCast_eq_ofNat]; exact hT i hi
  have h₁ := hx w hw hfx _ hs.append_left
  simp only [TapeCoding.standard]
  rw [h₁, hy w hw hfy _ hs.append_right]

end Standard

end Formalgo.Algorithms.ShortestPaths.LLMUnchecked
