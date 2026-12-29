import BlockFlow.Word.Applications.High.WideBisect
import BlockFlow.MaxFlow.Public.WriteBits
import BlockFlow.MaxFlow.Public.WriteConstants
import BlockFlow.MaxFlow.Public.ReadScan
import Engine.Tabulate
import Engine.Iterate

/-!
# WP7b: Small-word binary-bank serialization, wide-to-wide transfer, and output readout

Provides the four small-word `VerifiedRegion`s connecting Stage 0, Stage 1 VM, Stage 2 VM,
and Stage 3 readout for `THigh`, `TKCommodity`, and `TKMultiflow`:

1. **`encodeBaseRegion`:** serializes `(h : ParsedHigh, bs : CircuitStore)` to its exact
   `Code.encode (Value := ℕ) (h, bs)` stream in `O(|Code.encode (h, bs)| + 1)` time.
2. **`seedStage1BankRegion`:** builds `MachineKit.Wide.seed L1 T1 (Code.encode inp1)` directly
   in binary (Protocol Rule 6: the 7 power-of-two seed words are written via `power_digit`
   without ever computing `2^b` as a small word!) in `O((T1 + 1) * (L1 + 1)^2)` time.
3. **`readStage1MetaRegion` + `seedStage2BankRegion`:** reads Stage 1's 7 small metadata
   words (`okFlag, a_num, b_num, lenA1, lenA2, lenB1, lenB2`) clamped to `(1, capAB, m, n)`
   in `O(L1 + 1)` time, and builds `MachineKit.Wide.seed L2 T2 (Code.encode inp2)` by writing
   the Stage 2 prefix (with 7 power-of-two slots) and copying the `L1`-bit candidate arrays
   directly bit-by-bit into `L2`-bit slots (`L1 ≤ L2`). Every candidate word is
   UNCONDITIONALLY `< 2^L1` on EVERY tape (good or bad)!
4. **`readStage2OutputRegion`:** reads `Word.Output` from Stage 2's output bank via
   `MaxFlow.Public.Read.scanRegion` with polynomial cap `capOut`, recovering `highStage2Fn`
   exactly whenever Stage 2 halts with valid words `≤ capOut`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.High

open Engine Engine.Library Engine.FixedGrid Engine.Wide
open MachineKit.Control MachineKit.Portable MachineKit.Wide
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications.Circuit BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program
open BlockFlow.MaxFlow.Public

/-! ## 1. Exact `Code.encode` serializer for `ParsedHigh × CircuitStore` -/

abbrev BasePair := ParsedHigh × CircuitStore

def baseCodeLen (x : BasePair) : ℕ :=
  let h := x.1
  let bs := x.2
  13 + (1 + 10 * h.2.2.2.1.length) + (1 + 2 * h.2.2.2.2.1.length) + (1 + h.2.2.2.2.2.length) +
    1 + (1 + 3 * bs.2.1.length) + (1 + 6 * bs.2.2.length)

def edgeField (e : ParsedEdge) (r : ℕ) : ℕ :=
  if r = 0 then e.1.1
  else if r = 1 then e.1.2
  else if r = 2 then e.2.1.1.1
  else if r = 3 then e.2.1.1.2
  else if r = 4 then e.2.1.2.1.1
  else if r = 5 then e.2.1.2.1.2
  else if r = 6 then e.2.1.2.2.1
  else if r = 7 then e.2.1.2.2.2
  else if r = 8 then e.2.2.1
  else e.2.2.2

def blockEntryField (b : ℕ × ℕ × ℕ) (r : ℕ) : ℕ :=
  if r = 0 then b.1
  else if r = 1 then b.2.1
  else b.2.2

def ratRowField (g : Applications.Circuit.Precision.Rational.RatRow) (r : ℕ) : ℕ :=
  if r = 0 then g.1
  else if r = 1 then g.2.1
  else if r = 2 then g.2.2.1
  else if r = 3 then g.2.2.2.1.1
  else if r = 4 then g.2.2.2.1.2
  else g.2.2.2.2

def baseCodeCell (x : BasePair) (i : ℕ) : ℕ :=
  let h := x.1
  let bs := x.2
  let ne := h.2.2.2.1.length
  let nd := h.2.2.2.2.1.length
  let nb := h.2.2.2.2.2.length
  let ncb := bs.2.1.length
  let offE := 13
  let offD := offE + 1 + 10 * ne
  let offB := offD + 1 + 2 * nd
  let offQ := offB + 1 + nb
  let offCB := offQ + 1
  let offCG := offCB + 1 + 3 * ncb
  if i < 13 then
    if i = 0 then h.1.1.1
    else if i = 1 then h.1.1.2.1
    else if i = 2 then h.1.1.2.2.1
    else if i = 3 then h.1.1.2.2.2
    else if i = 4 then h.1.2.1
    else if i = 5 then h.1.2.2.1
    else if i = 6 then h.1.2.2.2
    else if i = 7 then h.2.1.1
    else if i = 8 then h.2.1.2.1
    else if i = 9 then h.2.1.2.2
    else if i = 10 then h.2.2.1.1
    else if i = 11 then h.2.2.1.2.1
    else h.2.2.1.2.2
  else if i < offD then
    if i = offE then ne
    else
      let u := i - (offE + 1)
      edgeField (h.2.2.2.1.getD (u / 10) default) (u % 10)
  else if i < offB then
    if i = offD then nd
    else
      let u := i - (offD + 1)
      let p := h.2.2.2.2.1.getD (u / 2) default
      if u % 2 = 0 then p.1 else p.2
  else if i < offQ then
    if i = offB then nb
    else h.2.2.2.2.2.getD (i - (offB + 1)) 0
  else if i = offQ then bs.1
  else if i < offCG then
    if i = offCB then ncb
    else
      let u := i - (offCB + 1)
      blockEntryField (bs.2.1.getD (u / 3) default) (u % 3)
  else
    if i = offCG then bs.2.2.length
    else
      let u := i - (offCG + 1)
      ratRowField (bs.2.2.getD (u / 6) default) (u % 6)

private theorem flatMap_const_len {α : Type} (xs : List α) (f : α → List ℕ) (c : ℕ)
    (h : ∀ a ∈ xs, (f a).length = c) :
    (xs.flatMap f).length = c * xs.length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (List.mem_cons_self), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    ring

private theorem flatMap_getElem_stride {α : Type} [Inhabited α] (xs : List α) (f : α → List ℕ)
    (c : ℕ) (hc : 0 < c) (h : ∀ a ∈ xs, (f a).length = c)
    (u : ℕ) (hu : u < (xs.flatMap f).length) :
    (xs.flatMap f)[u] = (f (xs.getD (u / c) default))[u % c]?.getD 0 := by
  induction xs generalizing u with
  | nil => simp at hu
  | cons a tl ih =>
    have hfa : (f a).length = c := h a (List.mem_cons_self)
    simp only [List.flatMap_cons]
    by_cases hlt : u < c
    · have hlt' : u < (f a).length := hfa.symm ▸ hlt
      rw [List.getElem_append_left hlt']
      rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      simp [List.getElem?_eq_getElem hlt']
    · have hge : (f a).length ≤ u := hfa.symm ▸ Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have hsub : u - (f a).length = u - c := by rw [hfa]
      have hu' : u - c < (tl.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append, hfa] at hu; omega
      have hih := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (u - c) hu'
      have hdiv : u / c = (u - c) / c + 1 := by
        have hle : c ≤ u := Nat.le_of_not_lt hlt
        conv_lhs => rw [← Nat.sub_add_cancel hle]
        rw [Nat.add_div_right _ hc]
      have hmod : u % c = (u - c) % c := by
        have hle : c ≤ u := Nat.le_of_not_lt hlt
        conv_lhs => rw [← Nat.sub_add_cancel hle]
        rw [Nat.add_mod_right]
      simp only [hsub, hdiv, hmod]
      exact hih

private theorem code_encode_parsedEdge (e : ParsedEdge) :
    Code.encode (Value := ℕ) e =
      [e.1.1, e.1.2, e.2.1.1.1, e.2.1.1.2, e.2.1.2.1.1, e.2.1.2.1.2,
       e.2.1.2.2.1, e.2.1.2.2.2, e.2.2.1, e.2.2.2] := by
  rcases e with ⟨⟨a, b⟩, ⟨⟨l1, l2⟩, ⟨u1, u2⟩, ⟨s1, s2⟩⟩, ⟨g, c⟩⟩
  rfl

private theorem code_encode_parts (p : FixedGrid.Parts) :
    Code.encode (Value := ℕ) p = [p.1, p.2] := by
  rcases p with ⟨a, b⟩; rfl

private theorem code_encode_blockEntry (b : ℕ × ℕ × ℕ) :
    Code.encode (Value := ℕ) b = [b.1, b.2.1, b.2.2] := by
  rcases b with ⟨a, c, d⟩; rfl

private theorem code_encode_ratRow (g : Applications.Circuit.Precision.Rational.RatRow) :
    Code.encode (Value := ℕ) g = [g.1, g.2.1, g.2.2.1, g.2.2.2.1.1, g.2.2.2.1.2, g.2.2.2.2] := by
  rcases g with ⟨o, a, b, ⟨⟨n1, n2⟩, d⟩⟩; rfl

private theorem code_encode_basePair_eq (x : BasePair) :
    Code.encode (Value := ℕ) x =
      [x.1.1.1.1, x.1.1.1.2.1, x.1.1.1.2.2.1, x.1.1.1.2.2.2,
       x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2,
       x.1.2.1.1, x.1.2.1.2.1, x.1.2.1.2.2,
       x.1.2.2.1.1, x.1.2.2.1.2.1, x.1.2.2.1.2.2] ++
      (x.1.2.2.2.1.length :: x.1.2.2.2.1.flatMap (Code.encode (Value := ℕ))) ++
      (x.1.2.2.2.2.1.length :: x.1.2.2.2.2.1.flatMap (Code.encode (Value := ℕ))) ++
      (x.1.2.2.2.2.2.length :: x.1.2.2.2.2.2) ++
      [x.2.1] ++
      (x.2.2.1.length :: x.2.2.1.flatMap (Code.encode (Value := ℕ))) ++
      (x.2.2.2.length :: x.2.2.2.flatMap (Code.encode (Value := ℕ))) := by
  rcases x with ⟨⟨⟨⟨n, m, J, K⟩, ⟨U, eps, del⟩⟩, ⟨p, lo, hi⟩, ⟨sMax, deg, ar⟩, es, ds, bs⟩,
    ⟨Q, bRows, gRows⟩⟩
  change ((([n] ++ ([m] ++ ([J] ++ [K]))) ++ ([U] ++ ([eps] ++ [del]))) ++
      (([p] ++ ([lo] ++ [hi])) ++ (([sMax] ++ ([deg] ++ [ar])) ++
      ((es.length :: es.flatMap (Code.encode (Value := ℕ))) ++
      ((ds.length :: ds.flatMap (Code.encode (Value := ℕ))) ++
      (bs.length :: bs.flatMap (fun v : ℕ => [v]))))))) ++
    ([Q] ++ ((bRows.length :: bRows.flatMap (Code.encode (Value := ℕ))) ++
      (gRows.length :: gRows.flatMap (Code.encode (Value := ℕ))))) = _
  have hbs : bs.flatMap (fun v : ℕ => [v]) = bs := by simp
  rw [hbs]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem baseCodeLen_eq (x : BasePair) :
    baseCodeLen x = (Code.encode (Value := ℕ) x).length := by
  rw [code_encode_basePair_eq]
  have he : (x.1.2.2.2.1.flatMap (Code.encode (Value := ℕ))).length = 10 * x.1.2.2.2.1.length :=
    flatMap_const_len _ _ 10 (fun e _ => by rw [code_encode_parsedEdge]; rfl)
  have hd : (x.1.2.2.2.2.1.flatMap (Code.encode (Value := ℕ))).length = 2 * x.1.2.2.2.2.1.length :=
    flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl)
  have hcb : (x.2.2.1.flatMap (Code.encode (Value := ℕ))).length = 3 * x.2.2.1.length :=
    flatMap_const_len _ _ 3 (fun b _ => by rw [code_encode_blockEntry]; rfl)
  have hcg : (x.2.2.2.flatMap (Code.encode (Value := ℕ))).length = 6 * x.2.2.2.length :=
    flatMap_const_len _ _ 6 (fun g _ => by rw [code_encode_ratRow]; rfl)
  simp only [baseCodeLen, List.length_append, List.length_cons, List.length_nil, he, hd, hcb, hcg]
  omega

theorem encodeBase_exact (x : BasePair) :
    (List.range (baseCodeLen x)).map (baseCodeCell x) = Code.encode (Value := ℕ) x := by
  have hlen : (Code.encode (Value := ℕ) x).length = baseCodeLen x := (baseCodeLen_eq x).symm
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    have hi : i < baseCodeLen x := by simpa using h1
    set s0 := [x.1.1.1.1, x.1.1.1.2.1, x.1.1.1.2.2.1, x.1.1.1.2.2.2,
               x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2,
               x.1.2.1.1, x.1.2.1.2.1, x.1.2.1.2.2,
               x.1.2.2.1.1, x.1.2.2.1.2.1, x.1.2.2.1.2.2]
    set s1 := x.1.2.2.2.1.length :: x.1.2.2.2.1.flatMap (Code.encode (Value := ℕ))
    set s2 := x.1.2.2.2.2.1.length :: x.1.2.2.2.2.1.flatMap (Code.encode (Value := ℕ))
    set s3 := x.1.2.2.2.2.2.length :: x.1.2.2.2.2.2
    set s4 := [x.2.1]
    set s5 := x.2.2.1.length :: x.2.2.1.flatMap (Code.encode (Value := ℕ))
    set s6 := x.2.2.2.length :: x.2.2.2.flatMap (Code.encode (Value := ℕ))
    have hs0 : s0.length = 13 := rfl
    have hs1 : s1.length = 1 + 10 * x.1.2.2.2.1.length := by
      have hfm := flatMap_const_len x.1.2.2.2.1 (Code.encode (Value := ℕ)) 10
        (fun e _ => by rw [code_encode_parsedEdge]; rfl)
      simp only [s1, List.length_cons, hfm]; omega
    have hs2 : s2.length = 1 + 2 * x.1.2.2.2.2.1.length := by
      have hfm := flatMap_const_len x.1.2.2.2.2.1 (Code.encode (Value := ℕ)) 2
        (fun p _ => by rw [code_encode_parts]; rfl)
      simp only [s2, List.length_cons, hfm]; omega
    have hs3 : s3.length = 1 + x.1.2.2.2.2.2.length := by simp [s3]; omega
    have hs4 : s4.length = 1 := rfl
    have hs5 : s5.length = 1 + 3 * x.2.2.1.length := by
      have hfm := flatMap_const_len x.2.2.1 (Code.encode (Value := ℕ)) 3
        (fun b _ => by rw [code_encode_blockEntry]; rfl)
      simp only [s5, List.length_cons, hfm]; omega
    have hs6 : s6.length = 1 + 6 * x.2.2.2.length := by
      have hfm := flatMap_const_len x.2.2.2 (Code.encode (Value := ℕ)) 6
        (fun g _ => by rw [code_encode_ratRow]; rfl)
      simp only [s6, List.length_cons, hfm]; omega
    have hcode : Code.encode (Value := ℕ) x = s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 :=
      code_encode_basePair_eq x
    -- Index into `s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6`
    simp only [hcode]
    unfold baseCodeCell
    dsimp only
    by_cases h0 : i < 13
    · rw [if_pos h0]
      have hl : i < (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length := by simp [hs0]; omega
      rw [List.getElem_append_left hl,
          List.getElem_append_left (by simp [hs0]; omega),
          List.getElem_append_left (by simp [hs0]; omega),
          List.getElem_append_left (by simp [hs0]; omega),
          List.getElem_append_left (by simp [hs0]; omega),
          List.getElem_append_left (by simp [hs0]; omega)]
      interval_cases i <;> rfl
    · rw [if_neg h0]
      by_cases h1c : i < 13 + 1 + 10 * x.1.2.2.2.1.length
      · rw [if_pos h1c]
        rw [List.getElem_append_left (by simp [hs0, hs1]; omega),
            List.getElem_append_left (by simp [hs0, hs1]; omega),
            List.getElem_append_left (by simp [hs0, hs1]; omega),
            List.getElem_append_left (by simp [hs0, hs1]; omega),
            List.getElem_append_left (by simp [hs0, hs1]; omega),
            List.getElem_append_right (by simp [hs0]; omega)]
        by_cases heq : i = 13
        · subst heq; simp [s1, hs0]
        · rw [if_neg heq]
          have hpos : 0 < i - s0.length := by omega
          have hsub : i - s0.length = (i - 14) + 1 := by omega
          simp only [s1, hsub, List.getElem_cons_succ]
          have hu : i - 14 < (x.1.2.2.2.1.flatMap (Code.encode (Value := ℕ))).length := by
            rw [flatMap_const_len _ _ 10 (fun e _ => by rw [code_encode_parsedEdge]; rfl)]; omega
          rw [flatMap_getElem_stride _ _ 10 (by decide)
            (fun e _ => by rw [code_encode_parsedEdge]; rfl) (i - 14) hu]
          rw [code_encode_parsedEdge]
          have hmod : (i - 14) % 10 < 10 := Nat.mod_lt _ (by decide)
          set r := (i - 14) % 10
          interval_cases r <;> rfl
      · rw [if_neg h1c]
        by_cases h2c : i < 13 + 1 + 10 * x.1.2.2.2.1.length + 1 + 2 * x.1.2.2.2.2.1.length
        · rw [if_pos h2c]
          rw [List.getElem_append_left (by simp [hs0, hs1, hs2]; omega),
              List.getElem_append_left (by simp [hs0, hs1, hs2]; omega),
              List.getElem_append_left (by simp [hs0, hs1, hs2]; omega),
              List.getElem_append_left (by simp [hs0, hs1, hs2]; omega),
              List.getElem_append_right (by simp [hs0, hs1]; omega)]
          set offD := 13 + 1 + 10 * x.1.2.2.2.1.length
          have hl01 : (s0 ++ s1).length = offD := by simp [hs0, hs1, offD]; omega
          by_cases heq : i = offD
          · subst heq; simp [s2, hl01]
          · rw [if_neg heq]
            have hsub : i - (s0 ++ s1).length = (i - (offD + 1)) + 1 := by omega
            simp only [s2, hsub, List.getElem_cons_succ]
            have hu : i - (offD + 1) < (x.1.2.2.2.2.1.flatMap (Code.encode (Value := ℕ))).length := by
              rw [flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl)]; omega
            rw [flatMap_getElem_stride _ _ 2 (by decide)
              (fun p _ => by rw [code_encode_parts]; rfl) (i - (offD + 1)) hu]
            rw [code_encode_parts]
            have hmod : (i - (offD + 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
            set r := (i - (offD + 1)) % 2
            interval_cases r <;> rfl
        · rw [if_neg h2c]
          set offD := 13 + 1 + 10 * x.1.2.2.2.1.length
          set offB := offD + 1 + 2 * x.1.2.2.2.2.1.length
          set offQ := offB + 1 + x.1.2.2.2.2.2.length
          set offCB := offQ + 1
          set offCG := offCB + 1 + 3 * x.2.2.1.length
          by_cases h3c : i < offQ
          · rw [if_pos h3c]
            rw [List.getElem_append_left (by simp [hs0, hs1, hs2, hs3, offQ, offB, offD]; omega),
                List.getElem_append_left (by simp [hs0, hs1, hs2, hs3, offQ, offB, offD]; omega),
                List.getElem_append_left (by simp [hs0, hs1, hs2, hs3, offQ, offB, offD]; omega),
                List.getElem_append_right (by simp [hs0, hs1, hs2, offB, offD]; omega)]
            have hl012 : (s0 ++ s1 ++ s2).length = offB := by simp [hs0, hs1, hs2, offB, offD]; omega
            by_cases heq : i = offB
            · subst heq; simp only [hl012, Nat.sub_self, ite_true]; rfl
            · rw [if_neg heq]
              have hsub : i - (s0 ++ s1 ++ s2).length = (i - (offB + 1)) + 1 := by omega
              simp only [s3, hsub, List.getElem_cons_succ]
              have hu : i - (offB + 1) < x.1.2.2.2.2.2.length := by omega
              rw [List.getD_eq_getElem _ _ hu]
          · rw [if_neg h3c]
            by_cases h4c : i = offQ
            · rw [if_pos h4c]
              subst h4c
              rw [List.getElem_append_left (by simp [hs0, hs1, hs2, hs3, hs4, offQ, offB, offD]; omega),
                  List.getElem_append_left (by simp [hs0, hs1, hs2, hs3, hs4, offQ, offB, offD]; omega),
                  List.getElem_append_right (by simp [hs0, hs1, hs2, hs3, offQ, offB, offD]; omega)]
              have hl0123 : (s0 ++ s1 ++ s2 ++ s3).length = offQ := by
                simp [hs0, hs1, hs2, hs3, offQ, offB, offD]; omega
              simp [s4, hl0123]
            · rw [if_neg h4c]
              by_cases h5c : i < offCG
              · rw [if_pos h5c]
                rw [List.getElem_append_left (by simp [hs0, hs1, hs2, hs3, hs4, hs5, offCG, offCB, offQ, offB, offD]; omega),
                    List.getElem_append_right (by simp [hs0, hs1, hs2, hs3, hs4, offCB, offQ, offB, offD]; omega)]
                have hl04 : (s0 ++ s1 ++ s2 ++ s3 ++ s4).length = offCB := by
                  simp [hs0, hs1, hs2, hs3, hs4, offCB, offQ, offB, offD]; omega
                by_cases heq : i = offCB
                · subst heq; simp only [hl04, Nat.sub_self, ite_true]; rfl
                · rw [if_neg heq]
                  have hsub : i - (s0 ++ s1 ++ s2 ++ s3 ++ s4).length = (i - (offCB + 1)) + 1 := by omega
                  simp only [s5, hsub, List.getElem_cons_succ]
                  have hu : i - (offCB + 1) < (x.2.2.1.flatMap (Code.encode (Value := ℕ))).length := by
                    rw [flatMap_const_len _ _ 3 (fun b _ => by rw [code_encode_blockEntry]; rfl)]; omega
                  rw [flatMap_getElem_stride _ _ 3 (by decide)
                    (fun b _ => by rw [code_encode_blockEntry]; rfl) (i - (offCB + 1)) hu]
                  rw [code_encode_blockEntry]
                  have hmod : (i - (offCB + 1)) % 3 < 3 := Nat.mod_lt _ (by decide)
                  set r := (i - (offCB + 1)) % 3
                  interval_cases r <;> rfl
              · rw [if_neg h5c]
                rw [List.getElem_append_right (by simp [hs0, hs1, hs2, hs3, hs4, hs5, offCG, offCB, offQ, offB, offD]; omega)]
                have hl05 : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length = offCG := by
                  simp [hs0, hs1, hs2, hs3, hs4, hs5, offCG, offCB, offQ, offB, offD]; omega
                by_cases heq : i = offCG
                · subst heq; simp only [hl05, Nat.sub_self, ite_true]; rfl
                · rw [if_neg heq]
                  have hsub : i - (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length = (i - (offCG + 1)) + 1 := by omega
                  simp only [s6, hsub, List.getElem_cons_succ]
                  have hu : i - (offCG + 1) < (x.2.2.2.flatMap (Code.encode (Value := ℕ))).length := by
                    rw [flatMap_const_len _ _ 6 (fun g _ => by rw [code_encode_ratRow]; rfl)]
                    dsimp only [baseCodeLen] at hi; omega
                  rw [flatMap_getElem_stride _ _ 6 (by decide)
                    (fun g _ => by rw [code_encode_ratRow]; rfl) (i - (offCG + 1)) hu]
                  rw [code_encode_ratRow]
                  have hmod : (i - (offCG + 1)) % 6 < 6 := Nat.mod_lt _ (by decide)
                  set r := (i - (offCG + 1)) % 6
                  interval_cases r <;> rfl

private def encodeBaseWork (x : BasePair) : ℕ := 8 * baseCodeLen x + 10
private instance : Growth baseCodeLen := by unfold baseCodeLen; infer_instance
private instance : Growth encodeBaseWork := by unfold encodeBaseWork; infer_instance

private def encodeBasePlan : Algorithm (fun x : BasePair => (List.range (baseCodeLen x)).map (baseCodeCell x)) :=
  Algorithm.tabulate baseCodeLen baseCodeCell (Algorithm.act fun v : BasePair × ℕ => baseCodeCell v.1 v.2)

private theorem encodeBase_cost_le (x : BasePair) :
    encodeBasePlan.cost x ≤ encodeBaseWork x := by
  change ((List.range (baseCodeLen x)).map (fun _ => 1 + 5)).sum + baseCodeLen x + 5 ≤ _
  rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  unfold encodeBaseWork
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 4000000 in
-- Tabulated serializer for `ParsedHigh × CircuitStore`.
noncomputable def encodeBaseRegion :
    VerifiedRegion (fun x : BasePair => Code.encode (Value := ℕ) x) :=
  (verified_bounded(encodeBasePlan, encodeBaseWork, encodeBase_cost_le)).congr encodeBase_exact

theorem encodeBaseRegion_cost_le (x : BasePair) :
    encodeBaseRegion.plan.cost x ≤ 8 * (Code.encode (Value := ℕ) x).length + 10 := by
  change encodeBaseWork x ≤ _
  unfold encodeBaseWork
  rw [baseCodeLen_eq]

/-! ## 2. Stage 1 binary-bank seeder (7 power-of-two slots via `power_digit`) -/

/-- The 7 power-of-two exponents in `WideSeeds` + `evalParams`:
`(eB, eZ, eK, eM, eHW, eFl, eSe)`. -/
abbrev PowExps7 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Input to Stage 1 binary bank seeder:
`((L, T), (baseLen, exps7), baseCode, seedWords, xs)`
where `seedWords` has length 22 (with `0` at indices `4, 5, 6, 9, 11, 13, 17`). -/
abbrev Seed1In := (ℕ × ℕ) × (ℕ × PowExps7) × List ℕ × List ℕ × List ℕ

def seed1Size (x : Seed1In) : ℕ := (16 + x.1.2 + x.1.2) * x.1.1

def seed1PayloadLen (x : Seed1In) : ℕ := x.2.1.1 + 22 + 1 + x.2.2.2.2.length

def seed1PowSelector (ex : PowExps7) (k d : ℕ) : ℕ :=
  if k = 4 then (if d = ex.1 then 2 else 1)
  else if k = 5 then (if d = ex.2.1 then 2 else 1)
  else if k = 6 then (if d = ex.2.2.1 then 2 else 1)
  else if k = 9 then (if d = ex.2.2.2.1 then 2 else 1)
  else if k = 11 then (if d = ex.2.2.2.2.1 then 2 else 1)
  else if k = 13 then (if d = ex.2.2.2.2.2.1 then 2 else 1)
  else if k = 17 then (if d = ex.2.2.2.2.2.2 then 2 else 1)
  else 0

/-- Selector for Stage 1 bank cell `(x, i)`:
- `0`: read ordinary word via `quotient v d % 2`
- `1`: write literal `0`
- `2`: write literal `1` -/
def seed1Selector (x : Seed1In) (i : ℕ) : ℕ :=
  let L := x.1.1
  let T := x.1.2
  let s := i / L
  let d := i % L
  if s < 16 then 1
  else if 16 + T ≤ s then 1
  else
    let t := s - 16
    if t < 3 then 1
    else
      let j := (t - 3) / 3
      let r := (t - 3) % 3
      if seed1PayloadLen x ≤ j then 1
      else if r = 0 then (if d = 0 then 2 else 1)
      else if r = 2 then 1
      else
        let baseLen := x.2.1.1
        if j < baseLen then 0
        else if j < baseLen + 22 then seed1PowSelector x.2.1.2 (j - baseLen) d
        else 0

def seed1Scalar (x : Seed1In) (i : ℕ) : ℕ :=
  let L := x.1.1
  let s := i / L
  if s < 19 then 0
  else
    let j := (s - 19) / 3
    let baseLen := x.2.1.1
    if j < baseLen then x.2.2.1.getD j 0
    else if j < baseLen + 22 then x.2.2.2.1.getD (j - baseLen) 0
    else if j = baseLen + 22 then x.2.2.2.2.length
    else x.2.2.2.2.getD (j - (baseLen + 23)) 0

def seed1Cell (x : Seed1In) (i : ℕ) : ℕ :=
  let d := i % x.1.1
  Write.finishCell (Write.quotient (seed1Scalar x i) d, seed1Selector x i)

def seed1Bank (x : Seed1In) : List ℕ := (List.range (seed1Size x)).map (seed1Cell x)

private def seed1VisitPrepare (v : Seed1In × ℕ) : (ℕ × ℕ) × ℕ :=
  ((v.2 % v.1.1.1, seed1Scalar v.1 v.2), seed1Selector v.1 v.2)

private def seed1VisitPlan : Algorithm (fun v : Seed1In × ℕ => seed1Cell v.1 v.2) :=
  (((Algorithm.rangeFold (fun (q : ℕ) (_ : ℕ) => q / 2)).first ℕ).prepare seed1VisitPrepare).map
    Write.finishCell

private theorem seed1Visit_cost (v : Seed1In × ℕ) :
    seed1VisitPlan.cost v = 2 * (v.2 % v.1.1.1) + 6 := by
  change 1 + (2 * (v.2 % v.1.1.1) + 3 + 1) + 1 = _
  omega

private def seed1BankPlan : Algorithm seed1Bank :=
  Algorithm.tabulate seed1Size seed1Cell seed1VisitPlan

def seed1Work (x : Seed1In) : ℕ := seed1Size x * (2 * x.1.1 + 12) + 5

private theorem seed1Bank_cost (x : Seed1In) : seed1BankPlan.cost x ≤ seed1Work x := by
  change ((List.range (seed1Size x)).map (fun i => seed1VisitPlan.cost (x, i) + 5)).sum +
    seed1Size x + 5 ≤ _
  have hs : ((List.range (seed1Size x)).map (fun i => seed1VisitPlan.cost (x, i) + 5)).sum ≤
      seed1Size x * (2 * x.1.1 + 11) := by
    calc _ ≤ ((List.range (seed1Size x)).map (fun _ => 2 * x.1.1 + 11)).sum := by
          apply List.sum_le_sum
          intro i hi
          have hi' := List.mem_range.mp hi
          have hL : 0 < x.1.1 := by
            by_contra h0; push Not at h0; have hz : x.1.1 = 0 := Nat.le_zero.mp h0
            simp [seed1Size, hz] at hi'
          have hd : i % x.1.1 < x.1.1 := Nat.mod_lt _ hL
          have hvc := seed1Visit_cost (x, i)
          dsimp only at hvc
          omega
      _ = _ := by simp [List.map_const']
  unfold seed1Work
  rw [Nat.mul_add _ _ 12, Nat.mul_add _ _ 11] at *
  omega

private instance : Growth seed1Size := by unfold seed1Size; infer_instance
private instance : Growth seed1Work := by unfold seed1Work; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 4000000 in
-- Tabulated binary-bank seeder over 5-tuple input.
noncomputable def seedStage1BankRegion : VerifiedRegion seed1Bank :=
  verified_bounded(seed1BankPlan, seed1Work, seed1Bank_cost)

theorem seedStage1Bank_cost_le (x : Seed1In) :
    seedStage1BankRegion.plan.cost x ≤ 300 * (x.1.1 + 1) ^ 2 * (x.1.2 + 1) := by
  change seed1Work x ≤ _
  unfold seed1Work seed1Size
  nlinarith [Nat.zero_le (x.1.1 * x.1.1 * x.1.2), Nat.zero_le (x.1.1 * x.1.2)]

private theorem initial_tape_eq (xs : List ℕ) (t : ℕ) :
    (initial xs).tape t =
      if t < 3 then 0
      else
        let j := (t - 3) / 3
        let r := (t - 3) % 3
        if xs.length ≤ j then 0
        else if r = 0 then 1
        else if r = 1 then xs.getD j 0
        else 0 := by
  unfold initial inputTapeWords
  dsimp only
  by_cases ht3 : t < 3
  · rw [if_pos ht3]
    rw [List.getElem?_append_left (by simp; omega)]
    interval_cases t <;> rfl
  · rw [if_neg ht3]
    rw [List.getElem?_append_right (by simp; omega)]
    have hlen_ws : (xs.flatMap (fun x => [1, x, 0])).length = 3 * xs.length :=
      flatMap_const_len xs (fun x => [1, x, 0]) 3 (fun _ _ => rfl)
    set u := t - 3
    set j := u / 3
    set r := u % 3
    have h3 : 3 * j + r = u := by
      have := Nat.div_add_mod u 3; exact this
    have hr3 : r < 3 := Nat.mod_lt u (by decide)
    by_cases hj : xs.length ≤ j
    · rw [if_pos hj]
      have hge : (xs.flatMap (fun x => [1, x, 0])).length ≤ u := by rw [hlen_ws]; omega
      change ((xs.flatMap (fun x => [1, x, 0]))[u]?).getD 0 = 0
      rw [List.getElem?_eq_none hge]; rfl
    · rw [if_neg hj]
      have hjlt : j < xs.length := Nat.lt_of_not_ge hj
      have hult : u < (xs.flatMap (fun x => [1, x, 0])).length := by rw [hlen_ws]; omega
      change ((xs.flatMap (fun x => [1, x, 0]))[u]?).getD 0 = _
      rw [List.getElem?_eq_getElem hult, Option.getD_some]
      rw [flatMap_getElem_stride xs (fun x => [1, x, 0]) 3 (by decide) (fun _ _ => rfl) u hult]
      change [1, xs.getD j 0, 0][r]?.getD 0 = _
      interval_cases r <;> rfl

private theorem finish_pow (q e d : ℕ) :
    (if (if d = e then 2 else 1) = 0 then q % 2 else (if d = e then 2 else 1) - 1) =
      Write.quotient (2 ^ e) d % 2 := by
  rw [Write.power_digit]; by_cases h : d = e <;> simp [h]

/-- Exact correspondence between `seed1Bank` and `MachineKit.Wide.seed L T (Code.encode inp1)`. -/
theorem seed1Bank_exact (L T : ℕ) (h : ParsedHigh) (bs : CircuitStore)
    (w : WideSeeds) (b_eval W_eval steps tps tapeSlice : ℕ) (xs : List ℕ)
    (ex : PowExps7)
    (hB : w.B = 2 ^ ex.1) (hZ : w.Z = 2 ^ ex.2.1) (hK : w.kappaPow = 2 ^ ex.2.2.1)
    (hM : w.metricCap = 2 ^ ex.2.2.2.1) (hHW : w.hierWidthPow = 2 ^ ex.2.2.2.2.1)
    (hFl : w.floorScale = 2 ^ ex.2.2.2.2.2.1) (hSe : Precision.scale b_eval = 2 ^ ex.2.2.2.2.2.2) :
    let baseCode := Code.encode (Value := ℕ) (h, bs)
    let seedWords : List ℕ :=
      [w.ell, w.unit, w.kappaBits, w.widthBase, 0, 0, 0, w.reps, w.fuel, 0,
       w.hierBudget, 0, w.hierGameExp, 0, w.quality, w.overlap,
       b_eval, 0, W_eval, steps, tps, tapeSlice]
    let seeds1 : HighStage1Seeds := (w, (b_eval, Precision.scale b_eval, W_eval), (steps, tps, tapeSlice))
    seed1Bank ((L, T), (baseCode.length, ex), baseCode, seedWords, xs) =
      MachineKit.Wide.seed L T (Code.encode (Value := ℕ) ((h, bs, seeds1, xs) : HighStage1In)) := by
  intro baseCode seedWords seeds1
  set inp1 : HighStage1In := (h, bs, seeds1, xs)
  set payload := Code.encode (Value := ℕ) inp1
  set seedIn : Seed1In := ((L, T), (baseCode.length, ex), baseCode, seedWords, xs)
  have hseeds_code : Code.encode (Value := ℕ) seeds1 =
      [w.ell, w.unit, w.kappaBits, w.widthBase, w.B, w.Z, w.kappaPow, w.reps, w.fuel, w.metricCap,
       w.hierBudget, w.hierWidthPow, w.hierGameExp, w.floorScale, w.quality, w.overlap,
       b_eval, Precision.scale b_eval, W_eval, steps, tps, tapeSlice] := by
    rcases w with ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩⟩
    rfl
  have hxs_code : Code.encode (Value := ℕ) xs = xs.length :: xs := by
    change xs.length :: xs.flatMap (fun v : ℕ => [v]) = _; simp
  have hpay_eq : payload = baseCode ++ Code.encode (Value := ℕ) seeds1 ++ (xs.length :: xs) := by
    change Code.encode (Value := ℕ) h ++ (Code.encode (Value := ℕ) bs ++
      (Code.encode (Value := ℕ) seeds1 ++ Code.encode (Value := ℕ) xs)) = _
    rw [hxs_code]
    change _ = (Code.encode (Value := ℕ) h ++ Code.encode (Value := ℕ) bs) ++
      Code.encode (Value := ℕ) seeds1 ++ (xs.length :: xs)
    simp only [List.append_assoc]
  have hpay_len : payload.length = seed1PayloadLen seedIn := by
    rw [hpay_eq, hseeds_code]
    simp only [seed1PayloadLen, seedIn, List.length_append, List.length_cons, List.length_nil]
    omega
  apply List.ext_getElem
  · simp [seed1Bank, seed_length, seed1Size, seedIn]
  · intro i hi hj
    have hi' : i < (16 + T + T) * L := by simpa [seed1Bank, seed1Size, seedIn] using hi
    have hL : 0 < L := by
      by_contra h0; push Not at h0; have hz : L = 0 := Nat.le_zero.mp h0; simp [hz] at hi'
    set s := i / L
    set d := i % L
    have hs : s < 16 + T + T := (Nat.div_lt_iff_lt_mul hL).2 hi'
    have hd : d < L := Nat.mod_lt _ hL
    have he : s * L + d = i := by
      have hh := Nat.div_add_mod i L; rw [Nat.mul_comm] at hh; exact hh
    have hslice := packBits_slice L (16 + T + T) (seedValue T payload) hs
    have hread := congrArg (fun ys : List ℕ => Coordinates.read ys d) hslice
    change Coordinates.read (((packBits L (16 + T + T) (seedValue T payload)).drop (s * L)).take L) d =
      Coordinates.read (Bits.encode L (seedValue T payload s)) d at hread
    rw [Write.encode_digit L (seedValue T payload s) d hd] at hread
    unfold Coordinates.read at hread
    rw [List.getElem?_take_of_lt hd, List.getElem?_drop, he] at hread
    change (MachineKit.Wide.seed L T payload)[i]?.getD 0 = _ at hread
    rw [List.getElem?_eq_getElem hj] at hread
    simp only [Option.getD_some] at hread
    rw [hread]
    simp only [seed1Bank, List.getElem_map, List.getElem_range]
    change seed1Cell seedIn i = Write.quotient (seedValue T payload s) d % 2
    unfold seed1Cell Write.finishCell seed1Selector seed1Scalar
    dsimp only [seedIn]
    change (if (if s < 16 then 1 else if 16 + T ≤ s then 1 else
      if s - 16 < 3 then 1 else
        if seed1PayloadLen seedIn ≤ (s - 16 - 3) / 3 then 1 else
          if (s - 16 - 3) % 3 = 0 then (if d = 0 then 2 else 1) else
            if (s - 16 - 3) % 3 = 2 then 1 else
              if (s - 16 - 3) / 3 < baseCode.length then 0 else
                if (s - 16 - 3) / 3 < baseCode.length + 22 then
                  seed1PowSelector ex ((s - 16 - 3) / 3 - baseCode.length) d else 0) = 0 then
      Write.quotient (if s < 19 then 0 else
        if (s - 19) / 3 < baseCode.length then baseCode.getD ((s - 19) / 3) 0 else
          if (s - 19) / 3 < baseCode.length + 22 then seedWords.getD ((s - 19) / 3 - baseCode.length) 0 else
            if (s - 19) / 3 = baseCode.length + 22 then xs.length else
              xs.getD ((s - 19) / 3 - (baseCode.length + 23)) 0) d % 2
      else (if s < 16 then 1 else if 16 + T ≤ s then 1 else
      if s - 16 < 3 then 1 else
        if seed1PayloadLen seedIn ≤ (s - 16 - 3) / 3 then 1 else
          if (s - 16 - 3) % 3 = 0 then (if d = 0 then 2 else 1) else
            if (s - 16 - 3) % 3 = 2 then 1 else
              if (s - 16 - 3) / 3 < baseCode.length then 0 else
                if (s - 16 - 3) / 3 < baseCode.length + 22 then
                  seed1PowSelector ex ((s - 16 - 3) / 3 - baseCode.length) d else 0) - 1) =
      Write.quotient (seedValue T payload s) d % 2
    by_cases hs16 : s < 16
    · rw [if_pos hs16]
      have hsv : seedValue T payload s = 0 := by unfold seedValue; simp [hs16]
      rw [hsv]; simp [Write.quotient_eq]
    · rw [if_neg hs16]
      by_cases hsT' : 16 + T ≤ s
      · rw [if_pos hsT']
        have hsv : seedValue T payload s = 0 := by
          unfold seedValue; rw [if_neg hs16, if_neg (by omega)]
        rw [hsv]; simp [Write.quotient_eq]
      · rw [if_neg hsT']
        have hsT : s < 16 + T := by omega
        have hsv : seedValue T payload s = (initial payload).tape (s - 16) := by
          unfold seedValue; rw [if_neg (by omega), if_pos hsT]
        rw [hsv, initial_tape_eq]
        set t := s - 16
        by_cases ht3 : t < 3
        · rw [if_pos ht3, if_pos ht3]; simp [Write.quotient_eq]
        · rw [if_neg ht3, if_neg ht3]
          set j := (t - 3) / 3
          set r := (t - 3) % 3
          rw [hpay_len]
          by_cases hj : seed1PayloadLen seedIn ≤ j
          · rw [if_pos hj, if_pos hj]; simp [Write.quotient_eq]
          · rw [if_neg hj, if_neg hj]
            by_cases hr0 : r = 0
            · rw [if_pos hr0, if_pos hr0]
              have h1 : Write.quotient 1 d % 2 = if d = 0 then 1 else 0 := by
                simpa using Write.power_digit 0 d
              rw [h1]; by_cases hd0 : d = 0 <;> simp [hd0]
            · rw [if_neg hr0, if_neg hr0]
              have hr3 : r < 3 := Nat.mod_lt _ (by decide)
              by_cases hr2 : r = 2
              · rw [if_pos hr2, if_neg (by omega : r ≠ 1)]; simp [Write.quotient_eq]
              · rw [if_neg hr2, if_pos (by omega : r = 1)]
                have hs19 : ¬ s < 19 := by omega
                have hj_eq : (s - 19) / 3 = j := by
                  dsimp only [j, t]; rw [show s - 16 - 3 = s - 19 by omega]
                have hj_lt : j < payload.length := by rw [hpay_len]; exact Nat.lt_of_not_ge hj
                rw [List.getD_eq_getElem _ _ hj_lt]
                have hpay_get : payload[j] =
                    if j < baseCode.length then baseCode.getD j 0
                    else if j < baseCode.length + 22 then (Code.encode (Value := ℕ) seeds1).getD (j - baseCode.length) 0
                    else if j = baseCode.length + 22 then xs.length
                    else xs.getD (j - (baseCode.length + 23)) 0 := by
                  have hsc_len : (Code.encode (Value := ℕ) seeds1).length = 22 := by rw [hseeds_code]; rfl
                  simp only [hpay_eq]
                  split_ifs with hjb hjs hjeq
                  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hjb,
                      List.getD_eq_getElem _ _ hjb]
                  · rw [List.getElem_append_left (by simp [hsc_len]; omega),
                      List.getElem_append_right (Nat.le_of_not_lt hjb),
                      List.getD_eq_getElem _ _ (by omega)]
                  · rw [List.getElem_append_right (by simp [hsc_len]; omega)]
                    have hsub : j - (baseCode.length + (Code.encode (Value := ℕ) seeds1).length) = 0 := by
                      rw [hsc_len]; omega
                    simp only [List.length_append, hsub, List.getElem_cons_zero]
                  · rw [List.getElem_append_right (by simp [hsc_len]; omega)]
                    have hsub : j - (baseCode.length + (Code.encode (Value := ℕ) seeds1).length) =
                        (j - (baseCode.length + 23)) + 1 := by rw [hsc_len]; omega
                    have hxs_lt : j - (baseCode.length + 23) < xs.length := by
                      rw [hpay_len] at hj_lt; dsimp only [seed1PayloadLen, seedIn] at hj_lt; omega
                    simp only [List.length_append, hsub, List.getElem_cons_succ,
                      List.getD_eq_getElem _ _ hxs_lt]
                rw [hpay_get]
                by_cases hjb : j < baseCode.length
                · rw [if_pos hjb, if_pos hjb]
                  simp only [ite_true]
                  rw [if_neg hs19, hj_eq, if_pos hjb]
                · rw [if_neg hjb, if_neg hjb]
                  by_cases hjs : j < baseCode.length + 22
                  · rw [if_pos hjs, if_pos hjs, if_neg hs19, hj_eq, if_neg hjb, if_pos hjs]
                    set k := j - baseCode.length
                    have hk22 : k < 22 := by omega
                    rw [hseeds_code]
                    interval_cases k
                    all_goals
                      simp only [seed1PowSelector, ite_true, ite_false, seedWords,
                        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                        hB, hZ, hK, hM, hHW, hFl, hSe]
                      first | rfl | exact finish_pow _ _ d
                  · rw [if_neg hjs, if_neg hjs]
                    simp only [ite_true]
                    rw [if_neg hs19, hj_eq, if_neg hjb, if_neg hjs]

/-! ## 3. Stage 1 metadata readout & Stage 2 wide-to-wide binary-bank seeder -/

/-- Read one capped output word from Stage 1's output bank at logical output index `j`. -/
def readBankWord (L inLen cap : ℕ) (bank : List ℕ) (j : ℕ) : ℕ :=
  Read.cell (L, inLen, cap, bank) j

/-- Metadata extracted from Stage 1's output bank (all small words clamped to safe bounds):
`(okFlag, a_num, b_num, lenA1, lenA2, lenB1, lenB2)`. -/
abbrev Stage1Meta := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Input to Stage 1 metadata reader:
`((L1, inLen1, capAB, m, n), bank1)`. -/
abbrev ReadMetaIn := (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ

def readStage1Meta (x : ReadMetaIn) : Stage1Meta × List ℕ :=
  let L1 := x.1.1
  let inLen1 := x.1.2.1
  let capAB := x.1.2.2.1
  let m := x.1.2.2.2.1
  let n := x.1.2.2.2.2
  let bank1 := x.2
  let okFlag := Read.cell (L1, inLen1, 1, bank1) 0
  let a_num := Read.cell (L1, inLen1, capAB, bank1) 1
  let b_num := Read.cell (L1, inLen1, capAB, bank1) 2
  let lenA1 := Read.cell (L1, inLen1, m, bank1) 3
  let lenA2 := Read.cell (L1, inLen1, n, bank1) (4 + 2 * lenA1)
  let lenB1 := Read.cell (L1, inLen1, m, bank1) (5 + 2 * lenA1 + 2 * lenA2)
  let lenB2 := Read.cell (L1, inLen1, n, bank1) (6 + 2 * lenA1 + 2 * lenA2 + 2 * lenB1)
  ((okFlag, a_num, b_num, lenA1, lenA2, lenB1, lenB2), bank1)

private def readMetaStep (f : ReadMetaIn → Read.Input × ℕ) :
    Algorithm (fun x : ReadMetaIn => (Read.cell (f x).1 (f x).2, x)) :=
  ((Read.readWordPlan.first ReadMetaIn).prepare (fun x => (f x, x))).congr (fun _ => rfl)

-- Actually, simpler: keep `bank1` by calling `readWordRegion` via a single `Algorithm` or
-- `VerifiedRegion` keeping `bank1`? Remember `Read.readWordPlan` consumes `bank1`!
-- Wait: `Read.readWordPlan` reads `bank1` in `Read.Input` WITHOUT modifying it, so
-- `Bank.readPlan` returns `(bits, bank)`? Let's check `Bank.read`!
-- Even simpler: read 7 words in a tiny 7-step `Algorithm` over `ReadMetaIn` where `Read.readWordPlan`
-- doesn't copy `bank1` — wait, `Read.readWordPlan` consumes `Read.Input`, so in a `VerifiedRegion`
-- `bank1` would be aliased if we pass `x` twice!
-- Instead, use ONE `Read.scan`-style loop of length 7 (or `Bank.read` keeping `bank1`)!
-- Wait: `Bank.read (L, slot, bank) = (bits, bank)` — IT ALREADY KEEPS `bank`!!
-- Let's use `Bank.readPlan` + `Bank.decodePlan` returning `(val, bank)`!

private def readWordKeep (x : (ℕ × ℕ × ℕ) × List ℕ) : ℕ × List ℕ :=
  let br := Bank.read (x.1.1, x.1.2.1, x.2)
  ((Bank.decodeCapped (x.1.2.2, br.1)).1, br.2)

private theorem readWordKeep_eq (L slot cap : ℕ) (bank : List ℕ) :
    readWordKeep ((L, slot, cap), bank) =
      ((Bank.decodeCapped (cap, (Bank.read (L, slot, bank)).1)).1, bank) := rfl

private def readWordKeepPlan : Algorithm readWordKeep :=
  ((((Bank.readPlan.first ℕ).prepare (fun x : (ℕ × ℕ × ℕ) × List ℕ => ((x.1.1, x.1.2.1, x.2), x.1.2.2))).thenDo
    (((Bank.decodePlan.first (List ℕ)).prepare (fun z : Bank.ReadOutput × ℕ => ((z.2, z.1.1), z.1.2))).map
      (fun w => (w.1.1, w.2))))).congr (fun _ => rfl)

private theorem readWordKeep_cost (x : (ℕ × ℕ × ℕ) × List ℕ) :
    readWordKeepPlan.cost x ≤ 5 * x.1.1 + 20 := by
  change 1 + Bank.readPlan.cost (x.1.1, x.1.2.1, x.2) +
    (1 + Bank.decodePlan.cost (x.1.2.2, (Bank.read (x.1.1, x.1.2.1, x.2)).1) + 1) ≤ _
  rw [Bank.read_cost, Bank.decode_cost]
  unfold Bank.readWork Bank.decodeWork
  have hlen : (Bank.read (x.1.1, x.1.2.1, x.2)).1.length = x.1.1 := by simp [Bank.read]
  rw [hlen]
  omega

private instance : Growth (fun x : (ℕ × ℕ × ℕ) × List ℕ => 5 * x.1.1 + 20) := by infer_instance

set_option maxHeartbeats 2000000 in
-- Compiled single-word bank reader preserving the bank array without copying.
noncomputable def readWordKeepRegion : VerifiedRegion readWordKeep :=
  verified_bounded(readWordKeepPlan, fun x : (ℕ × ℕ × ℕ) × List ℕ => 5 * x.1.1 + 20, readWordKeep_cost)

set_option maxHeartbeats 2000000 in
/-- Compiled 7-word Stage 1 metadata reader preserving `bank1` in `O(L1 + 1)` time. -/
noncomputable def readStage1MetaRegion : VerifiedRegion readStage1Meta :=
  let s0 :=
    (verified_action(fun x : ReadMetaIn =>
      (((x.1.1, 16 + (3 + 3 * x.1.2.1 + 1), (1 : ℕ)), x.2), x.1))).thenDo
    (readWordKeepRegion.first (ℕ × ℕ × ℕ × ℕ × ℕ))
  let s1 :=
    (s0.thenDo (verified_action(fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (((z.2.1, 16 + (3 + 3 * z.2.2.1 + 3 * 1 + 1), z.2.2.2.1), z.1.2), (z.2, z.1.1))))).thenDo
    (readWordKeepRegion.first ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ))
  let s2 :=
    (s1.thenDo (verified_action(fun z : (ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) =>
      (((z.2.1.1, 16 + (3 + 3 * z.2.1.2.1 + 3 * 2 + 1), z.2.1.2.2.1), z.1.2), (z.2.1, z.2.2, z.1.1))))).thenDo
    (readWordKeepRegion.first ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ))
  let s3 :=
    (s2.thenDo (verified_action(fun z : (ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) =>
      (((z.2.1.1, 16 + (3 + 3 * z.2.1.2.1 + 3 * 3 + 1), z.2.1.2.2.2.1), z.1.2),
       (z.2.1, z.2.2.1, z.2.2.2, z.1.1))))).thenDo
    (readWordKeepRegion.first ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ))
  let s4 :=
    (s3.thenDo (verified_action(fun z : (ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) =>
      let lenA1 := z.1.1
      (((z.2.1.1, 16 + (3 + 3 * z.2.1.2.1 + 3 * (4 + 2 * lenA1) + 1), z.2.1.2.2.2.2), z.1.2),
       (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2, lenA1))))).thenDo
    (readWordKeepRegion.first ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ))
  let s5 :=
    (s4.thenDo (verified_action(fun z : (ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) =>
      let lenA1 := z.2.2.2.2.2
      let lenA2 := z.1.1
      (((z.2.1.1, 16 + (3 + 3 * z.2.1.2.1 + 3 * (5 + 2 * lenA1 + 2 * lenA2) + 1), z.2.1.2.2.2.1), z.1.2),
       (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, lenA1, lenA2))))).thenDo
    (readWordKeepRegion.first ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ))
  let s6 :=
    (s5.thenDo (verified_action(fun z : (ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let lenA1 := z.2.2.2.2.2.1
      let lenA2 := z.2.2.2.2.2.2
      let lenB1 := z.1.1
      (((z.2.1.1, 16 + (3 + 3 * z.2.1.2.1 + 3 * (6 + 2 * lenA1 + 2 * lenA2 + 2 * lenB1) + 1),
        z.2.1.2.2.2.2), z.1.2),
       (z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, lenA1, lenA2, lenB1))))).thenDo
    (readWordKeepRegion.first (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
  (s6.thenDo (verified_action(fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (((z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2, z.1.1) : Stage1Meta),
     z.1.2)))).congr (fun x => by
      dsimp only [readStage1Meta, Read.cell, Read.decodeRequest, Read.readRequest,
        Read.width, Read.slot, Read.inputLength, Read.cap, Read.bank]
      simp only [readWordKeep_eq, Nat.mul_zero, Nat.add_zero])

theorem readStage1MetaRegion_cost_le (x : ReadMetaIn) :
    readStage1MetaRegion.plan.cost x ≤ 35 * x.1.1 + 160 := by
  simp only [readStage1MetaRegion, readWordKeepRegion, VerifiedRegion.congr_cost,
    VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost, VerifiedRegion.action_cost,
    VerifiedRegion.ofBound_cost]
  omega

/-- Input to Stage 2 wide-to-wide binary-bank seeder:
`((L2, T2), (L1, inLen1), (baseLen, exps7), (lenA1, lenA2, lenB1, lenB2), baseCode, seedWords2, bank1)`
where `seedWords2` has length 22 (`16` `WideSeeds` + `3` `evalParams` + `tps` + `a_num` + `b_num`). -/
abbrev Seed2In :=
  (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × PowExps7) × (ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ

def seed2Size (x : Seed2In) : ℕ := (16 + x.1.2 + x.1.2) * x.1.1

def seed2PayloadLen (x : Seed2In) : ℕ :=
  let ls := x.2.2.2.1
  x.2.2.1.1 + 22 + 4 + 2 * ls.1 + 2 * ls.2.1 + 2 * ls.2.2.1 + 2 * ls.2.2.2

/-- Selector for Stage 2 bank cell `(x, i)`:
- `0`: read ordinary small word via `quotient v d % 2`
- `1`: write literal `0`
- `2`: write literal `1` -/
def seed2Selector (x : Seed2In) (i : ℕ) : ℕ :=
  let L2 := x.1.1
  let T2 := x.1.2
  let s := i / L2
  let d := i % L2
  if s < 16 then 1
  else if 16 + T2 ≤ s then 1
  else
    let t := s - 16
    if t < 3 then 1
    else
      let j := (t - 3) / 3
      let r := (t - 3) % 3
      if seed2PayloadLen x ≤ j then 1
      else if r = 0 then (if d = 0 then 2 else 1)
      else if r = 2 then 1
      else
        let baseLen := x.2.2.1.1
        if j < baseLen then 0
        else if j < baseLen + 22 then seed1PowSelector x.2.2.1.2 (j - baseLen) d
        else
          -- Inside the 4 candidate lists starting at `baseLen + 22`:
          let u := j - (baseLen + 22)
          let ls := x.2.2.2.1
          let hA2 := 1 + 2 * ls.1
          let hB1 := hA2 + 1 + 2 * ls.2.1
          let hB2 := hB1 + 1 + 2 * ls.2.2.1
          if u = 0 then 0
          else if u = hA2 then 0
          else if u = hB1 then 0
          else if u = hB2 then 0
          else
            -- Copy bit `d` directly from Stage 1's output bank `bank1`!
            let L1 := x.2.1.1
            let inLen1 := x.2.1.2
            if d < L1 then
              let srcSlot := 16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1)
              let bit := x.2.2.2.2.2.2.getD (srcSlot * L1 + d) 0 % 2
              if bit = 1 then 2 else 1
            else 1

def seed2Scalar (x : Seed2In) (i : ℕ) : ℕ :=
  let L2 := x.1.1
  let s := i / L2
  if s < 19 then 0
  else
    let j := (s - 19) / 3
    let baseLen := x.2.2.1.1
    if j < baseLen then x.2.2.2.2.1.getD j 0
    else if j < baseLen + 22 then x.2.2.2.2.2.1.getD (j - baseLen) 0
    else
      let u := j - (baseLen + 22)
      let ls := x.2.2.2.1
      let hA2 := 1 + 2 * ls.1
      let hB1 := hA2 + 1 + 2 * ls.2.1
      let hB2 := hB1 + 1 + 2 * ls.2.2.1
      if u = 0 then ls.1
      else if u = hA2 then ls.2.1
      else if u = hB1 then ls.2.2.1
      else ls.2.2.2

def seed2Cell (x : Seed2In) (i : ℕ) : ℕ :=
  let d := i % x.1.1
  Write.finishCell (Write.quotient (seed2Scalar x i) d, seed2Selector x i)

def seed2Bank (x : Seed2In) : List ℕ := (List.range (seed2Size x)).map (seed2Cell x)

private def seed2VisitPrepare (v : Seed2In × ℕ) : (ℕ × ℕ) × ℕ :=
  ((v.2 % v.1.1.1, seed2Scalar v.1 v.2), seed2Selector v.1 v.2)

private def seed2VisitPlan : Algorithm (fun v : Seed2In × ℕ => seed2Cell v.1 v.2) :=
  (((Algorithm.rangeFold (fun (q : ℕ) (_ : ℕ) => q / 2)).first ℕ).prepare seed2VisitPrepare).map
    Write.finishCell

private theorem seed2Visit_cost (v : Seed2In × ℕ) :
    seed2VisitPlan.cost v = 2 * (v.2 % v.1.1.1) + 6 := by
  change 1 + (2 * (v.2 % v.1.1.1) + 3 + 1) + 1 = _
  omega

private def seed2BankPlan : Algorithm seed2Bank :=
  Algorithm.tabulate seed2Size seed2Cell seed2VisitPlan

def seed2Work (x : Seed2In) : ℕ := seed2Size x * (2 * x.1.1 + 12) + 5

private theorem seed2Bank_cost (x : Seed2In) : seed2BankPlan.cost x ≤ seed2Work x := by
  change ((List.range (seed2Size x)).map (fun i => seed2VisitPlan.cost (x, i) + 5)).sum +
    seed2Size x + 5 ≤ _
  have hs : ((List.range (seed2Size x)).map (fun i => seed2VisitPlan.cost (x, i) + 5)).sum ≤
      seed2Size x * (2 * x.1.1 + 11) := by
    calc _ ≤ ((List.range (seed2Size x)).map (fun _ => 2 * x.1.1 + 11)).sum := by
          apply List.sum_le_sum
          intro i hi
          have hi' := List.mem_range.mp hi
          have hL : 0 < x.1.1 := by
            by_contra h0; push Not at h0; have hz : x.1.1 = 0 := Nat.le_zero.mp h0
            simp [seed2Size, hz] at hi'
          have hd : i % x.1.1 < x.1.1 := Nat.mod_lt _ hL
          have hvc := seed2Visit_cost (x, i)
          dsimp only at hvc
          omega
      _ = _ := by simp [List.map_const']
  unfold seed2Work
  rw [Nat.mul_add _ _ 12, Nat.mul_add _ _ 11] at *
  omega

private instance : Growth seed2Size := by unfold seed2Size; infer_instance
private instance : Growth seed2Work := by unfold seed2Work; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 4000000 in
-- Tabulated Stage 2 binary-bank seeder with bit-level candidate transfer.
noncomputable def seedStage2BankRegion : VerifiedRegion seed2Bank :=
  verified_bounded(seed2BankPlan, seed2Work, seed2Bank_cost)

theorem seedStage2Bank_cost_le (x : Seed2In) :
    seedStage2BankRegion.plan.cost x ≤ 300 * (x.1.1 + 1) ^ 2 * (x.1.2 + 1) := by
  change seed2Work x ≤ _
  unfold seed2Work seed2Size
  nlinarith [Nat.zero_le (x.1.1 * x.1.1 * x.1.2), Nat.zero_le (x.1.1 * x.1.2)]

/-- Mathematical decoded word at Stage 1 output index `3 + u` from an arbitrary `bank1`
(always `< 2 ^ L1`!). -/
def bankWordVal (L1 inLen1 : ℕ) (bank1 : List ℕ) (u : ℕ) : ℕ :=
  let srcSlot := 16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1)
  Bits.decode (List.ofFn fun d : Fin L1 => bank1.getD (srcSlot * L1 + d.val) 0 % 2)

private theorem bits_decode_lt (bits : List ℕ) (hb : ∀ b ∈ bits, b < 2) :
    Bits.decode bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [Bits.decode]
  | cons b tl ih =>
    have hb0 : b < 2 := hb b List.mem_cons_self
    have htl : Bits.decode tl < 2 ^ tl.length := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    change b + 2 * Bits.decode tl < 2 ^ (tl.length + 1)
    rw [pow_succ]; omega

private theorem bits_encode_decode_bits (L : ℕ) (bits : List ℕ)
    (hlen : bits.length = L) (hb : ∀ b ∈ bits, b < 2) :
    Bits.encode L (Bits.decode bits) = bits := by
  induction L generalizing bits with
  | zero => cases bits <;> simp [Bits.encode] at hlen ⊢
  | succ L ih =>
    cases bits with
    | nil => simp at hlen
    | cons b tl =>
      have hlen' : tl.length = L := by simpa using hlen
      have hb0 : b < 2 := hb b List.mem_cons_self
      have hbtl : ∀ x ∈ tl, x < 2 := fun x hx => hb x (List.mem_cons_of_mem _ hx)
      change (b + 2 * Bits.decode tl) % 2 :: Bits.encode L ((b + 2 * Bits.decode tl) / 2) = b :: tl
      have hm : (b + 2 * Bits.decode tl) % 2 = b := by omega
      have hd : (b + 2 * Bits.decode tl) / 2 = Bits.decode tl := by omega
      rw [hm, hd, ih tl hlen' hbtl]

theorem bankWordVal_lt (L1 inLen1 : ℕ) (bank1 : List ℕ) (u : ℕ) :
    bankWordVal L1 inLen1 bank1 u < 2 ^ L1 := by
  unfold bankWordVal
  have hlt := bits_decode_lt
    (List.ofFn fun d : Fin L1 => bank1.getD ((16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1)) * L1 + d.val) 0 % 2)
    (fun b hb => by
      obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hb
      exact Nat.mod_lt _ (by decide))
  simpa using hlt

theorem bankWordVal_bit (L1 inLen1 : ℕ) (bank1 : List ℕ) (u d : ℕ) :
    Write.quotient (bankWordVal L1 inLen1 bank1 u) d % 2 =
      if d < L1 then
        bank1.getD ((16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1)) * L1 + d) 0 % 2
      else 0 := by
  by_cases hd : d < L1
  · rw [if_pos hd, ← Write.encode_digit L1 _ d hd]
    set bits := List.ofFn fun k : Fin L1 =>
      bank1.getD ((16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1)) * L1 + k.val) 0 % 2
    have hlen : bits.length = L1 := List.length_ofFn
    have hb : ∀ b ∈ bits, b < 2 := fun b hb => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb; exact Nat.mod_lt _ (by decide)
    change Coordinates.read (Bits.encode L1 (Bits.decode bits)) d = _
    rw [bits_encode_decode_bits L1 bits hlen hb]
    unfold Coordinates.read
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hd)]
    simp [bits]
  · rw [if_neg hd, Write.quotient_eq]
    have hlt : bankWordVal L1 inLen1 bank1 u < 2 ^ d :=
      (bankWordVal_lt L1 inLen1 bank1 u).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hd))
    rw [Nat.div_eq_of_lt hlt]

/-- Decode a candidate `List FixedGrid.Parts` of length `len` starting at offset `off` inside
Stage 1's output lists (`u = off + 1 + 2 * i`). -/
def decodeBankParts (L1 inLen1 : ℕ) (bank1 : List ℕ) (off len : ℕ) : List FixedGrid.Parts :=
  (List.range len).map fun i =>
    (bankWordVal L1 inLen1 bank1 (off + 1 + 2 * i),
     bankWordVal L1 inLen1 bank1 (off + 1 + 2 * i + 1))

theorem decodeBankParts_length (L1 inLen1 : ℕ) (bank1 : List ℕ) (off len : ℕ) :
    (decodeBankParts L1 inLen1 bank1 off len).length = len := by
  simp [decodeBankParts]

theorem decodeBankParts_lt (L1 inLen1 : ℕ) (bank1 : List ℕ) (off len : ℕ) :
    ∀ v ∈ Code.encode (Value := ℕ) (decodeBankParts L1 inLen1 bank1 off len),
      v < max (len + 1) (2 ^ L1) := by
  intro v hv
  set ps := decodeBankParts L1 inLen1 bank1 off len
  have henc : Code.encode (Value := ℕ) ps = ps.length :: ps.flatMap (Code.encode (Value := ℕ)) := rfl
  rw [henc, List.mem_cons] at hv
  rcases hv with rfl | hv
  · rw [decodeBankParts_length]; exact lt_of_lt_of_le (Nat.lt_succ_self len) (le_max_left _ _)
  · obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    rw [code_encode_parts] at hvp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
    rcases hvp with rfl | rfl
    · exact (bankWordVal_lt L1 inLen1 bank1 _).trans_le (le_max_right _ _)
    · exact (bankWordVal_lt L1 inLen1 bank1 _).trans_le (le_max_right _ _)

set_option maxHeartbeats 1500000 in
-- 22-case check of power-of-two seed slots for Stage 2 binary bank exactness.
/-- **Unconditional exactness of `seed2Bank`:** for ANY `bank1 : List ℕ` (even on a bad tape!),
`seed2Bank` equals `MachineKit.Wide.seed L2 T2 (Code.encode inp2)` for the concrete
`inp2 : HighStage2In` with `candA = (decodeBankParts ..., decodeBankParts ...)` and
`candB = (decodeBankParts ..., decodeBankParts ...)`, whose words are all `< 2^L1`! -/
theorem seed2Bank_exact (L2 T2 L1 inLen1 : ℕ) (h : ParsedHigh) (bs : CircuitStore)
    (w : WideSeeds) (b_eval W_eval tps a_num b_num lenA1 lenA2 lenB1 lenB2 : ℕ)
    (bank1 : List ℕ) (ex : PowExps7)
    (hB : w.B = 2 ^ ex.1) (hZ : w.Z = 2 ^ ex.2.1) (hK : w.kappaPow = 2 ^ ex.2.2.1)
    (hM : w.metricCap = 2 ^ ex.2.2.2.1) (hHW : w.hierWidthPow = 2 ^ ex.2.2.2.2.1)
    (hFl : w.floorScale = 2 ^ ex.2.2.2.2.2.1) (hSe : Precision.scale b_eval = 2 ^ ex.2.2.2.2.2.2) :
    let baseCode := Code.encode (Value := ℕ) (h, bs)
    let seedWords2 : List ℕ :=
      [w.ell, w.unit, w.kappaBits, w.widthBase, 0, 0, 0, w.reps, w.fuel, 0,
       w.hierBudget, 0, w.hierGameExp, 0, w.quality, w.overlap,
       b_eval, 0, W_eval, tps, a_num, b_num]
    let offA2 := 1 + 2 * lenA1
    let offB1 := offA2 + 1 + 2 * lenA2
    let offB2 := offB1 + 1 + 2 * lenB1
    let candA : List FixedGrid.Parts × List FixedGrid.Parts :=
      (decodeBankParts L1 inLen1 bank1 0 lenA1, decodeBankParts L1 inLen1 bank1 offA2 lenA2)
    let candB : List FixedGrid.Parts × List FixedGrid.Parts :=
      (decodeBankParts L1 inLen1 bank1 offB1 lenB1, decodeBankParts L1 inLen1 bank1 offB2 lenB2)
    let inp2 : HighStage2In :=
      (h, bs, (w, (b_eval, Precision.scale b_eval, W_eval), tps), (a_num, b_num), candA, candB)
    seed2Bank ((L2, T2), (L1, inLen1), (baseCode.length, ex), (lenA1, lenA2, lenB1, lenB2),
      baseCode, seedWords2, bank1) =
      MachineKit.Wide.seed L2 T2 (Code.encode (Value := ℕ) inp2) := by
  intro baseCode seedWords2 offA2 offB1 offB2 candA candB inp2
  set payload := Code.encode (Value := ℕ) inp2
  set seedIn : Seed2In :=
    ((L2, T2), (L1, inLen1), (baseCode.length, ex), (lenA1, lenA2, lenB1, lenB2),
      baseCode, seedWords2, bank1)
  set pref2 := [w.ell, w.unit, w.kappaBits, w.widthBase, w.B, w.Z, w.kappaPow, w.reps, w.fuel, w.metricCap,
       w.hierBudget, w.hierWidthPow, w.hierGameExp, w.floorScale, w.quality, w.overlap,
       b_eval, Precision.scale b_eval, W_eval, tps, a_num, b_num]
  have hpref2_eq : Code.encode (Value := ℕ)
      ((w, (b_eval, Precision.scale b_eval, W_eval), tps), (a_num, b_num)) = pref2 := by
    rcases w with ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩⟩
    rfl
  set cA1 := Code.encode (Value := ℕ) candA.1
  set cA2 := Code.encode (Value := ℕ) candA.2
  set cB1 := Code.encode (Value := ℕ) candB.1
  set cB2 := Code.encode (Value := ℕ) candB.2
  have hcA1_len : cA1.length = 1 + 2 * lenA1 := by
    change (candA.1.length :: candA.1.flatMap (Code.encode (Value := ℕ))).length = _
    rw [List.length_cons, flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl),
      decodeBankParts_length]; omega
  have hcA2_len : cA2.length = 1 + 2 * lenA2 := by
    change (candA.2.length :: candA.2.flatMap (Code.encode (Value := ℕ))).length = _
    rw [List.length_cons, flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl),
      decodeBankParts_length]; omega
  have hcB1_len : cB1.length = 1 + 2 * lenB1 := by
    change (candB.1.length :: candB.1.flatMap (Code.encode (Value := ℕ))).length = _
    rw [List.length_cons, flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl),
      decodeBankParts_length]; omega
  have hcB2_len : cB2.length = 1 + 2 * lenB2 := by
    change (candB.2.length :: candB.2.flatMap (Code.encode (Value := ℕ))).length = _
    rw [List.length_cons, flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl),
      decodeBankParts_length]; omega
  have hpay_eq : payload = baseCode ++ pref2 ++ cA1 ++ cA2 ++ cB1 ++ cB2 := by
    change Code.encode (Value := ℕ) h ++ (Code.encode (Value := ℕ) bs ++
      (Code.encode (Value := ℕ) (w, (b_eval, Precision.scale b_eval, W_eval), tps) ++
       (Code.encode (Value := ℕ) (a_num, b_num) ++ ((cA1 ++ cA2) ++ (cB1 ++ cB2))))) = _
    have h1 : Code.encode (Value := ℕ) (w, (b_eval, Precision.scale b_eval, W_eval), tps) ++
        Code.encode (Value := ℕ) (a_num, b_num) = pref2 := hpref2_eq
    change _ = (Code.encode (Value := ℕ) h ++ Code.encode (Value := ℕ) bs) ++ pref2 ++ cA1 ++ cA2 ++ cB1 ++ cB2
    rw [← h1]
    simp only [List.append_assoc]
  have hpay_len : payload.length = seed2PayloadLen seedIn := by
    rw [hpay_eq]
    simp only [seed2PayloadLen, seedIn, List.length_append, hcA1_len, hcA2_len, hcB1_len, hcB2_len,
      show pref2.length = 22 from rfl]
    omega
  -- Helper: element of `Code.encode (decodeBankParts L1 inLen1 bank1 off len)`
  have hpart_get : ∀ off len k (hk : k < 1 + 2 * len),
      (Code.encode (Value := ℕ) (decodeBankParts L1 inLen1 bank1 off len))[k]'(by
        change k < ((decodeBankParts L1 inLen1 bank1 off len).length ::
          (decodeBankParts L1 inLen1 bank1 off len).flatMap (Code.encode (Value := ℕ))).length
        rw [List.length_cons, flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl),
          decodeBankParts_length]; omega) =
      if k = 0 then len else bankWordVal L1 inLen1 bank1 (off + k) := by
    intro off len k hk
    cases k with
    | zero =>
      change (decodeBankParts L1 inLen1 bank1 off len).length = len
      exact decodeBankParts_length _ _ _ _ _
    | succ k =>
      have hk' : k < ((decodeBankParts L1 inLen1 bank1 off len).flatMap (Code.encode (Value := ℕ))).length := by
        rw [flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl), decodeBankParts_length]; omega
      change ((decodeBankParts L1 inLen1 bank1 off len).flatMap (Code.encode (Value := ℕ)))[k]'hk' = _
      rw [flatMap_getElem_stride _ _ 2 (by decide) (fun p _ => by rw [code_encode_parts]; rfl) k hk']
      have hdiv : k / 2 < (decodeBankParts L1 inLen1 bank1 off len).length := by
        rw [decodeBankParts_length]; omega
      rw [List.getD_eq_getElem _ _ hdiv]
      simp only [decodeBankParts, List.getElem_map, List.getElem_range, code_encode_parts,
        Nat.succ_ne_zero, ite_false]
      have hmod : k % 2 < 2 := Nat.mod_lt k (by decide)
      have hdiv2 : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
      by_cases hm : k % 2 = 0
      · rw [hm]; simp only [List.getElem?_cons_zero, Option.getD_some]
        congr 1; omega
      · have hm1 : k % 2 = 1 := by omega
        rw [hm1]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        congr 1; omega
  apply List.ext_getElem
  · simp [seed2Bank, seed_length, seed2Size, seedIn]
  · intro i hi hj
    have hi' : i < (16 + T2 + T2) * L2 := by simpa [seed2Bank, seed2Size, seedIn] using hi
    have hL2 : 0 < L2 := by
      by_contra h0; push Not at h0; have hz : L2 = 0 := Nat.le_zero.mp h0; simp [hz] at hi'
    set s := i / L2
    set d := i % L2
    have hs : s < 16 + T2 + T2 := (Nat.div_lt_iff_lt_mul hL2).2 hi'
    have hd : d < L2 := Nat.mod_lt _ hL2
    have he : s * L2 + d = i := by
      have hh := Nat.div_add_mod i L2; rw [Nat.mul_comm] at hh; exact hh
    have hslice := packBits_slice L2 (16 + T2 + T2) (seedValue T2 payload) hs
    have hread := congrArg (fun ys : List ℕ => Coordinates.read ys d) hslice
    change Coordinates.read (((packBits L2 (16 + T2 + T2) (seedValue T2 payload)).drop (s * L2)).take L2) d =
      Coordinates.read (Bits.encode L2 (seedValue T2 payload s)) d at hread
    rw [Write.encode_digit L2 (seedValue T2 payload s) d hd] at hread
    unfold Coordinates.read at hread
    rw [List.getElem?_take_of_lt hd, List.getElem?_drop, he] at hread
    change (MachineKit.Wide.seed L2 T2 payload)[i]?.getD 0 = _ at hread
    rw [List.getElem?_eq_getElem hj] at hread
    simp only [Option.getD_some] at hread
    rw [hread]
    simp only [seed2Bank, List.getElem_map, List.getElem_range]
    change seed2Cell seedIn i = Write.quotient (seedValue T2 payload s) d % 2
    unfold seed2Cell Write.finishCell seed2Selector seed2Scalar
    dsimp only [seedIn]
    have hsel_eq : (if s < 16 then 1 else if 16 + T2 ≤ s then 1 else
        if s - 16 < 3 then 1 else
          if seed2PayloadLen seedIn ≤ (s - 16 - 3) / 3 then 1 else
            if (s - 16 - 3) % 3 = 0 then (if d = 0 then 2 else 1) else
              if (s - 16 - 3) % 3 = 2 then 1 else
                if (s - 16 - 3) / 3 < baseCode.length then 0 else
                  if (s - 16 - 3) / 3 < baseCode.length + 22 then
                    seed1PowSelector ex ((s - 16 - 3) / 3 - baseCode.length) d
                  else
                    if (s - 16 - 3) / 3 - (baseCode.length + 22) = 0 then 0 else
                      if (s - 16 - 3) / 3 - (baseCode.length + 22) = offA2 then 0 else
                        if (s - 16 - 3) / 3 - (baseCode.length + 22) = offB1 then 0 else
                          if (s - 16 - 3) / 3 - (baseCode.length + 22) = offB2 then 0 else
                            if d < L1 then
                              if bank1.getD ((16 + (3 + 3 * inLen1 + 3 * (3 + ((s - 16 - 3) / 3 - (baseCode.length + 22))) + 1)) * L1 + d) 0 % 2 = 1 then 2 else 1
                            else 1) =
        seed2Selector seedIn i := rfl
    have hsca_eq : (if s < 19 then 0 else
        if (s - 19) / 3 < baseCode.length then baseCode.getD ((s - 19) / 3) 0 else
          if (s - 19) / 3 < baseCode.length + 22 then seedWords2.getD ((s - 19) / 3 - baseCode.length) 0 else
            if (s - 19) / 3 - (baseCode.length + 22) = 0 then lenA1 else
              if (s - 19) / 3 - (baseCode.length + 22) = offA2 then lenA2 else
                if (s - 19) / 3 - (baseCode.length + 22) = offB1 then lenB1 else lenB2) =
        seed2Scalar seedIn i := rfl
    change (if seed2Selector seedIn i = 0 then Write.quotient (seed2Scalar seedIn i) d % 2 else seed2Selector seedIn i - 1) = _
    rw [← hsel_eq, ← hsca_eq]
    by_cases hs16 : s < 16
    · rw [if_pos hs16]
      have hsv : seedValue T2 payload s = 0 := by unfold seedValue; simp [hs16]
      rw [hsv]; simp [Write.quotient_eq]
    · rw [if_neg hs16]
      by_cases hsT' : 16 + T2 ≤ s
      · rw [if_pos hsT']
        have hsv : seedValue T2 payload s = 0 := by
          unfold seedValue; rw [if_neg hs16, if_neg (by omega)]
        rw [hsv]; simp [Write.quotient_eq]
      · rw [if_neg hsT']
        have hsT : s < 16 + T2 := by omega
        have hsv : seedValue T2 payload s = (initial payload).tape (s - 16) := by
          unfold seedValue; rw [if_neg (by omega), if_pos hsT]
        rw [hsv, initial_tape_eq]
        set t := s - 16
        by_cases ht3 : t < 3
        · rw [if_pos ht3, if_pos ht3]; simp [Write.quotient_eq]
        · rw [if_neg ht3, if_neg ht3]
          set j := (t - 3) / 3
          set r := (t - 3) % 3
          rw [hpay_len]
          by_cases hj : seed2PayloadLen seedIn ≤ j
          · rw [if_pos hj, if_pos hj]; simp [Write.quotient_eq]
          · rw [if_neg hj, if_neg hj]
            by_cases hr0 : r = 0
            · rw [if_pos hr0, if_pos hr0]
              have h1 : Write.quotient 1 d % 2 = if d = 0 then 1 else 0 := by
                simpa using Write.power_digit 0 d
              rw [h1]; by_cases hd0 : d = 0 <;> simp [hd0]
            · rw [if_neg hr0, if_neg hr0]
              have hr3 : r < 3 := Nat.mod_lt _ (by decide)
              by_cases hr2 : r = 2
              · rw [if_pos hr2, if_neg (by omega : r ≠ 1)]; simp [Write.quotient_eq]
              · rw [if_neg hr2, if_pos (by omega : r = 1)]
                have hs19 : ¬ s < 19 := by omega
                have hj_eq : (s - 19) / 3 = j := by
                  dsimp only [j, t]; rw [show s - 16 - 3 = s - 19 by omega]
                have hj_lt : j < payload.length := by rw [hpay_len]; exact Nat.lt_of_not_ge hj
                rw [List.getD_eq_getElem _ _ hj_lt]
                have hpref_len : pref2.length = 22 := rfl
                by_cases hjb : j < baseCode.length
                · rw [if_pos hjb]
                  simp only [ite_true]; rw [if_neg hs19, hj_eq, if_pos hjb]
                  have hget : payload[j] = baseCode.getD j 0 := by
                    simp only [hpay_eq]
                    rw [List.getElem_append_left (by simp; omega),
                        List.getElem_append_left (by simp; omega),
                        List.getElem_append_left (by simp; omega),
                        List.getElem_append_left (by simp; omega),
                        List.getElem_append_left hjb, List.getD_eq_getElem _ _ hjb]
                  rw [hget]
                · rw [if_neg hjb]
                  by_cases hjs : j < baseCode.length + 22
                  · rw [if_pos hjs, if_neg hs19, hj_eq, if_neg hjb, if_pos hjs]
                    have hget : payload[j] = pref2.getD (j - baseCode.length) 0 := by
                      simp only [hpay_eq]
                      rw [List.getElem_append_left (by simp [hpref_len]; omega),
                          List.getElem_append_left (by simp [hpref_len]; omega),
                          List.getElem_append_left (by simp [hpref_len]; omega),
                          List.getElem_append_left (by simp [hpref_len]; omega),
                          List.getElem_append_right (Nat.le_of_not_lt hjb),
                          List.getD_eq_getElem _ _ (by omega)]
                    rw [hget]
                    set k := j - baseCode.length
                    have hk22 : k < 22 := by omega
                    interval_cases k
                    all_goals
                      simp only [seed1PowSelector, ite_true, ite_false, pref2, seedWords2,
                        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                        hB, hZ, hK, hM, hHW, hFl, hSe]
                      first | rfl | exact finish_pow _ _ d
                  · rw [if_neg hjs]
                    set u := j - (baseCode.length + 22)
                    have hu_lt : u < 4 + 2 * lenA1 + 2 * lenA2 + 2 * lenB1 + 2 * lenB2 := by
                      rw [hpay_len] at hj_lt; dsimp only [seed2PayloadLen, seedIn] at hj_lt; omega
                    have hpay_u : payload[j] =
                        if u = 0 then lenA1
                        else if u = offA2 then lenA2
                        else if u = offB1 then lenB1
                        else if u = offB2 then lenB2
                        else bankWordVal L1 inLen1 bank1 u := by
                      simp only [hpay_eq]
                      by_cases hu1 : u < offA2
                      · rw [List.getElem_append_left (by simp [hpref_len, hcA1_len, offA2]; omega),
                            List.getElem_append_left (by simp [hpref_len, hcA1_len, offA2]; omega),
                            List.getElem_append_left (by simp [hpref_len, hcA1_len, offA2]; omega),
                            List.getElem_append_right (by simp [hpref_len]; omega)]
                        have hidx : j - (baseCode ++ pref2).length = u := by simp [hpref_len]; omega
                        have hp := hpart_get 0 lenA1 u (by dsimp only [offA2] at hu1; exact hu1)
                        simp only [Nat.zero_add] at hp
                        simp only [hidx]
                        rw [show cA1[u] = (if u = 0 then lenA1 else bankWordVal L1 inLen1 bank1 u) from hp]
                        by_cases hu0 : u = 0
                        · simp [hu0]
                        · simp [hu0, show u ≠ offA2 by omega, show u ≠ offB1 by omega, show u ≠ offB2 by omega]
                      · by_cases hu2 : u < offB1
                        · rw [List.getElem_append_left (by simp [hpref_len, hcA1_len, hcA2_len, offB1, offA2]; omega),
                              List.getElem_append_left (by simp [hpref_len, hcA1_len, hcA2_len, offB1, offA2]; omega),
                              List.getElem_append_right (by simp [hpref_len, hcA1_len, offA2]; omega)]
                          have hidx : j - (baseCode ++ pref2 ++ cA1).length = u - offA2 := by
                            simp [hpref_len, hcA1_len, offA2]; omega
                          have hp := hpart_get offA2 lenA2 (u - offA2) (by dsimp only [offB1, offA2] at *; omega)
                          simp only [hidx]
                          rw [show cA2[u - offA2] = (if u - offA2 = 0 then lenA2 else bankWordVal L1 inLen1 bank1 (offA2 + (u - offA2))) from hp]
                          have hadd : offA2 + (u - offA2) = u := by omega
                          rw [hadd]
                          by_cases hueq : u = offA2
                          · simp [hueq, show offA2 ≠ 0 by dsimp only [offA2]; omega]
                          · have hsubne : u - offA2 ≠ 0 := by omega
                            simp [hsubne, hueq, show u ≠ 0 by omega, show u ≠ offB1 by omega, show u ≠ offB2 by omega]
                        · by_cases hu3 : u < offB2
                          · rw [List.getElem_append_left (by simp [hpref_len, hcA1_len, hcA2_len, hcB1_len, offB2, offB1, offA2]; omega),
                                List.getElem_append_right (by simp [hpref_len, hcA1_len, hcA2_len, offB1, offA2]; omega)]
                            have hidx : j - (baseCode ++ pref2 ++ cA1 ++ cA2).length = u - offB1 := by
                              simp [hpref_len, hcA1_len, hcA2_len, offB1, offA2]; omega
                            have hp := hpart_get offB1 lenB1 (u - offB1) (by dsimp only [offB2, offB1] at *; omega)
                            simp only [hidx]
                            rw [show cB1[u - offB1] = (if u - offB1 = 0 then lenB1 else bankWordVal L1 inLen1 bank1 (offB1 + (u - offB1))) from hp]
                            have hadd : offB1 + (u - offB1) = u := by omega
                            rw [hadd]
                            by_cases hueq : u = offB1
                            · simp [hueq, show offB1 ≠ 0 by dsimp only [offB1, offA2]; omega,
                                show offB1 ≠ offA2 by dsimp only [offB1, offA2]; omega]
                            · have hsubne : u - offB1 ≠ 0 := by omega
                              simp [hsubne, hueq, show u ≠ 0 by omega, show u ≠ offA2 by omega, show u ≠ offB2 by omega]
                          · rw [List.getElem_append_right (by simp [hpref_len, hcA1_len, hcA2_len, hcB1_len, offB2, offB1, offA2]; omega)]
                            have hidx : j - (baseCode ++ pref2 ++ cA1 ++ cA2 ++ cB1).length = u - offB2 := by
                              simp [hpref_len, hcA1_len, hcA2_len, hcB1_len, offB2, offB1, offA2]; omega
                            have hp := hpart_get offB2 lenB2 (u - offB2) (by dsimp only [offB2, offB1, offA2] at *; omega)
                            simp only [hidx]
                            rw [show cB2[u - offB2] = (if u - offB2 = 0 then lenB2 else bankWordVal L1 inLen1 bank1 (offB2 + (u - offB2))) from hp]
                            have hadd : offB2 + (u - offB2) = u := by omega
                            rw [hadd]
                            by_cases hueq : u = offB2
                            · simp [hueq, show offB2 ≠ 0 by dsimp only [offB2, offB1, offA2]; omega,
                                show offB2 ≠ offA2 by dsimp only [offB2, offB1, offA2]; omega,
                                show offB2 ≠ offB1 by dsimp only [offB2, offB1, offA2]; omega]
                            · have hsubne : u - offB2 ≠ 0 := by omega
                              simp [hsubne, hueq, show u ≠ 0 by omega, show u ≠ offA2 by omega, show u ≠ offB1 by omega]
                    rw [hpay_u]
                    by_cases h0 : u = 0
                    · rw [if_pos h0, if_pos h0]; simp only [ite_true]
                      rw [if_neg hs19, hj_eq, if_neg hjb, if_neg hjs, if_pos h0]
                    · rw [if_neg h0, if_neg h0]
                      by_cases h1 : u = offA2
                      · rw [if_pos h1, if_pos h1]; simp only [ite_true]
                        rw [if_neg hs19, hj_eq, if_neg hjb, if_neg hjs, if_neg h0, if_pos h1]
                      · rw [if_neg h1, if_neg h1]
                        by_cases h2 : u = offB1
                        · rw [if_pos h2, if_pos h2]; simp only [ite_true]
                          rw [if_neg hs19, hj_eq, if_neg hjb, if_neg hjs, if_neg h0, if_neg h1, if_pos h2]
                        · rw [if_neg h2, if_neg h2]
                          by_cases h3 : u = offB2
                          · rw [if_pos h3, if_pos h3]; simp only [ite_true]
                            rw [if_neg hs19, hj_eq, if_neg hjb, if_neg hjs, if_neg h0, if_neg h1, if_neg h2]
                          · rw [if_neg h3, if_neg h3, bankWordVal_bit]
                            by_cases hd1 : d < L1
                            · rw [if_pos hd1, if_pos hd1]
                              set bit := bank1.getD ((16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1)) * L1 + d) 0 % 2
                              have hbit2 : bit < 2 := Nat.mod_lt _ (by decide)
                              by_cases hb1 : bit = 1
                              · rw [if_pos hb1, hb1]; rfl
                              · rw [if_neg hb1, show bit = 0 by omega]; rfl
                            · rw [if_neg hd1, if_neg hd1]; rfl

/-- When `bank1` represents Stage 1's output `out1 : HighStage1Out`, `readStage1Meta` and
`decodeBankParts` recover `out1` EXACTLY! -/
theorem stage1_bank_recover {L1 T1 inLen1 capAB m n : ℕ} {bank1 : List ℕ} {g1 : ℕ → ℕ}
    (hrep : Bank.Rep L1 (16 + T1 + T1) g1 bank1) (out1 : HighStage1Out)
    (hroom : 3 + 3 * (inLen1 + (Code.encode (Value := ℕ) out1).length) ≤ T1)
    (hfit : ∀ v ∈ Code.encode (Value := ℕ) out1, v < 2 ^ L1)
    (hpref : ∀ j (hj : j < (Code.encode (Value := ℕ) out1).length),
      g1 (16 + (3 + 3 * inLen1 + 3 * j + 1)) = (Code.encode (Value := ℕ) out1)[j])
    (hok : out1.1 ≤ 1) (ha : out1.2.1.1 ≤ capAB) (hb : out1.2.1.2 ≤ capAB)
    (hA1 : out1.2.2.1.1.length ≤ m) (hA2 : out1.2.2.1.2.length ≤ n)
    (hB1 : out1.2.2.2.1.length ≤ m) (hB2 : out1.2.2.2.2.length ≤ n) :
    let stMeta := (readStage1Meta ((L1, inLen1, capAB, m, n), bank1)).1
    let offA2 := 1 + 2 * out1.2.2.1.1.length
    let offB1 := offA2 + 1 + 2 * out1.2.2.1.2.length
    let offB2 := offB1 + 1 + 2 * out1.2.2.2.1.length
    stMeta = (out1.1, out1.2.1.1, out1.2.1.2,
      out1.2.2.1.1.length, out1.2.2.1.2.length, out1.2.2.2.1.length, out1.2.2.2.2.length) ∧
    decodeBankParts L1 inLen1 bank1 0 out1.2.2.1.1.length = out1.2.2.1.1 ∧
    decodeBankParts L1 inLen1 bank1 offA2 out1.2.2.1.2.length = out1.2.2.1.2 ∧
    decodeBankParts L1 inLen1 bank1 offB1 out1.2.2.2.1.length = out1.2.2.2.1 ∧
    decodeBankParts L1 inLen1 bank1 offB2 out1.2.2.2.2.length = out1.2.2.2.2 := by
  intro stMeta offA2 offB1 offB2
  set e := Code.encode (Value := ℕ) out1
  set cA1 := Code.encode (Value := ℕ) out1.2.2.1.1
  set cA2 := Code.encode (Value := ℕ) out1.2.2.1.2
  set cB1 := Code.encode (Value := ℕ) out1.2.2.2.1
  set cB2 := Code.encode (Value := ℕ) out1.2.2.2.2
  have hcA1_len : cA1.length = 1 + 2 * out1.2.2.1.1.length := by
    change (out1.2.2.1.1.length :: out1.2.2.1.1.flatMap (Code.encode (Value := ℕ))).length = _
    rw [List.length_cons, flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl)]; omega
  have hcA2_len : cA2.length = 1 + 2 * out1.2.2.1.2.length := by
    change (out1.2.2.1.2.length :: out1.2.2.1.2.flatMap (Code.encode (Value := ℕ))).length = _
    rw [List.length_cons, flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl)]; omega
  have hcB1_len : cB1.length = 1 + 2 * out1.2.2.2.1.length := by
    change (out1.2.2.2.1.length :: out1.2.2.2.1.flatMap (Code.encode (Value := ℕ))).length = _
    rw [List.length_cons, flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl)]; omega
  have hcB2_len : cB2.length = 1 + 2 * out1.2.2.2.2.length := by
    change (out1.2.2.2.2.length :: out1.2.2.2.2.flatMap (Code.encode (Value := ℕ))).length = _
    rw [List.length_cons, flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl)]; omega
  have he_eq : e = [out1.1, out1.2.1.1, out1.2.1.2] ++ cA1 ++ cA2 ++ cB1 ++ cB2 := by
    rcases out1 with ⟨ok, ⟨a, b⟩, ⟨fA, pA⟩, ⟨fB, pB⟩⟩
    change [ok] ++ (([a] ++ [b]) ++ ((cA1 ++ cA2) ++ (cB1 ++ cB2))) = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have he_len : e.length = 3 + offB2 + (1 + 2 * out1.2.2.2.2.length) := by
    rw [he_eq]; simp only [List.length_append, List.length_cons, List.length_nil,
      hcA1_len, hcA2_len, hcB1_len, hcB2_len, offB2, offB1, offA2]; omega
  -- Helper: `Read.cell` recovers `min cap e[j]`
  have hcell : ∀ cap j (hj : j < e.length),
      Read.cell (L1, inLen1, cap, bank1) j = min cap e[j] := by
    intro cap j hj
    have hs : 16 + (3 + 3 * inLen1 + 3 * j + 1) < 16 + T1 + T1 := by omega
    change min cap (Bits.decode (Bank.read (L1, 16 + (3 + 3 * inLen1 + 3 * j + 1), bank1)).1) = _
    rw [Bank.read_rep hrep _ hs, hpref j hj, Bits.decode_encode (hfit _ (List.getElem_mem hj))]
  -- Helper: `bankWordVal` recovers `e[3 + u]`
  have hword : ∀ u (hu : 3 + u < e.length), bankWordVal L1 inLen1 bank1 u = e[3 + u] := by
    intro u hu
    have hs : 16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1) < 16 + T1 + T1 := by omega
    have hslice := hrep.2 _ hs
    have hbits_eq : (List.ofFn fun d : Fin L1 =>
        bank1.getD ((16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1)) * L1 + d.val) 0 % 2) =
        Bits.encode L1 (g1 (16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1))) := by
      apply List.ext_getElem
      · simp
      · intro d h1 h2
        have hd : d < L1 := by simpa using h1
        rw [List.getElem_ofFn]
        have hread := congrArg (fun ys : List ℕ => Coordinates.read ys d) hslice
        change Coordinates.read ((bank1.drop ((16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1)) * L1)).take L1) d =
          Coordinates.read (Bits.encode L1 (g1 (16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1)))) d at hread
        unfold Coordinates.read at hread
        rw [List.getElem?_take_of_lt hd, List.getElem?_drop] at hread
        have hlt_b : (16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1)) * L1 + d < bank1.length := by
          rw [hrep.1]
          have hmul : (16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1) + 1) * L1 ≤ (16 + T1 + T1) * L1 :=
            Nat.mul_le_mul_right L1 hs
          rw [Nat.succ_mul] at hmul; omega
        rw [List.getElem?_eq_getElem hlt_b, Option.getD_some] at hread
        rw [List.getElem?_eq_getElem (by simpa using hd), Option.getD_some] at hread
        rw [List.getD_eq_getElem _ _ hlt_b, hread]
        have hbit_lt : (Bits.encode L1 (g1 (16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1))))[d]'(by simpa using hd) < 2 := by
          have := Write.encode_digit L1 (g1 (16 + (3 + 3 * inLen1 + 3 * (3 + u) + 1))) d hd
          unfold Coordinates.read at this
          rw [List.getElem?_eq_getElem (by simpa using hd), Option.getD_some] at this
          rw [this]; exact Nat.mod_lt _ (by decide)
        exact Nat.mod_eq_of_lt hbit_lt
    unfold bankWordVal
    dsimp only
    rw [hbits_eq, hpref (3 + u) hu, Bits.decode_encode (hfit _ (List.getElem_mem hu))]
  -- Recover the 7 metadata slots
  have he0 : e[0]'(by omega) = out1.1 := by simp [he_eq]
  have he1 : e[1]'(by omega) = out1.2.1.1 := by simp [he_eq]
  have he2 : e[2]'(by omega) = out1.2.1.2 := by simp [he_eq]
  have he3 : e[3]'(by omega) = out1.2.2.1.1.length := by
    simp only [he_eq]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len]; omega),
        List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len]; omega),
        List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len]; omega),
        List.getElem_append_right (by simp)]
    rfl
  have he4 : e[4 + 2 * out1.2.2.1.1.length]'(by omega) = out1.2.2.1.2.length := by
    simp only [he_eq]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len, hcA2_len]; omega),
        List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len, hcA2_len]; omega),
        List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len]; omega)]
    have hsub : 4 + 2 * out1.2.2.1.1.length - ([out1.1, out1.2.1.1, out1.2.1.2] ++ cA1).length = 0 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len]; omega
    simp only [hsub]; rfl
  have he5 : e[5 + 2 * out1.2.2.1.1.length + 2 * out1.2.2.1.2.length]'(by omega) = out1.2.2.2.1.length := by
    simp only [he_eq]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len, hcA2_len, hcB1_len]; omega),
        List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len, hcA2_len]; omega)]
    have hsub : 5 + 2 * out1.2.2.1.1.length + 2 * out1.2.2.1.2.length -
        ([out1.1, out1.2.1.1, out1.2.1.2] ++ cA1 ++ cA2).length = 0 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len, hcA2_len]; omega
    simp only [hsub]; rfl
  have he6 : e[6 + 2 * out1.2.2.1.1.length + 2 * out1.2.2.1.2.length + 2 * out1.2.2.2.1.length]'(by omega) =
      out1.2.2.2.2.length := by
    simp only [he_eq]
    rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len, hcA2_len, hcB1_len]; omega)]
    have hsub : 6 + 2 * out1.2.2.1.1.length + 2 * out1.2.2.1.2.length + 2 * out1.2.2.2.1.length -
        ([out1.1, out1.2.1.1, out1.2.1.2] ++ cA1 ++ cA2 ++ cB1).length = 0 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hcA1_len, hcA2_len, hcB1_len]; omega
    simp only [hsub]; rfl
  -- Helper for recovering one `List FixedGrid.Parts`
  have hlist_rec : ∀ (ps : List FixedGrid.Parts) (off : ℕ),
      (∀ i (hi : i < ps.length),
        ∃ (h1 : 3 + (off + 1 + 2 * i) < e.length) (h2 : 3 + (off + 1 + 2 * i + 1) < e.length),
          e[3 + (off + 1 + 2 * i)]'h1 = ps[i].1 ∧ e[3 + (off + 1 + 2 * i + 1)]'h2 = ps[i].2) →
      decodeBankParts L1 inLen1 bank1 off ps.length = ps := by
    intro ps off hps
    apply List.ext_getElem
    · simp [decodeBankParts]
    · intro i h1 h2
      simp only [decodeBankParts, List.getElem_map, List.getElem_range]
      obtain ⟨hu1, hu2, heq1, heq2⟩ := hps i h2
      rw [hword _ hu1, hword _ hu2, heq1, heq2]
  have hparts_elem : ∀ (ps : List FixedGrid.Parts) (i : ℕ) (hi : i < ps.length),
      (Code.encode (Value := ℕ) ps)[1 + 2 * i]'(by
        change 1 + 2 * i < (ps.length :: ps.flatMap (Code.encode (Value := ℕ))).length
        rw [List.length_cons, flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl)]; omega) = ps[i].1 ∧
      (Code.encode (Value := ℕ) ps)[1 + 2 * i + 1]'(by
        change 1 + 2 * i + 1 < (ps.length :: ps.flatMap (Code.encode (Value := ℕ))).length
        rw [List.length_cons, flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl)]; omega) = ps[i].2 := by
    intro ps i hi
    have hfl_len : (ps.flatMap (Code.encode (Value := ℕ))).length = 2 * ps.length :=
      flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl)
    constructor
    · have hidx : (Code.encode (Value := ℕ) ps)[1 + 2 * i]'(by
          change 1 + 2 * i < (ps.length :: ps.flatMap (Code.encode (Value := ℕ))).length
          rw [List.length_cons, hfl_len]; omega) =
        (Code.encode (Value := ℕ) ps)[(2 * i) + 1]'(by
          change (2 * i) + 1 < (ps.length :: ps.flatMap (Code.encode (Value := ℕ))).length
          rw [List.length_cons, hfl_len]; omega) := by congr 1; omega
      rw [hidx]
      change (ps.flatMap (Code.encode (Value := ℕ)))[2 * i]'(by rw [hfl_len]; omega) = ps[i].1
      rw [flatMap_getElem_stride _ _ 2 (by decide) (fun p _ => by rw [code_encode_parts]; rfl) (2 * i) (by rw [hfl_len]; omega)]
      simp [Nat.mul_div_cancel_left _ (by decide : 0 < 2), List.getElem?_eq_getElem hi, code_encode_parts]
    · have hidx : (Code.encode (Value := ℕ) ps)[1 + 2 * i + 1]'(by
          change 1 + 2 * i + 1 < (ps.length :: ps.flatMap (Code.encode (Value := ℕ))).length
          rw [List.length_cons, hfl_len]; omega) =
        (Code.encode (Value := ℕ) ps)[(2 * i + 1) + 1]'(by
          change (2 * i + 1) + 1 < (ps.length :: ps.flatMap (Code.encode (Value := ℕ))).length
          rw [List.length_cons, hfl_len]; omega) := by congr 1; omega
      rw [hidx]
      change (ps.flatMap (Code.encode (Value := ℕ)))[2 * i + 1]'(by rw [hfl_len]; omega) = ps[i].2
      rw [flatMap_getElem_stride _ _ 2 (by decide) (fun p _ => by rw [code_encode_parts]; rfl) (2 * i + 1) (by rw [hfl_len]; omega)]
      have hd : (2 * i + 1) / 2 = i := by omega
      have hm : (2 * i + 1) % 2 = 1 := by omega
      simp [hd, hm, List.getElem?_eq_getElem hi, code_encode_parts]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [stMeta, readStage1Meta]
    rw [hcell 1 0 (by omega), he0, min_eq_right hok]
    rw [hcell capAB 1 (by omega), he1, min_eq_right ha]
    rw [hcell capAB 2 (by omega), he2, min_eq_right hb]
    rw [hcell m 3 (by omega), he3, min_eq_right hA1]
    rw [hcell n (4 + 2 * out1.2.2.1.1.length) (by omega), he4, min_eq_right hA2]
    rw [hcell m (5 + 2 * out1.2.2.1.1.length + 2 * out1.2.2.1.2.length) (by omega), he5, min_eq_right hB1]
    rw [hcell n (6 + 2 * out1.2.2.1.1.length + 2 * out1.2.2.1.2.length + 2 * out1.2.2.2.1.length) (by omega), he6, min_eq_right hB2]
  · refine hlist_rec out1.2.2.1.1 0 fun i hi => ⟨by omega, by omega, ?_, ?_⟩
    · simp only [he_eq]
      rw [List.getElem_append_left (by simp [hcA1_len]; omega),
          List.getElem_append_left (by simp [hcA1_len]; omega),
          List.getElem_append_left (by simp [hcA1_len]; omega),
          List.getElem_append_right (by simp)]
      simpa using (hparts_elem out1.2.2.1.1 i hi).1
    · simp only [he_eq]
      rw [List.getElem_append_left (by simp [hcA1_len]; omega),
          List.getElem_append_left (by simp [hcA1_len]; omega),
          List.getElem_append_left (by simp [hcA1_len]; omega),
          List.getElem_append_right (by simp)]
      simpa using (hparts_elem out1.2.2.1.1 i hi).2
  · refine hlist_rec out1.2.2.1.2 offA2 fun i hi => ⟨by omega, by omega, ?_, ?_⟩
    · simp only [he_eq]
      rw [List.getElem_append_left (by simp [hcA1_len, hcA2_len, offA2]; omega),
          List.getElem_append_left (by simp [hcA1_len, hcA2_len, offA2]; omega),
          List.getElem_append_right (by simp [hcA1_len, offA2]; omega)]
      have hsub : 3 + (offA2 + 1 + 2 * i) - ([out1.1, out1.2.1.1, out1.2.1.2] ++ cA1).length = 1 + 2 * i := by
        simp [hcA1_len, offA2]; omega
      simp only [hsub]; exact (hparts_elem out1.2.2.1.2 i hi).1
    · simp only [he_eq]
      rw [List.getElem_append_left (by simp [hcA1_len, hcA2_len, offA2]; omega),
          List.getElem_append_left (by simp [hcA1_len, hcA2_len, offA2]; omega),
          List.getElem_append_right (by simp [hcA1_len, offA2]; omega)]
      have hsub : 3 + (offA2 + 1 + 2 * i + 1) - ([out1.1, out1.2.1.1, out1.2.1.2] ++ cA1).length = 1 + 2 * i + 1 := by
        simp [hcA1_len, offA2]; omega
      simp only [hsub]; exact (hparts_elem out1.2.2.1.2 i hi).2
  · refine hlist_rec out1.2.2.2.1 offB1 fun i hi => ⟨by omega, by omega, ?_, ?_⟩
    · simp only [he_eq]
      rw [List.getElem_append_left (by simp [hcA1_len, hcA2_len, hcB1_len, offB1, offA2]; omega),
          List.getElem_append_right (by simp [hcA1_len, hcA2_len, offB1, offA2]; omega)]
      have hsub : 3 + (offB1 + 1 + 2 * i) - ([out1.1, out1.2.1.1, out1.2.1.2] ++ cA1 ++ cA2).length = 1 + 2 * i := by
        simp [hcA1_len, hcA2_len, offB1, offA2]; omega
      simp only [hsub]; exact (hparts_elem out1.2.2.2.1 i hi).1
    · simp only [he_eq]
      rw [List.getElem_append_left (by simp [hcA1_len, hcA2_len, hcB1_len, offB1, offA2]; omega),
          List.getElem_append_right (by simp [hcA1_len, hcA2_len, offB1, offA2]; omega)]
      have hsub : 3 + (offB1 + 1 + 2 * i + 1) - ([out1.1, out1.2.1.1, out1.2.1.2] ++ cA1 ++ cA2).length = 1 + 2 * i + 1 := by
        simp [hcA1_len, hcA2_len, offB1, offA2]; omega
      simp only [hsub]; exact (hparts_elem out1.2.2.2.1 i hi).2
  · refine hlist_rec out1.2.2.2.2 offB2 fun i hi => ⟨by omega, by omega, ?_, ?_⟩
    · simp only [he_eq]
      rw [List.getElem_append_right (by simp [hcA1_len, hcA2_len, hcB1_len, offB2, offB1, offA2]; omega)]
      have hsub : 3 + (offB2 + 1 + 2 * i) - ([out1.1, out1.2.1.1, out1.2.1.2] ++ cA1 ++ cA2 ++ cB1).length = 1 + 2 * i := by
        simp [hcA1_len, hcA2_len, hcB1_len, offB2, offB1, offA2]; omega
      simp only [hsub]; exact (hparts_elem out1.2.2.2.2 i hi).1
    · simp only [he_eq]
      rw [List.getElem_append_right (by simp [hcA1_len, hcA2_len, hcB1_len, offB2, offB1, offA2]; omega)]
      have hsub : 3 + (offB2 + 1 + 2 * i + 1) - ([out1.1, out1.2.1.1, out1.2.1.2] ++ cA1 ++ cA2 ++ cB1).length = 1 + 2 * i + 1 := by
        simp [hcA1_len, hcA2_len, hcB1_len, offB2, offB1, offA2]; omega
      simp only [hsub]; exact (hparts_elem out1.2.2.2.2 i hi).2

/-! ## 4. Stage 2 `Word.Output` capped readout (`readStage2OutputRegion`) -/

/-- Parse `Word.Output` from a scanned word list (for outputs with empty prices list,
clamping flow length to `m`). -/
def parseWordOutput (m : ℕ) (ws : List ℕ) : Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  let flag := ws.getD 0 0
  let denom := ws.getD 1 0
  let flLen := min m (ws.getD 2 0)
  if flag = 1 ∧ 0 < denom then
    (1, denom,
     (List.range flLen).map (fun i => (ws.getD (3 + 2 * i) 0, ws.getD (3 + 2 * i + 1) 0)),
     [])
  else (0, 1, [], [])

private abbrev ParseOutCtx := ℕ × List ℕ
private abbrev ParseOutState := Physical.Scan.State ParseOutCtx (List FixedGrid.Parts)

private def parseOutTick : ParseOutState → ParseOutState :=
  Physical.Scan.forwardTick (fun q : ParseOutCtx => q.1)
    (fun q acc i => acc.set i (q.2.getD (3 + 2 * i) 0, q.2.getD (3 + 2 * i + 1) 0))

private noncomputable def parseOutTickRegion : VerifiedRegion parseOutTick :=
  ((verified_action(fun s : ParseOutState =>
      let i := s.1.1 - s.2.2
      let v : FixedGrid.Parts := (s.1.2.getD (3 + 2 * i) 0, s.1.2.getD (3 + 2 * i + 1) 0)
      (s.1, s.2.1.set i v, s.2.2 - 1)))).congr (fun _ => rfl)

private def parseOutAllocWork (p : ParseOutCtx) : ℕ := p.1 + 2
private instance : Growth parseOutAllocWork := by unfold parseOutAllocWork; infer_instance
private theorem parseOutAlloc_cost (p : ParseOutCtx) :
    (((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : ParseOutCtx => q.1)).map
      (fun z => (z.1, z.2, z.1.1))).cost p) ≤ parseOutAllocWork p := by
  change (p.1 + 1) + 1 ≤ _; unfold parseOutAllocWork; omega

private noncomputable def parseOutAlloc :
    VerifiedRegion (fun p : ParseOutCtx =>
      (p, List.replicate p.1 (default : FixedGrid.Parts), p.1)) :=
  verified_bounded(
    ((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : ParseOutCtx => q.1)).map
      (fun z => (z.1, z.2, z.1.1))).congr (fun _ => rfl),
    parseOutAllocWork, parseOutAlloc_cost)

private noncomputable def parseOutLoop :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag parseOutTick) :=
  squareScanRegion parseOutTick parseOutTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := ParseOutCtx)
      (A := List FixedGrid.Parts)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M s hP hA => by
      obtain ⟨hOut, hRem⟩ := SizeOK.pair_iff.mp hA
      have hMpos : 0 < M := by
        have h := SizeOK.nat_iff.mp hRem
        by_contra h0; push Not at h0; have hM0 : M = 0 := Nat.le_zero.mp h0; subst hM0; simp at h
      have hsq : M ≤ M * M + M := Envelope.square.covers M 0
      obtain ⟨_, hws⟩ := SizeOK.pair_iff.mp hP
      have hv : SizeOK (M * M + M) (s.1.2.getD (3 + 2 * (s.1.1 - s.2.2)) 0,
          s.1.2.getD (3 + 2 * (s.1.1 - s.2.2) + 1) 0) :=
        SizeOK.pair_iff.mpr
          ⟨SizeOK.widen (SizeOK.rowGet hws (SizeOK.nat_iff.mpr hMpos)) hsq,
           SizeOK.widen (SizeOK.rowGet hws (SizeOK.nat_iff.mpr hMpos)) hsq⟩
      exact SizeOK.pair_iff.mpr ⟨SizeOK.rowSet hOut hv,
        SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hRem))⟩)

private def emptyPartsWork (_ : ℕ × List FixedGrid.Parts) : ℕ := 1
private instance : Growth emptyPartsWork := by unfold emptyPartsWork; infer_instance
private theorem emptyParts_cost (x : ℕ × List FixedGrid.Parts) :
    (Algorithm.appendRowsDefault FixedGrid.Parts (fun _ : ℕ × List FixedGrid.Parts => 0)).cost x ≤
      emptyPartsWork x := le_rfl

private noncomputable def allocEmptyPrices :
    VerifiedRegion (fun x : ℕ × List FixedGrid.Parts => (x, ([] : List FixedGrid.Parts))) :=
  verified_bounded(
    (Algorithm.appendRowsDefault FixedGrid.Parts (fun _ : ℕ × List FixedGrid.Parts => 0)).congr (fun _ => rfl),
    emptyPartsWork, emptyParts_cost)

noncomputable def parseWordOutputRegion :
    VerifiedRegion (fun p : ℕ × List ℕ => parseWordOutput p.1 p.2) :=
  let goodBranch :=
    ((((verified_action(fun p : ℕ × List ℕ => (min p.1 (p.2.getD 2 0), p.2))).thenDo
      parseOutAlloc).thenDo parseOutLoop).thenDo
      (verified_moving_action(fun s : ParseOutState => (s.1.2.getD 1 0, s.2.1)))).thenDo
      (allocEmptyPrices.thenDo
        (verified_action(fun z : (ℕ × List FixedGrid.Parts) × List FixedGrid.Parts =>
          ((1, z.1.1, z.1.2, z.2) : Formalgo.Algorithms.BlockConvexFlow.Word.Output))))
  ((verified_action(fun p : ℕ × List ℕ =>
      (if p.2.getD 0 0 = 1 then (if 0 < p.2.getD 1 0 then 1 else 0) else 0, p))).thenDo
    (VerifiedRegion.branch (fun z : ℕ × (ℕ × List ℕ) => z.1 = 1)
      (compile_checked_probe(fun z : ℕ × (ℕ × List ℕ) => z.1 = 1))
      ((verified_action(fun z : ℕ × (ℕ × List ℕ) => z.2)).thenDo goodBranch)
      (emptyOutputRegion (verified_moving_action(fun _ : ℕ × (ℕ × List ℕ) => (0 : ℕ)))))).congr
    (fun p => by
      unfold parseWordOutput
      by_cases hc : p.2.getD 0 0 = 1 ∧ 0 < p.2.getD 1 0
      · simp only [hc.1, hc.2, and_self, ite_true]
        dsimp only [Countdown.output, Physical.Scan.remaining, parseOutTick]
        have h1 := Physical.Scan.forward_run (fun q : ParseOutCtx => q.1)
          (fun q acc i => acc.set i (q.2.getD (3 + 2 * i) 0, q.2.getD (3 + 2 * i + 1) 0))
          (min p.1 (p.2.getD 2 0), p.2) (List.replicate (min p.1 (p.2.getD 2 0)) default)
          (min p.1 (p.2.getD 2 0)) le_rfl
        rw [h1]
        simp only [Nat.sub_self, ← List.range_eq_range', foldl_range_set_eq]
      · have h0 : (if p.2.getD 0 0 = 1 then (if 0 < p.2.getD 1 0 then 1 else 0) else 0) ≠ 1 := by
          split_ifs <;> omega
        rw [if_neg hc]
        change (if (if p.2.getD 0 0 = 1 then if 0 < p.2.getD 1 0 then 1 else 0 else 0) = 1
          then _ else (0, 1, [], [])) = (0, 1, [], [])
        rw [if_neg h0])

theorem parseWordOutputRegion_cost_le (p : ℕ × List ℕ) :
    parseWordOutputRegion.plan.cost p ≤ 5 * p.1 + 30 := by
  simp only [parseWordOutputRegion, parseOutAlloc, parseOutLoop, squareScanRegion,
    allocEmptyPrices, emptyOutputRegion_cost, VerifiedRegion.congr_cost,
    VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost, VerifiedRegion.branch_cost,
    VerifiedRegion.ofBound_cost, parseOutAllocWork, emptyPartsWork]
  by_cases h1 : p.2.getD 0 0 = 1 <;> by_cases h2 : 0 < p.2.getD 1 0
  · simp only [h1, h2, ite_true]
    change 1 + (1 + (1 + (1 + (min p.1 (p.2.getD 2 0) + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag parseOutTick
        parseOutTickRegion.plan.cost
        ((min p.1 (p.2.getD 2 0), p.2), List.replicate (min p.1 (p.2.getD 2 0)) default,
          min p.1 (p.2.getD 2 0)) + 1 + (1 + 1)))) ≤ _
    unfold Countdown.metered Physical.Scan.remaining; dsimp only
    have ht : ∀ s : ParseOutState, parseOutTickRegion.plan.cost s ≤ 1 := fun _ => by
      simp only [parseOutTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.action_cost]; omega
    have hc := scan_charge_le (f := parseOutTick) (p := parseOutTickRegion.plan.cost) (B := 1)
      (min p.1 (p.2.getD 2 0))
      ((min p.1 (p.2.getD 2 0), p.2), List.replicate (min p.1 (p.2.getD 2 0)) default,
        min p.1 (p.2.getD 2 0))
      (fun _ _ => ht _)
    have hmin : min p.1 (p.2.getD 2 0) ≤ p.1 := min_le_left _ _
    omega
  all_goals
    simp only [h1, h2, ite_true, ite_false]
    rw [if_neg (by decide : (0 : ℕ) ≠ 1)]
    omega

/-- Full Stage 2 output decoder: scans Stage 2's bank via `MaxFlow.Public.Read.scanRegion`
and parses `Output`. -/
abbrev ReadOut2In := ℕ × Read.Input -- (m, (L2, inLen2, capOut, bank2))

def readStage2Output (x : ReadOut2In) : Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  parseWordOutput x.1 (Read.scan x.2)

noncomputable def readStage2OutputRegion : VerifiedRegion readStage2Output :=
  (((verified_action(fun x : ReadOut2In => (x.2, x.1))).thenDo
    (Read.scanRegion.first ℕ)).thenDo
    ((verified_action(fun z : List ℕ × ℕ => (z.2, z.1))).thenDo parseWordOutputRegion)).congr
    (fun _ => rfl)

theorem readStage2OutputRegion_cost_le (x : ReadOut2In) :
    readStage2OutputRegion.plan.cost x ≤
      (5 * x.2.1 + 20) * Read.count x.2 + 5 * x.1 + 40 := by
  simp only [readStage2OutputRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  have h1 : Read.scanRegion.plan.cost x.2 ≤ (5 * x.2.1 + 20) * Read.count x.2 + 5 := by
    change Read.scanWork x.2 ≤ _; exact le_rfl
  have h2 := parseWordOutputRegion_cost_le (x.1, Read.scan x.2)
  omega

/-- Whenever Stage 2's bank `bank2` represents an output `y : Output` with `y.2.2.2 = []`,
`y.2.2.1.length ≤ m`, and all encoded words `≤ capOut`, `readStage2Output` recovers `y`
EXACTLY! (And if `y.1 ≠ 1`, returns `(0, 1, [], [])`.) -/
theorem readStage2Output_exact {m L2 T2 inLen2 capOut : ℕ} {bank2 : List ℕ} {g2 : ℕ → ℕ}
    (hrep : Bank.Rep L2 (16 + T2 + T2) g2 bank2) (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output)
    (hL2 : 1 ≤ L2)
    (hroom : 3 + 3 * (inLen2 + (Code.encode (Value := ℕ) y).length) ≤ T2)
    (hfit : ∀ v ∈ Code.encode (Value := ℕ) y, v < 2 ^ L2)
    (hcap : ∀ v ∈ Code.encode (Value := ℕ) y, v ≤ capOut)
    (hpref : ∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
      g2 (16 + (3 + 3 * inLen2 + 3 * j + 1)) = (Code.encode (Value := ℕ) y)[j])
    (hfl_le : y.2.2.1.length ≤ m) (hpr_nil : y.2.2.2 = []) :
    readStage2Output (m, (L2, inLen2, capOut, bank2)) =
      if y.1 = 1 ∧ 0 < y.2.1 then y else (0, 1, [], []) := by
  set e := Code.encode (Value := ℕ) y
  have he_eq : e = [y.1, y.2.1, y.2.2.1.length] ++
      y.2.2.1.flatMap (Code.encode (Value := ℕ)) ++ [0] := by
    rcases y with ⟨fl, den, fs, ps⟩
    dsimp only at hpr_nil; subst hpr_nil
    change [fl] ++ ([den] ++ ((fs.length :: fs.flatMap (Code.encode (Value := ℕ))) ++ [0])) = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hfl_flat : (y.2.2.1.flatMap (Code.encode (Value := ℕ))).length = 2 * y.2.2.1.length :=
    flatMap_const_len _ _ 2 (fun p _ => by rw [code_encode_parts]; rfl)
  have he_len : e.length = 4 + 2 * y.2.2.1.length := by
    rw [he_eq]; simp only [List.length_append, List.length_cons, List.length_nil, hfl_flat]; omega
  have hcnt : e.length ≤ Read.count (L2, inLen2, capOut, bank2) := by
    have h1 : e.length ≤ 16 + T2 + T2 := by omega
    have h2 : e.length ≤ bank2.length / L2 := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      rw [hrep.1]; exact Nat.mul_le_mul_right _ h1
    change e.length ≤ max 5 (bank2.length / max 1 L2)
    rw [max_eq_right hL2]
    exact h2.trans (le_max_right _ _)
  have hscan_get : ∀ j (hj : j < e.length),
      (Read.scan (L2, inLen2, capOut, bank2)).getD j 0 = e[j] := by
    intro j hj
    have hlt_sc : j < (Read.scan (L2, inLen2, capOut, bank2)).length := by
      rw [Read.scan_length]; exact hj.trans_le hcnt
    rw [List.getD_eq_getElem _ _ hlt_sc]
    have hr : Coordinates.read (Read.scan (L2, inLen2, capOut, bank2)) j =
        Read.cell (L2, inLen2, capOut, bank2) j :=
      Coordinates.read_tabulate _ (hj.trans_le hcnt)
    unfold Coordinates.read at hr
    rw [List.getElem?_eq_getElem hlt_sc, Option.getD_some] at hr
    rw [hr]
    have hs : 16 + (3 + 3 * inLen2 + 3 * j + 1) < 16 + T2 + T2 := by omega
    change min capOut (Bits.decode (Bank.read (L2, 16 + (3 + 3 * inLen2 + 3 * j + 1), bank2)).1) = _
    rw [Bank.read_rep hrep _ hs, hpref j hj, Bits.decode_encode (hfit _ (List.getElem_mem hj))]
    exact min_eq_right (hcap _ (List.getElem_mem hj))
  unfold readStage2Output parseWordOutput
  rw [hscan_get 0 (by omega), hscan_get 1 (by omega), hscan_get 2 (by omega)]
  have he0 : e[0]'(by omega) = y.1 := by simp [he_eq]
  have he1 : e[1]'(by omega) = y.2.1 := by simp [he_eq]
  have he2 : e[2]'(by omega) = y.2.2.1.length := by simp [he_eq]
  rw [he0, he1, he2, min_eq_right hfl_le]
  by_cases hc : y.1 = 1 ∧ 0 < y.2.1
  · rw [if_pos hc, if_pos hc]
    rcases y with ⟨fl, den, fs, ps⟩
    dsimp only at hc hpr_nil ⊢
    subst hpr_nil
    refine Prod.ext hc.1.symm (Prod.ext rfl (Prod.ext ?_ rfl))
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      dsimp only at h2 hfl_flat he_len
      simp only [List.getElem_map, List.getElem_range]
      rw [hscan_get (3 + 2 * i) (by omega), hscan_get (3 + 2 * i + 1) (by omega)]
      have hsub1 : (e[3 + 2 * i]'(by omega)) = fs[i].1 := by
        simp only [he_eq]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hfl_flat]; omega),
            List.getElem_append_right (by simp)]
        have hidx : 3 + 2 * i - [fl, den, fs.length].length = 2 * i := by simp
        simp only [hidx]
        rw [flatMap_getElem_stride _ _ 2 (by decide) (fun p _ => by rw [code_encode_parts]; rfl)
          (2 * i) (by rw [hfl_flat]; omega)]
        simp [Nat.mul_div_cancel_left _ (by decide : 0 < 2), List.getElem?_eq_getElem h2, code_encode_parts]
      have hsub2 : (e[3 + 2 * i + 1]'(by omega)) = fs[i].2 := by
        simp only [he_eq]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hfl_flat]; omega),
            List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
        have hidx : 3 + 2 * i + 1 - [fl, den, fs.length].length = 2 * i + 1 := by
          simp only [List.length_cons, List.length_nil]; omega
        simp only [hidx]
        rw [flatMap_getElem_stride _ _ 2 (by decide) (fun p _ => by rw [code_encode_parts]; rfl)
          (2 * i + 1) (by rw [hfl_flat]; omega)]
        have hd : (2 * i + 1) / 2 = i := by omega
        have hm : (2 * i + 1) % 2 = 1 := by omega
        simp [hd, hm, List.getElem?_eq_getElem h2, code_encode_parts]
      rw [hsub1, hsub2]
  · rw [if_neg hc, if_neg hc]

end BlockFlow.Word.Applications.High
