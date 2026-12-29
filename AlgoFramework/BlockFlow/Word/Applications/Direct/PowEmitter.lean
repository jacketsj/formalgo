import BlockFlow.Word.Applications.Direct.PowCircuit
import BlockFlow.Word.Program.CircuitCodec

/-!
# Compiled word-RAM front codec for `T-pow`

Compiles `powFrontRegion : VerifiedRegion powFront`, which maps
`(Code.encode d.sections, tapeLen)` to `(ParsedCore, CircuitStore)` in `O(PowInput.size x)`
word-RAM work:
- When `r = 0`: emits a trivial `min m 1`-group/block instance with 1-gate zero circuit (`O(n+m)`).
- When `r ≥ 1`: reads edges, demands, blocks, scans block counts/arity (`blockScanRegion`),
  computes `powGateCount p` in `O(log p + 1)` steps, allocates `dir` and `rows` using the exact
  closed-form total gate count `J + 2*K + r*(3*J + K*(pGates + 1))`, and emits all `K` block
  circuits in a single flat 5-phase `VerifiedRegion.countdown` (`O(totalGates + 1)` steps).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Direct

open Engine Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control MachineKit.Control.Quote
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word.Eval
open BlockFlow.Word.Program

/-! ## 1. Stream indexing for `PowData.sections` -/

private theorem list_flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private theorem sum_fin_congr {a b : ℕ} (h : a = b) (f : ∀ i, i < a → ℕ) (g : ∀ i, i < b → ℕ)
    (hfg : ∀ i (ha : i < a) (hb : i < b), f i ha = g i hb) :
    (∑ j : Fin a, f j.val j.isLt) = ∑ j : Fin b, g j.val j.isLt := by
  subst h
  exact Finset.sum_congr rfl fun j _ => hfg j.val j.isLt j.isLt

theorem powSections_extra_getD (d : PowData) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    let ne := netEnd d.n d.m
    let gcBase := ne + 7
    let blkBase := ne + 7 + 3 * d.m
    let wBase := ne + 8 + 3 * d.m + 2 * d.J
    s.getD (ne + 2) 0 = d.J ∧
    s.getD (ne + 3) 0 = d.K ∧
    s.getD (ne + 4) 0 = d.r ∧
    s.getD (ne + 5) 0 = d.p ∧
    (∀ e : Fin d.m, s.getD (gcBase + 3 * e.val + 1) 0 = (d.group e).val ∧
      s.getD (gcBase + 3 * e.val + 2) 0 = d.coeff e) ∧
    (∀ j : Fin d.J, s.getD (blkBase + 1 + 2 * j.val + 1) 0 = (d.block j).val) ∧
    s.drop wBase =
      ((List.ofFn fun B : Fin d.K =>
          List.ofFn fun i : Fin d.r => List.ofFn (d.weight B i)).flatMap
        (Formalgo.Code.encode (Value := ℕ))) := by
  dsimp only
  set extra : List (List (List ℕ)) :=
    [[[d.J, d.K, d.r, d.p]],
     List.ofFn fun e : Fin d.m => [(d.group e).val, d.coeff e],
     List.ofFn fun j : Fin d.J => [(d.block j).val]] ++
    List.ofFn fun B : Fin d.K => List.ofFn fun i : Fin d.r => List.ofFn (d.weight B i)
  have hsec : d.sections = d.toNetData.sections ++ extra := by
    simp [PowData.sections, extra, List.append_assoc]
  set s := Formalgo.Code.encode (Value := ℕ) d.sections
  have hdrop_ne : s.drop (netEnd d.n d.m) = extra.flatMap (Formalgo.Code.encode (Value := ℕ)) := by
    have hsplit : s =
        (d.toNetData.sections.length + extra.length) ::
          (d.toNetData.sections.flatMap encodeSec ++ extra.flatMap encodeSec) := by
      change Formalgo.Code.encode (Value := ℕ) d.sections = _
      rw [hsec, code_encode_sections_append]
    have hne : netEnd d.n d.m = (d.toNetData.sections.flatMap encodeSec).length + 1 := by
      rw [netSections_flatMap_length]; unfold netEnd; omega
    have henc_eq : encodeSec = (Formalgo.Code.encode (Value := ℕ) : List (List ℕ) → List ℕ) := by
      funext sec
      rw [code_encode_list]
      unfold encodeSec
      congr 1
      induction sec with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.flatMap_cons, ih]
        congr 1
        rw [code_encode_list]
        congr 1
        induction r with
        | nil => rfl
        | cons w ws ihw =>
          rw [List.flatMap_cons, code_encode_nat, List.singleton_append, ← ihw]
    rw [hsplit, hne, List.drop_succ_cons, List.drop_append,
      List.drop_eq_nil_of_le le_rfl, List.nil_append, Nat.sub_self, List.drop_zero, henc_eq]
  have henc_hdr : Formalgo.Code.encode (Value := ℕ) [[d.J, d.K, d.r, d.p]] =
      [1, 4, d.J, d.K, d.r, d.p] := by
    simp [code_encode_list, code_encode_nat]
  have henc_gc : Formalgo.Code.encode (Value := ℕ)
      (List.ofFn fun e : Fin d.m => [(d.group e).val, d.coeff e]) =
      d.m :: (List.ofFn fun e : Fin d.m => [2, (d.group e).val, d.coeff e]).flatten := by
    rw [code_encode_list, List.length_ofFn, list_flatMap_eq_flatten_map, List.map_ofFn]
    exact congrArg (List.cons d.m) (congrArg List.flatten (congrArg List.ofFn (funext fun e => by
      simp [Function.comp, code_encode_list, code_encode_nat])))
  have hlen_gc : (Formalgo.Code.encode (Value := ℕ)
      (List.ofFn fun e : Fin d.m => [(d.group e).val, d.coeff e])).length = 1 + 3 * d.m := by
    rw [henc_gc, List.length_cons, List.length_flatten]
    have hm : (List.ofFn fun e : Fin d.m => [2, (d.group e).val, d.coeff e]).map List.length =
        List.replicate d.m 3 := by
      apply List.ext_getElem <;> simp
    rw [hm, List.sum_replicate, smul_eq_mul]; omega
  have henc_blk : Formalgo.Code.encode (Value := ℕ)
      (List.ofFn fun j : Fin d.J => [(d.block j).val]) =
      d.J :: (List.ofFn fun j : Fin d.J => [1, (d.block j).val]).flatten := by
    rw [code_encode_list, List.length_ofFn, list_flatMap_eq_flatten_map, List.map_ofFn]
    exact congrArg (List.cons d.J) (congrArg List.flatten (congrArg List.ofFn (funext fun j => by
      simp [Function.comp, code_encode_list, code_encode_nat])))
  have hlen_blk : (Formalgo.Code.encode (Value := ℕ)
      (List.ofFn fun j : Fin d.J => [(d.block j).val])).length = 1 + 2 * d.J := by
    rw [henc_blk, List.length_cons, List.length_flatten]
    have hm : (List.ofFn fun j : Fin d.J => [1, (d.block j).val]).map List.length =
        List.replicate d.J 2 := by
      apply List.ext_getElem <;> simp
    rw [hm, List.sum_replicate, smul_eq_mul]; omega
  have htail : extra.flatMap (Formalgo.Code.encode (Value := ℕ)) =
      [1, 4, d.J, d.K, d.r, d.p] ++
      (Formalgo.Code.encode (Value := ℕ)
        (List.ofFn fun e : Fin d.m => [(d.group e).val, d.coeff e])) ++
      (Formalgo.Code.encode (Value := ℕ)
        (List.ofFn fun j : Fin d.J => [(d.block j).val])) ++
      ((List.ofFn fun B : Fin d.K =>
          List.ofFn fun i : Fin d.r => List.ofFn (d.weight B i)).flatMap
        (Formalgo.Code.encode (Value := ℕ))) := by
    simp only [extra, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      henc_hdr, List.append_assoc]
  have hgetD (k : ℕ) : s.getD (netEnd d.n d.m + k) 0 =
      (extra.flatMap (Formalgo.Code.encode (Value := ℕ))).getD k 0 := by
    rw [← hdrop_ne, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hflat_getD : ∀ {c : ℕ} (L : List (List ℕ)) (hlen : ∀ l ∈ L, l.length = c)
      (i : ℕ) (hi : i < L.length) (off : ℕ) (hoff : off < c),
      L.flatten.getD (c * i + off) 0 = (L[i]'hi).getD off 0 := by
    intro c L
    induction L with
    | nil => intro _ i hi; simp at hi
    | cons a t ih =>
      intro hlen i hi off hoff
      have ha : a.length = c := hlen a List.mem_cons_self
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
        rfl
      | succ i' =>
        simp only [List.flatten_cons, List.getD_eq_getElem?_getD]
        have hge : a.length ≤ c * (i' + 1) + off := by rw [ha, Nat.mul_succ]; omega
        rw [List.getElem?_append_right hge, ha]
        have hsub : c * (i' + 1) + off - c = c * i' + off := by
          rw [Nat.mul_succ]; omega
        rw [hsub]
        have hrec := ih (fun l hl => hlen l (List.mem_cons_of_mem _ hl)) i' (by simpa using hi)
          off hoff
        simpa [List.getD_eq_getElem?_getD] using hrec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgetD 2, htail]; simp [List.getD_eq_getElem?_getD]
  · rw [hgetD 3, htail]; simp [List.getD_eq_getElem?_getD]
  · rw [hgetD 4, htail]; simp [List.getD_eq_getElem?_getD]
  · rw [hgetD 5, htail]; simp [List.getD_eq_getElem?_getD]
  · intro e
    have hpos1 : netEnd d.n d.m + 7 + 3 * e.val + 1 =
        netEnd d.n d.m + (6 + (3 * e.val + 1 + 1)) := by omega
    have hpos2 : netEnd d.n d.m + 7 + 3 * e.val + 2 =
        netEnd d.n d.m + (6 + (3 * e.val + 2 + 1)) := by omega
    rw [hpos1, hpos2, hgetD, hgetD, htail]
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    have he1 : 3 * e.val + 1 + 1 < 1 + 3 * d.m := by omega
    have he2 : 3 * e.val + 2 + 1 < 1 + 3 * d.m := by omega
    have hhdr_len : ([1, 4, d.J, d.K, d.r, d.p] : List ℕ).length = 6 := rfl
    have hf1 := hflat_getD (c := 3)
      (List.ofFn fun e : Fin d.m => [2, (d.group e).val, d.coeff e])
      (fun l hl => by rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl; rfl)
      e.val (by simp) 1 (by decide)
    have hf2 := hflat_getD (c := 3)
      (List.ofFn fun e : Fin d.m => [2, (d.group e).val, d.coeff e])
      (fun l hl => by rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl; rfl)
      e.val (by simp) 2 (by decide)
    simp only [List.getD_eq_getElem?_getD, List.getElem_ofFn] at hf1 hf2
    constructor
    · rw [List.getElem?_append_right (by rw [hhdr_len]; omega), hhdr_len,
        Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [hlen_gc]; omega), henc_gc,
        List.getElem?_cons_succ]
      simpa using hf1
    · rw [List.getElem?_append_right (by rw [hhdr_len]; omega), hhdr_len,
        Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [hlen_gc]; omega), henc_gc,
        List.getElem?_cons_succ]
      simpa using hf2
  · intro j
    have hpos : netEnd d.n d.m + 7 + 3 * d.m + 1 + 2 * j.val + 1 =
        netEnd d.n d.m + (7 + 3 * d.m + (2 * j.val + 2)) := by omega
    rw [hpos, hgetD, htail]
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    have h12 : ([1, 4, d.J, d.K, d.r, d.p] ++
        Formalgo.Code.encode (Value := ℕ)
          (List.ofFn fun e : Fin d.m => [(d.group e).val, d.coeff e])).length = 7 + 3 * d.m := by
      simp [hlen_gc]; omega
    rw [← List.append_assoc ([1, 4, d.J, d.K, d.r, d.p]),
      List.getElem?_append_right (by omega), h12, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by rw [hlen_blk]; omega), henc_blk]
    have hsub : 2 * j.val + 2 = (2 * j.val + 1) + 1 := by omega
    rw [hsub, List.getElem?_cons_succ]
    have hf := hflat_getD (c := 2)
      (List.ofFn fun j : Fin d.J => [1, (d.block j).val])
      (fun l hl => by rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl; rfl)
      j.val (by simpa using j.isLt) 1 (by decide)
    simp only [List.getD_eq_getElem?_getD, List.getElem_ofFn] at hf
    simpa [List.getElem?_cons_succ] using hf
  · have hpos : netEnd d.n d.m + 8 + 3 * d.m + 2 * d.J =
        netEnd d.n d.m + (8 + 3 * d.m + 2 * d.J) := by omega
    rw [hpos, ← List.drop_drop, hdrop_ne, htail]
    have hlen123 : ([1, 4, d.J, d.K, d.r, d.p] ++
        Formalgo.Code.encode (Value := ℕ)
          (List.ofFn fun e : Fin d.m => [(d.group e).val, d.coeff e]) ++
        Formalgo.Code.encode (Value := ℕ)
          (List.ofFn fun j : Fin d.J => [(d.block j).val])).length =
        8 + 3 * d.m + 2 * d.J := by
      simp [hlen_gc, hlen_blk]; omega
    rw [List.drop_append, List.drop_eq_nil_of_le (le_of_eq hlen123), List.nil_append, hlen123,
      Nat.sub_self, List.drop_zero]

/-! ## 2. Weight stream offsets and `getD` access -/

/-- Encoded stream of weights for block `B`: `[r] ++ flatten (fun i => [kB] ++ weights B i)`. -/
def powBlockWeightStream (d : PowData) (B : Fin d.K) : List ℕ :=
  Formalgo.Code.encode (Value := ℕ)
    (List.ofFn fun i : Fin d.r => List.ofFn (d.weight B i))

theorem powBlockWeightStream_length (d : PowData) (B : Fin d.K) :
    (powBlockWeightStream d B).length = 1 + d.r * (1 + (members d.block B).card) := by
  unfold powBlockWeightStream
  rw [code_encode_list, List.length_cons, List.length_flatMap]
  have hm : (List.ofFn fun i : Fin d.r => List.ofFn (d.weight B i)).map
      (fun l => (Formalgo.Code.encode (Value := ℕ) l).length) =
      List.replicate d.r (1 + (members d.block B).card) := by
    apply List.ext_getElem <;> simp only [List.length_map, List.length_ofFn, List.length_replicate,
      List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
    intro i hi _
    rw [code_encode_list, List.length_cons, List.length_flatMap]
    have hm2 : (List.ofFn (d.weight B ⟨i, hi⟩)).map
        (fun w => (Formalgo.Code.encode (Value := ℕ) w).length) =
        List.replicate (members d.block B).card 1 := by
      apply List.ext_getElem <;> simp [code_encode_nat]
    rw [hm2, List.sum_replicate, smul_eq_mul, mul_one]; omega
  rw [hm, List.sum_replicate, smul_eq_mul]; omega

theorem powBlockWeightStream_getD (d : PowData) (B : Fin d.K) (i : Fin d.r)
    (t : Fin (members d.block B).card) :
    (powBlockWeightStream d B).getD (1 + i.val * (1 + (members d.block B).card) + 1 + t.val) 0 =
      d.weight B i t := by
  unfold powBlockWeightStream
  rw [code_encode_list]
  have hidx : 1 + i.val * (1 + (members d.block B).card) + 1 + t.val =
      (i.val * (1 + (members d.block B).card) + 1 + t.val) + 1 := by omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [list_flatMap_eq_flatten_map, List.map_ofFn]
  set c := 1 + (members d.block B).card
  have hrow : ∀ j : Fin d.r,
      (Formalgo.Code.encode (Value := ℕ) (List.ofFn (d.weight B j))) =
        (members d.block B).card :: List.ofFn (d.weight B j) := fun j => by
    rw [code_encode_list, List.length_ofFn]
    congr 1
    have hmap : (List.ofFn (d.weight B j)).flatMap (Formalgo.Code.encode (Value := ℕ)) =
        List.ofFn (d.weight B j) := by
      induction (List.ofFn (d.weight B j)) with
      | nil => rfl
      | cons a l ih => simp [code_encode_nat, ih]
    exact hmap
  have hflat : ∀ {L : List (List ℕ)} (hlen : ∀ l ∈ L, l.length = c)
      (idx : ℕ) (hi : idx < L.length) (off : ℕ) (hoff : off < c),
      L.flatten[idx * c + off]? = (L[idx]'hi)[off]? := by
    intro L
    induction L with
    | nil => intro _ idx hi; simp at hi
    | cons a l ih =>
      intro hlen idx hi off hoff
      have ha : a.length = c := hlen a List.mem_cons_self
      cases idx with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons]
        rw [List.getElem?_append_left (by omega)]
        rfl
      | succ idx' =>
        simp only [List.flatten_cons]
        rw [List.getElem?_append_right (by rw [Nat.succ_mul]; omega), ha]
        have hsub : (idx' + 1) * c + off - c = idx' * c + off := by rw [Nat.succ_mul]; omega
        rw [hsub]
        exact ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx)) idx' (by simpa using hi) off hoff
  have hlen : ∀ l ∈ List.ofFn (fun j : Fin d.r =>
      Formalgo.Code.encode (Value := ℕ) (List.ofFn (d.weight B j))), l.length = c := by
    intro l hl
    rw [List.mem_ofFn] at hl
    obtain ⟨j, rfl⟩ := hl
    rw [hrow j, List.length_cons, List.length_ofFn]; omega
  have hf := hflat hlen i.val (by simpa using i.isLt) (1 + t.val) (by omega)
  have hpos : i.val * c + 1 + t.val = i.val * c + (1 + t.val) := by omega
  rw [hpos, Function.comp_def]
  change ((List.ofFn fun j : Fin d.r =>
    Formalgo.Code.encode (Value := ℕ) (List.ofFn (d.weight B j))).flatten[i.val * c + (1 + t.val)]?).getD 0 = _
  rw [hf, List.getElem_ofFn, hrow i]
  have h1t : 1 + t.val = t.val + 1 := by omega
  rw [h1t, List.getElem?_cons_succ, List.getElem?_ofFn]
  simp [t.isLt]

/-- Starting offset of block `B`'s weight section inside `Code.encode d.sections`. -/
def powWeightOff (d : PowData) (B : ℕ) : ℕ :=
  netEnd d.n d.m + 8 + 3 * d.m + 2 * d.J +
    ∑ j : Fin (min B d.K), (1 + d.r * (1 + (members d.block ⟨j.val, by omega⟩).card))

theorem powWeightOff_succ (d : PowData) (B : ℕ) (hB : B < d.K) :
    powWeightOff d (B + 1) =
      powWeightOff d B + (1 + d.r * (1 + (members d.block ⟨B, hB⟩).card)) := by
  unfold powWeightOff
  have h1 : min (B + 1) d.K = B + 1 := Nat.min_eq_left hB
  have h2 : min B d.K = B := Nat.min_eq_left (Nat.le_of_lt hB)
  have hsum1 := sum_fin_congr h1
    (fun i hi => 1 + d.r * (1 + (members d.block ⟨i, by omega⟩).card))
    (fun i hi => 1 + d.r * (1 + (members d.block ⟨i, by omega⟩).card))
    (fun _ _ _ => rfl)
  have hsum2 := sum_fin_congr h2
    (fun i hi => 1 + d.r * (1 + (members d.block ⟨i, by omega⟩).card))
    (fun i hi => 1 + d.r * (1 + (members d.block ⟨i, by omega⟩).card))
    (fun _ _ _ => rfl)
  rw [hsum1, hsum2, Fin.sum_univ_castSucc]
  dsimp only [Fin.val_castSucc, Fin.val_last]
  omega

theorem powSections_weight_getD (d : PowData) (B : Fin d.K) (i : Fin d.r)
    (t : Fin (members d.block B).card) :
    (Formalgo.Code.encode (Value := ℕ) d.sections).getD
        (powWeightOff d B.val + 1 + i.val * (1 + (members d.block B).card) + 1 + t.val) 0 =
      d.weight B i t := by
  have hdrop := (powSections_extra_getD d).2.2.2.2.2.2
  set s := Formalgo.Code.encode (Value := ℕ) d.sections
  set wBase := netEnd d.n d.m + 8 + 3 * d.m + 2 * d.J
  set pref := ∑ j : Fin (min B.val d.K), (1 + d.r * (1 + (members d.block ⟨j.val, by omega⟩).card))
  have hidx : powWeightOff d B.val + 1 + i.val * (1 + (members d.block B).card) + 1 + t.val =
      wBase + (pref + (1 + i.val * (1 + (members d.block B).card) + 1 + t.val)) := by
    unfold powWeightOff; omega
  rw [hidx, List.getD_eq_getElem?_getD, ← List.getElem?_drop, hdrop]
  -- Now extract block `B` from the flatMap of `K` block weight streams
  set L := List.ofFn fun B' : Fin d.K => List.ofFn fun i' : Fin d.r => List.ofFn (d.weight B' i')
  have htake : ∀ (n : ℕ) (hn : n ≤ d.K),
      ((L.take n).flatMap (Formalgo.Code.encode (Value := ℕ))).length =
      ∑ j : Fin n, (1 + d.r * (1 + (members d.block ⟨j.val, by omega⟩).card)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlen : n < L.length := by simp [L]; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.flatMap_append,
        List.length_append, ih (by omega), List.flatMap_singleton]
      have hgetL : L[n]'hlen = List.ofFn fun i' : Fin d.r => List.ofFn (d.weight ⟨n, hn⟩ i') := by
        simp [L]
      rw [hgetL]
      have hlenB := powBlockWeightStream_length d ⟨n, hn⟩
      unfold powBlockWeightStream at hlenB
      rw [hlenB, Fin.sum_univ_castSucc]
      rfl
  have hBL : B.val < L.length := by simp [L]
  have hsplit : L = L.take B.val ++ L[B.val]'hBL :: L.drop (B.val + 1) := by
    rw [← List.drop_eq_getElem_cons hBL, List.take_append_drop]
  have hlenPref : ((L.take B.val).flatMap (Formalgo.Code.encode (Value := ℕ))).length = pref := by
    rw [htake B.val (Nat.le_of_lt B.isLt)]
    dsimp only [pref]
    exact sum_fin_congr (Nat.min_eq_left (Nat.le_of_lt B.isLt)).symm
      (fun j hj => 1 + d.r * (1 + (members d.block ⟨j, by omega⟩).card))
      (fun j hj => 1 + d.r * (1 + (members d.block ⟨j, by omega⟩).card))
      (fun _ _ _ => rfl)
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  rw [List.getElem?_append_right (by omega), hlenPref, Nat.add_sub_cancel_left]
  have hltB : 1 + i.val * (1 + (members d.block B).card) + 1 + t.val <
      (powBlockWeightStream d B).length := by
    rw [powBlockWeightStream_length]
    have : (i.val + 1) * (1 + (members d.block B).card) ≤ d.r * (1 + (members d.block B).card) :=
      Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at this
    omega
  have hElem : L[B.val]'hBL = List.ofFn fun i' : Fin d.r => List.ofFn (d.weight B i') := by
    simp [L]
  rw [hElem, List.getElem?_append_left (by simpa [powBlockWeightStream] using hltB)]
  have hget := powBlockWeightStream_getD d B i t
  simpa [powBlockWeightStream, List.getD_eq_getElem?_getD] using hget

/-! ## 3. Small `OwnedTabulate` & `powGateCount` regions -/

/-- Edge list with `group = 0`, `coeff = U` (used for the `r = 0` shortcut). -/
def edgeEntryZero (x : List ℕ × ℕ × ℕ) (e : ℕ) : ParsedEdge :=
  let o := 9 + 9 * e
  ((x.1.getD (o + 1) 0, x.1.getD (o + 2) 0),
   ((x.1.getD (o + 3) 0, x.1.getD (o + 4) 0),
    (x.1.getD (o + 5) 0, x.1.getD (o + 6) 0),
    (x.1.getD (o + 7) 0, x.1.getD (o + 8) 0)),
   (0, x.2.2))

def edgeListZero (x : List ℕ × ℕ × ℕ) : List ParsedEdge :=
  (List.range x.2.1).map (edgeEntryZero x)

private def edgeZeroKeepFn (z : (List ℕ × ℕ × ℕ) × ℕ) : ((List ℕ × ℕ × ℕ) × ℕ) × ParsedEdge :=
  (z, edgeEntryZero z.1 z.2)

private noncomputable def edgeZeroKeepRegion :
    VerifiedRegion (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, edgeEntryZero z.1 z.2)) :=
  (verified_action(edgeZeroKeepFn)).congr (fun _ => rfl)

private noncomputable def edgeZeroKeepTree :
    InvariantProgram edgeZeroKeepRegion.plan.kernel := .infer _

private noncomputable def edgeZeroKeepBound :
    OutputBound (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, edgeEntryZero z.1 z.2)) :=
  Classical.choice
    (edgeZeroKeepRegion.code.outputBound (ht := edgeZeroKeepRegion.growth)
      edgeZeroKeepRegion.plan.correct)

private noncomputable def edgeListZeroPlan :
    Algorithm (fun x : List ℕ × ℕ × ℕ => (x, edgeListZero x)) :=
  OwnedTabulate.plan edgeEntryZero edgeZeroKeepRegion.plan (fun x => x.2.1)

private instance : Growth edgeListZeroPlan.cost := by
  letI := edgeZeroKeepRegion.growth
  change Growth (fun x : List ℕ × ℕ × ℕ =>
    x.2.1 + 1 + OwnedTabulate.traverseWork edgeEntryZero edgeZeroKeepRegion.plan (fun x => x.2.1) x)
  unfold OwnedTabulate.traverseWork
  infer_instance

private noncomputable def edgeListZeroTree : InvariantProgram edgeListZeroPlan.kernel :=
  OwnedTabulate.tree edgeEntryZero edgeZeroKeepRegion.plan (fun x => x.2.1)
    edgeZeroKeepRegion.code edgeZeroKeepTree edgeZeroKeepBound

noncomputable def edgeListZeroRegion :
    VerifiedRegion (fun x : List ℕ × ℕ × ℕ => (x, edgeListZero x)) :=
  VerifiedRegion.ofPlan edgeListZeroPlan (compile_invariant_region(edgeListZeroTree))

theorem edgeListZeroRegion_cost (x : List ℕ × ℕ × ℕ) :
    edgeListZeroRegion.plan.cost x = 6 * x.2.1 + 4 :=
  ownedTabulate_action_cost (fun x : List ℕ × ℕ × ℕ => x.2.1) edgeEntryZero
    edgeZeroKeepRegion.plan (fun _ => rfl) x

theorem edgeListZero_eq (d : NetData) (extra : List (List (List ℕ))) :
    edgeListZero (Formalgo.Code.encode (Value := ℕ) (d.sections ++ extra), d.m, d.U) =
      List.ofFn fun e : Fin d.m =>
        (((d.tail e).val, (d.head e).val),
         (((d.lower e).toNat, (-d.lower e).toNat),
          ((d.upper e).toNat, (-d.upper e).toNat),
          ((d.start e).toNat, (-d.start e).toNat)),
         (0, d.U)) := by
  apply List.ext_getElem
  · simp [edgeListZero]
  · intro i h1 h2
    simp only [edgeListZero, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hi : i < d.m := by simpa using h2
    have he := netEdge_getD d extra ⟨i, hi⟩
    unfold edgeEntryZero
    simp only [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
      he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2]

/-- Block-assignment list reader from `(stream, J, blkBase)`. -/
def powBlkEntry (x : List ℕ × ℕ × ℕ) (j : ℕ) : ℕ :=
  x.1.getD (x.2.2 + 1 + 2 * j + 1) 0

def powBlkList (x : List ℕ × ℕ × ℕ) : List ℕ :=
  (List.range x.2.1).map (powBlkEntry x)

private def powBlkKeepFn (z : (List ℕ × ℕ × ℕ) × ℕ) : ((List ℕ × ℕ × ℕ) × ℕ) × ℕ :=
  (z, powBlkEntry z.1 z.2)

private noncomputable def powBlkKeepRegion :
    VerifiedRegion (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, powBlkEntry z.1 z.2)) :=
  (verified_action(powBlkKeepFn)).congr (fun _ => rfl)

private noncomputable def powBlkKeepTree :
    InvariantProgram powBlkKeepRegion.plan.kernel := .infer _

private noncomputable def powBlkKeepBound :
    OutputBound (fun z : (List ℕ × ℕ × ℕ) × ℕ => (z, powBlkEntry z.1 z.2)) :=
  Classical.choice
    (powBlkKeepRegion.code.outputBound (ht := powBlkKeepRegion.growth)
      powBlkKeepRegion.plan.correct)

private noncomputable def powBlkListPlan :
    Algorithm (fun x : List ℕ × ℕ × ℕ => (x, powBlkList x)) :=
  OwnedTabulate.plan powBlkEntry powBlkKeepRegion.plan (fun x => x.2.1)

private instance : Growth powBlkListPlan.cost := by
  letI := powBlkKeepRegion.growth
  change Growth (fun x : List ℕ × ℕ × ℕ =>
    x.2.1 + 1 + OwnedTabulate.traverseWork powBlkEntry powBlkKeepRegion.plan (fun x => x.2.1) x)
  unfold OwnedTabulate.traverseWork
  infer_instance

private noncomputable def powBlkListTree : InvariantProgram powBlkListPlan.kernel :=
  OwnedTabulate.tree powBlkEntry powBlkKeepRegion.plan (fun x => x.2.1)
    powBlkKeepRegion.code powBlkKeepTree powBlkKeepBound

noncomputable def powBlkListRegion :
    VerifiedRegion (fun x : List ℕ × ℕ × ℕ => (x, powBlkList x)) :=
  VerifiedRegion.ofPlan powBlkListPlan (compile_invariant_region(powBlkListTree))

theorem powBlkListRegion_cost (x : List ℕ × ℕ × ℕ) :
    powBlkListRegion.plan.cost x = 6 * x.2.1 + 4 :=
  ownedTabulate_action_cost (fun x : List ℕ × ℕ × ℕ => x.2.1) powBlkEntry
    powBlkKeepRegion.plan (fun _ => rfl) x

theorem powBlkList_eq (d : PowData) :
    powBlkList (Formalgo.Code.encode (Value := ℕ) d.sections, d.J, netEnd d.n d.m + 7 + 3 * d.m) =
      List.ofFn fun j : Fin d.J => (d.block j).val := by
  apply List.ext_getElem
  · simp [powBlkList]
  · intro i h1 h2
    simp only [powBlkList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hi : i < d.J := by simpa using h2
    exact (powSections_extra_getD d).2.2.2.2.2.1 ⟨i, hi⟩

/-! ## 4. Compiled `O(log p + 1)` region for `powGateCount` -/

private abbrev PGState := ℕ × ℕ × ℕ

private def pgRem (s : PGState) : ℕ := s.1
private def pgFlag (s : PGState) : ℕ := if s.2.1 = 0 then 1 else 0

private def pgStep (s : PGState) : PGState :=
  let rem := s.1
  let e := s.2.1
  let acc := s.2.2
  let half := e / 2
  let isOdd := e - 2 * half
  let sq := if half > 0 then 1 else 0
  (rem - 1, half, acc + isOdd + sq)

private noncomputable def pgStepRegion : VerifiedRegion pgStep := verified_action(pgStep)

private noncomputable def pgProbe : CheckedProbe (Countdown.more pgRem pgFlag) :=
  compile_checked_probe(Countdown.more pgRem pgFlag)

private def pgBound : IterationBound (Kernel.call pgStep pgStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s := SizeOK (m + 2 * k) s.1 ∧ SizeOK (m + 2 * k) s.2.1 ∧ SizeOK (m + 2 * k) s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    exact ⟨by simpa using h1, by simpa using h21, by simpa using h22⟩
  step := by
    intro m k s y _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨h1, h2, h3⟩ := hst
    have hv1 : s.1 < m + 2 * k := SizeOK.nat_iff.mp h1
    have hv2 : s.2.1 < m + 2 * k := SizeOK.nat_iff.mp h2
    have hv3 : s.2.2 < m + 2 * k := SizeOK.nat_iff.mp h3
    refine ⟨SizeOK.nat_iff.mpr (by unfold pgStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold pgStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold pgStep; dsimp only; split_ifs <;> omega)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨h1, h2, h3⟩ := hst
    exact SizeOK.pair_iff.mpr ⟨h1, SizeOK.pair_iff.mpr ⟨h2, h3⟩⟩

private instance : Growth pgRem := by unfold pgRem; infer_instance

private noncomputable def pgLoopRegion :
    VerifiedRegion (Countdown.output pgRem pgFlag pgStep) :=
  VerifiedRegion.countdown pgRem pgFlag pgStep pgStepRegion pgProbe (fun _ _ => rfl) pgBound

private def pgInit (p : ℕ) : PGState := (p, p, 0)
private def pgFinish (s : PGState) : ℕ := s.2.2

/-- Compiled `O(log p + 1)` function computing `powGateCount p`. -/
def powGateCountIter (p : ℕ) : ℕ := pgFinish (Countdown.output pgRem pgFlag pgStep (pgInit p))

noncomputable def powGateCountRegion : VerifiedRegion powGateCountIter :=
  ((verified_action(pgInit)).thenDo pgLoopRegion).thenDo (verified_action(pgFinish))

private theorem pgRun_spec (e : ℕ) :
    ∀ (rem acc : ℕ), e ≤ rem →
      (Countdown.run pgFlag pgStep rem (rem, e, acc)).2.2 = acc + powGateCount e ∧
      Countdown.charge pgFlag pgStep (fun _ => 1) rem (rem, e, acc) ≤
        if e = 0 then 1 else 3 * (Nat.log 2 e + 1) + 1 := by
  induction e using Nat.strongRecOn with
  | ind n ih =>
    intro rem acc hle
    cases n with
    | zero =>
      cases rem with
      | zero => simp [Countdown.run, Countdown.charge, powGateCount]
      | succ rem' =>
        simp [Countdown.run, Countdown.charge, pgFlag, powGateCount]
    | succ m =>
      have hrem_pos : 1 ≤ rem := by omega
      obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
      have hflag : pgFlag (rem' + 1, m + 1, acc) = 0 := by simp [pgFlag]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
      have hstep : pgStep (rem' + 1, m + 1, acc) =
          (rem', (m + 1) / 2,
            acc + (if (m + 1) % 2 = 1 then 1 else 0) + (if (m + 1) / 2 > 0 then 1 else 0)) := by
        unfold pgStep
        dsimp only
        have hrem_eq : rem' + 1 - 1 = rem' := by omega
        have hmod : m + 1 - 2 * ((m + 1) / 2) = if (m + 1) % 2 = 1 then 1 else 0 := by
          by_cases hodd : (m + 1) % 2 = 1 <;> simp only [hodd, ↓reduceIte] <;> omega
        rw [hrem_eq, hmod]
      have hrec := ih ((m + 1) / 2) hlt rem'
        (acc + (if (m + 1) % 2 = 1 then 1 else 0) + (if (m + 1) / 2 > 0 then 1 else 0))
        (by omega)
      rw [Countdown.run, Countdown.charge, if_pos hflag, if_pos hflag, hstep]
      constructor
      · rw [hrec.1, powGateCount]; omega
      · have hc := hrec.2
        by_cases hhalf : (m + 1) / 2 = 0
        · simp only [hhalf, ↓reduceIte, Nat.succ_ne_zero] at hc ⊢
          omega
        · have hlog : Nat.log 2 ((m + 1) / 2) + 1 = Nat.log 2 (m + 1) :=
            (Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ m + 1)).symm
          simp only [hhalf, ↓reduceIte, Nat.succ_ne_zero] at hc ⊢
          omega

theorem powGateCountIter_eq (p : ℕ) : powGateCountIter p = powGateCount p := by
  have h := (pgRun_spec p p 0 le_rfl).1
  simpa [powGateCountIter, pgFinish, pgInit, Countdown.output, pgRem] using h

theorem powGateCountRegion_cost (p : ℕ) :
    powGateCountRegion.plan.cost p ≤ 3 * (Nat.log 2 p + 1) + 4 := by
  have h := (pgRun_spec p p 0 le_rfl).2
  dsimp only [powGateCountRegion, VerifiedRegion.thenDo, VerifiedRegion.action, pgLoopRegion,
    VerifiedRegion.countdown, pgStepRegion, Algorithm.thenDo, Algorithm.act, Countdown.metered,
    pgInit, pgRem]
  split_ifs at h <;> omega

theorem powGateCount_ge_log_succ (p : ℕ) (hp : 1 ≤ p) :
    Nat.log 2 p + 1 ≤ powGateCount p := by
  induction p using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [powGateCount]
      by_cases hhalf : (m + 1) / 2 = 0
      · have hm0 : m = 0 := by omega
        subst hm0; simp [powGateCount]
      · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
        have hrec := ih ((m + 1) / 2) hlt (by omega)
        have hlog : Nat.log 2 ((m + 1) / 2) + 1 = Nat.log 2 (m + 1) :=
          (Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ m + 1)).symm
        have hgt : (m + 1) / 2 > 0 := by omega
        simp only [hgt, ↓reduceIte]
        omega

/-! ## 5. Flat 5-phase `VerifiedRegion.countdown` circuit emitter -/

/-- State for the flat 5-phase circuit emitter:
- `st.1` = `((rem, phase), (K, r, p, U), (B, base, gPos, kB), (t, rowIdx, totalAcc, curSz),
            (linAcc, e, pAcc, pCur, wPos))`
- `st.2` = `(stream, counts, dir, rows)`. -/
private abbrev EmitScalars :=
  (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)

private abbrev EmitLists :=
  List ℕ × List ℕ × List (ℕ × ℕ × ℕ) × List Rational.RatRow

private abbrev EmitState := EmitScalars × EmitLists

private def emitRem (s : EmitState) : ℕ := s.1.1.1
private def emitFlag (s : EmitState) : ℕ := if s.1.1.2 = 5 then 1 else 0

private def emitStep (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let phase := s.1.1.2
  let K := s.1.2.1.1
  let r := s.1.2.1.2.1
  let p := s.1.2.1.2.2.1
  let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1
  let base := s.1.2.2.1.2.1
  let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2
  let t := s.1.2.2.2.1.1
  let rowIdx := s.1.2.2.2.1.2.1
  let totalAcc := s.1.2.2.2.1.2.2.1
  let curSz := s.1.2.2.2.1.2.2.2
  let linAcc := s.1.2.2.2.2.1
  let e := s.1.2.2.2.2.2.1
  let pAcc := s.1.2.2.2.2.2.2.1
  let pCur := s.1.2.2.2.2.2.2.2.1
  let wPos := s.1.2.2.2.2.2.2.2.2
  let stream := s.2.1
  let counts := s.2.2.1
  let dir := s.2.2.2.1
  let rows := s.2.2.2.2
  if phase = 0 then
    let kB' := counts.getD B 0
    let ph' := if 0 < kB' then 1 else 2
    (((rem - 1, ph'), (K, r, p, U), (B, base, gPos, kB'), (0, rowIdx, totalAcc, curSz),
      (linAcc, e, pAcc, pCur, wPos + 1)), (stream, counts, dir, rows))
  else if phase = 1 then
    let rows' := rows.set gPos (0, t, 0, ((0, 0), 0))
    let t' := t + 1
    let ph' := if t' < kB then 1 else 2
    (((rem - 1, ph'), (K, r, p, U), (B, base, gPos + 1, kB), (t', rowIdx, totalAcc, curSz),
      (linAcc, e, pAcc, pCur, wPos)), (stream, counts, dir, rows'))
  else if phase = 2 then
    let rows1 := rows.set gPos (1, 0, 0, ((0, 0), 1))
    let rows2 := rows1.set (gPos + 1) (1, 0, 0, ((1, 0), 1))
    let ph' := if 0 < kB then 3 else 4
    (((rem - 1, ph'), (K, r, p, U), (B, base, gPos + 2, kB), (0, 0, kB, kB + 2),
      (kB, p, kB + 1, kB, wPos + 1)), (stream, counts, dir, rows2))
  else if phase = 3 then
    let w := stream.getD wPos 0
    let rows1 := rows.set gPos (1, 0, 0, ((w, 0), U))
    let rows2 := rows1.set (gPos + 1) (3, curSz, t, ((0, 0), 0))
    let rows3 := rows2.set (gPos + 2) (2, linAcc, curSz + 1, ((0, 0), 0))
    let linAcc' := curSz + 2
    let t' := t + 1
    let ph' := if t' < kB then 3 else 4
    (((rem - 1, ph'), (K, r, p, U), (B, base, gPos + 3, kB),
      (t', rowIdx, totalAcc, curSz + 3),
      (linAcc', p, kB + 1, linAcc', wPos + 1)), (stream, counts, dir, rows3))
  else
    let half := e / 2
    let isOdd := e - 2 * half
    let rows1 := if isOdd = 1 then rows.set gPos (3, pAcc, pCur, ((0, 0), 0)) else rows
    let pAcc1 := if isOdd = 1 then curSz else pAcc
    let curSz1 := if isOdd = 1 then curSz + 1 else curSz
    let gPos1 := if isOdd = 1 then gPos + 1 else gPos
    if 0 < half then
      let rows2 := rows1.set gPos1 (3, pCur, pCur, ((0, 0), 0))
      (((rem - 1, 4), (K, r, p, U), (B, base, gPos1 + 1, kB),
        (t, rowIdx, totalAcc, curSz1 + 1),
        (linAcc, half, pAcc1, curSz1, wPos)), (stream, counts, dir, rows2))
    else
      let rows2 := rows1.set gPos1 (2, totalAcc, pAcc1, ((0, 0), 0))
      let curSz2 := curSz1 + 1
      let gPos2 := gPos1 + 1
      let rowIdx' := rowIdx + 1
      if rowIdx' < r then
        let ph' := if 0 < kB then 3 else 4
        (((rem - 1, ph'), (K, r, p, U), (B, base, gPos2, kB),
          (0, rowIdx', curSz1, curSz2),
          (kB, p, kB + 1, kB, wPos + 1)), (stream, counts, dir, rows2))
      else
        let dir' := dir.set B (base, curSz2, curSz2 - 1)
        let B' := B + 1
        let ph' := if B' < K then 0 else 5
        (((rem - 1, ph'), (K, r, p, U), (B', gPos2, gPos2, kB),
          (0, rowIdx', curSz1, curSz2),
          (linAcc, 0, pAcc1, pCur, wPos)), (stream, counts, dir', rows2))

private def emitStep0 (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let rowIdx := s.1.2.2.2.1.2.1; let totalAcc := s.1.2.2.2.1.2.2.1; let curSz := s.1.2.2.2.1.2.2.2
  let linAcc := s.1.2.2.2.2.1; let e := s.1.2.2.2.2.2.1; let pAcc := s.1.2.2.2.2.2.2.1
  let pCur := s.1.2.2.2.2.2.2.2.1; let wPos := s.1.2.2.2.2.2.2.2.2
  let kB' := s.2.2.1.getD B 0
  let ph' := if 0 < kB' then 1 else 2
  (((rem - 1, ph'), (K, r, p, U), (B, base, gPos, kB'), (0, rowIdx, totalAcc, curSz),
    (linAcc, e, pAcc, pCur, wPos + 1)), s.2)

private def emitStep1 (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2; let t := s.1.2.2.2.1.1
  let rowIdx := s.1.2.2.2.1.2.1; let totalAcc := s.1.2.2.2.1.2.2.1; let curSz := s.1.2.2.2.1.2.2.2
  let linAcc := s.1.2.2.2.2.1; let e := s.1.2.2.2.2.2.1; let pAcc := s.1.2.2.2.2.2.2.1
  let pCur := s.1.2.2.2.2.2.2.2.1; let wPos := s.1.2.2.2.2.2.2.2.2
  let rows' := s.2.2.2.2.set gPos (0, t, 0, ((0, 0), 0))
  let t' := t + 1
  let ph' := if t' < kB then 1 else 2
  (((rem - 1, ph'), (K, r, p, U), (B, base, gPos + 1, kB), (t', rowIdx, totalAcc, curSz),
    (linAcc, e, pAcc, pCur, wPos)), (s.2.1, s.2.2.1, s.2.2.2.1, rows'))

private def emitStep2 (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2; let wPos := s.1.2.2.2.2.2.2.2.2
  let rows1 := s.2.2.2.2.set gPos (1, 0, 0, ((0, 0), 1))
  let rows2 := rows1.set (gPos + 1) (1, 0, 0, ((1, 0), 1))
  let ph' := if 0 < kB then 3 else 4
  (((rem - 1, ph'), (K, r, p, U), (B, base, gPos + 2, kB), (0, 0, kB, kB + 2),
    (kB, p, kB + 1, kB, wPos + 1)), (s.2.1, s.2.2.1, s.2.2.2.1, rows2))

private def emitStep3 (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2; let t := s.1.2.2.2.1.1
  let rowIdx := s.1.2.2.2.1.2.1; let totalAcc := s.1.2.2.2.1.2.2.1; let curSz := s.1.2.2.2.1.2.2.2
  let linAcc := s.1.2.2.2.2.1; let wPos := s.1.2.2.2.2.2.2.2.2
  let w := s.2.1.getD wPos 0
  let rows1 := s.2.2.2.2.set gPos (1, 0, 0, ((w, 0), U))
  let rows2 := rows1.set (gPos + 1) (3, curSz, t, ((0, 0), 0))
  let rows3 := rows2.set (gPos + 2) (2, linAcc, curSz + 1, ((0, 0), 0))
  let linAcc' := curSz + 2
  let t' := t + 1
  let ph' := if t' < kB then 3 else 4
  (((rem - 1, ph'), (K, r, p, U), (B, base, gPos + 3, kB),
    (t', rowIdx, totalAcc, curSz + 3),
    (linAcc', p, kB + 1, linAcc', wPos + 1)), (s.2.1, s.2.2.1, s.2.2.2.1, rows3))

private def emitStep4a (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2; let t := s.1.2.2.2.1.1
  let rowIdx := s.1.2.2.2.1.2.1; let totalAcc := s.1.2.2.2.1.2.2.1; let curSz := s.1.2.2.2.1.2.2.2
  let linAcc := s.1.2.2.2.2.1; let e := s.1.2.2.2.2.2.1; let pAcc := s.1.2.2.2.2.2.2.1
  let pCur := s.1.2.2.2.2.2.2.2.1; let wPos := s.1.2.2.2.2.2.2.2.2
  let half := e / 2
  let isOdd := e - 2 * half
  let rows1 := if isOdd = 1 then s.2.2.2.2.set gPos (3, pAcc, pCur, ((0, 0), 0)) else s.2.2.2.2
  let pAcc1 := if isOdd = 1 then curSz else pAcc
  let curSz1 := if isOdd = 1 then curSz + 1 else curSz
  let gPos1 := if isOdd = 1 then gPos + 1 else gPos
  let rows2 := rows1.set gPos1 (3, pCur, pCur, ((0, 0), 0))
  (((rem - 1, 4), (K, r, p, U), (B, base, gPos1 + 1, kB),
    (t, rowIdx, totalAcc, curSz1 + 1),
    (linAcc, half, pAcc1, curSz1, wPos)), (s.2.1, s.2.2.1, s.2.2.2.1, rows2))

private def emitStep4b (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2
  let rowIdx := s.1.2.2.2.1.2.1; let totalAcc := s.1.2.2.2.1.2.2.1; let curSz := s.1.2.2.2.1.2.2.2
  let e := s.1.2.2.2.2.2.1; let pAcc := s.1.2.2.2.2.2.2.1
  let pCur := s.1.2.2.2.2.2.2.2.1; let wPos := s.1.2.2.2.2.2.2.2.2
  let half := e / 2
  let isOdd := e - 2 * half
  let rows1 := if isOdd = 1 then s.2.2.2.2.set gPos (3, pAcc, pCur, ((0, 0), 0)) else s.2.2.2.2
  let pAcc1 := if isOdd = 1 then curSz else pAcc
  let curSz1 := if isOdd = 1 then curSz + 1 else curSz
  let gPos1 := if isOdd = 1 then gPos + 1 else gPos
  let rows2 := rows1.set gPos1 (2, totalAcc, pAcc1, ((0, 0), 0))
  let ph' := if 0 < kB then 3 else 4
  (((rem - 1, ph'), (K, r, p, U), (B, base, gPos1 + 1, kB),
    (0, rowIdx + 1, curSz1, curSz1 + 1),
    (kB, p, kB + 1, kB, wPos + 1)), (s.2.1, s.2.2.1, s.2.2.2.1, rows2))

private def emitStep4c (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2
  let rowIdx := s.1.2.2.2.1.2.1; let totalAcc := s.1.2.2.2.1.2.2.1; let curSz := s.1.2.2.2.1.2.2.2
  let linAcc := s.1.2.2.2.2.1; let e := s.1.2.2.2.2.2.1; let pAcc := s.1.2.2.2.2.2.2.1
  let pCur := s.1.2.2.2.2.2.2.2.1; let wPos := s.1.2.2.2.2.2.2.2.2
  let half := e / 2
  let isOdd := e - 2 * half
  let rows1 := if isOdd = 1 then s.2.2.2.2.set gPos (3, pAcc, pCur, ((0, 0), 0)) else s.2.2.2.2
  let pAcc1 := if isOdd = 1 then curSz else pAcc
  let curSz1 := if isOdd = 1 then curSz + 1 else curSz
  let gPos1 := if isOdd = 1 then gPos + 1 else gPos
  let rows2 := rows1.set gPos1 (2, totalAcc, pAcc1, ((0, 0), 0))
  let curSz2 := curSz1 + 1
  let gPos2 := gPos1 + 1
  let dir' := s.2.2.2.1.set B (base, curSz2, curSz2 - 1)
  let B' := B + 1
  let ph' := if B' < K then 0 else 5
  (((rem - 1, ph'), (K, r, p, U), (B', gPos2, gPos2, kB),
    (0, rowIdx + 1, curSz1, curSz2),
    (linAcc, 0, pAcc1, pCur, wPos)), (s.2.1, s.2.2.1, dir', rows2))

private def emitIsPh0 (s : EmitState) : Prop := s.1.1.2 = 0
private def emitIsPh1 (s : EmitState) : Prop := s.1.1.2 = 1
private def emitIsPh2 (s : EmitState) : Prop := s.1.1.2 = 2
private def emitIsPh3 (s : EmitState) : Prop := s.1.1.2 = 3
private def emitIsHalfPos (s : EmitState) : Prop := 0 < s.1.2.2.2.2.2.1 / 2
private def emitIsMoreRows (s : EmitState) : Prop := s.1.2.2.2.1.2.1 + 1 < s.1.2.1.2.1

private instance : DecidablePred emitIsPh0 := fun s => inferInstanceAs (Decidable (s.1.1.2 = 0))
private instance : DecidablePred emitIsPh1 := fun s => inferInstanceAs (Decidable (s.1.1.2 = 1))
private instance : DecidablePred emitIsPh2 := fun s => inferInstanceAs (Decidable (s.1.1.2 = 2))
private instance : DecidablePred emitIsPh3 := fun s => inferInstanceAs (Decidable (s.1.1.2 = 3))
private instance : DecidablePred emitIsHalfPos :=
  fun s => inferInstanceAs (Decidable (0 < s.1.2.2.2.2.2.1 / 2))
private instance : DecidablePred emitIsMoreRows :=
  fun s => inferInstanceAs (Decidable (s.1.2.2.2.1.2.1 + 1 < s.1.2.1.2.1))

private def emitStep2w1 (s : EmitState) : EmitState :=
  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.set s.1.2.2.1.2.2.1 (1, 0, 0, ((0, 0), 1)))

private def emitStep2w2 (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2; let wPos := s.1.2.2.2.2.2.2.2.2
  let rows2 := s.2.2.2.2.set (gPos + 1) (1, 0, 0, ((1, 0), 1))
  let ph' := if 0 < kB then 3 else 4
  (((rem - 1, ph'), (K, r, p, U), (B, base, gPos + 2, kB), (0, 0, kB, kB + 2),
    (kB, p, kB + 1, kB, wPos + 1)), (s.2.1, s.2.2.1, s.2.2.2.1, rows2))

private def emitStep3w1 (s : EmitState) : EmitState :=
  let U := s.1.2.1.2.2.2; let gPos := s.1.2.2.1.2.2.1; let wPos := s.1.2.2.2.2.2.2.2.2
  let w := s.2.1.getD wPos 0
  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.set gPos (1, 0, 0, ((w, 0), U)))

private def emitStep3w2 (s : EmitState) : EmitState :=
  let gPos := s.1.2.2.1.2.2.1; let t := s.1.2.2.2.1.1; let curSz := s.1.2.2.2.1.2.2.2
  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.set (gPos + 1) (3, curSz, t, ((0, 0), 0)))

private def emitStep3w3 (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2; let t := s.1.2.2.2.1.1
  let rowIdx := s.1.2.2.2.1.2.1; let totalAcc := s.1.2.2.2.1.2.2.1; let curSz := s.1.2.2.2.1.2.2.2
  let linAcc := s.1.2.2.2.2.1; let wPos := s.1.2.2.2.2.2.2.2.2
  let rows3 := s.2.2.2.2.set (gPos + 2) (2, linAcc, curSz + 1, ((0, 0), 0))
  let linAcc' := curSz + 2
  let t' := t + 1
  let ph' := if t' < kB then 3 else 4
  (((rem - 1, ph'), (K, r, p, U), (B, base, gPos + 3, kB),
    (t', rowIdx, totalAcc, curSz + 3),
    (linAcc', p, kB + 1, linAcc', wPos + 1)), (s.2.1, s.2.2.1, s.2.2.2.1, rows3))

private def emitIsOdd (s : EmitState) : Prop :=
  s.1.2.2.2.2.2.1 - 2 * (s.1.2.2.2.2.2.1 / 2) = 1

private instance : DecidablePred emitIsOdd :=
  fun s => inferInstanceAs (Decidable (s.1.2.2.2.2.2.1 - 2 * (s.1.2.2.2.2.2.1 / 2) = 1))

private def emitStep4OddWrite (s : EmitState) : EmitState :=
  let gPos := s.1.2.2.1.2.2.1; let pAcc := s.1.2.2.2.2.2.2.1; let pCur := s.1.2.2.2.2.2.2.2.1
  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.set gPos (3, pAcc, pCur, ((0, 0), 0)))

private def emitStep4Id (s : EmitState) : EmitState := s

private def emitStep4aW2 (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2; let t := s.1.2.2.2.1.1
  let rowIdx := s.1.2.2.2.1.2.1; let totalAcc := s.1.2.2.2.1.2.2.1; let curSz := s.1.2.2.2.1.2.2.2
  let linAcc := s.1.2.2.2.2.1; let e := s.1.2.2.2.2.2.1; let pAcc := s.1.2.2.2.2.2.2.1
  let pCur := s.1.2.2.2.2.2.2.2.1; let wPos := s.1.2.2.2.2.2.2.2.2
  let half := e / 2
  let isOdd := e - 2 * half
  let pAcc1 := if isOdd = 1 then curSz else pAcc
  let curSz1 := if isOdd = 1 then curSz + 1 else curSz
  let gPos1 := if isOdd = 1 then gPos + 1 else gPos
  let rows2 := s.2.2.2.2.set gPos1 (3, pCur, pCur, ((0, 0), 0))
  (((rem - 1, 4), (K, r, p, U), (B, base, gPos1 + 1, kB),
    (t, rowIdx, totalAcc, curSz1 + 1),
    (linAcc, half, pAcc1, curSz1, wPos)), (s.2.1, s.2.2.1, s.2.2.2.1, rows2))

private def emitStep4bW2 (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2
  let rowIdx := s.1.2.2.2.1.2.1; let totalAcc := s.1.2.2.2.1.2.2.1; let curSz := s.1.2.2.2.1.2.2.2
  let e := s.1.2.2.2.2.2.1; let pAcc := s.1.2.2.2.2.2.2.1
  let wPos := s.1.2.2.2.2.2.2.2.2
  let half := e / 2
  let isOdd := e - 2 * half
  let pAcc1 := if isOdd = 1 then curSz else pAcc
  let curSz1 := if isOdd = 1 then curSz + 1 else curSz
  let gPos1 := if isOdd = 1 then gPos + 1 else gPos
  let rows2 := s.2.2.2.2.set gPos1 (2, totalAcc, pAcc1, ((0, 0), 0))
  let ph' := if 0 < kB then 3 else 4
  (((rem - 1, ph'), (K, r, p, U), (B, base, gPos1 + 1, kB),
    (0, rowIdx + 1, curSz1, curSz1 + 1),
    (kB, p, kB + 1, kB, wPos + 1)), (s.2.1, s.2.2.1, s.2.2.2.1, rows2))

private def emitStep4cW2 (s : EmitState) : EmitState :=
  let gPos := s.1.2.2.1.2.2.1
  let totalAcc := s.1.2.2.2.1.2.2.1; let curSz := s.1.2.2.2.1.2.2.2
  let e := s.1.2.2.2.2.2.1; let pAcc := s.1.2.2.2.2.2.2.1
  let half := e / 2
  let isOdd := e - 2 * half
  let pAcc1 := if isOdd = 1 then curSz else pAcc
  let gPos1 := if isOdd = 1 then gPos + 1 else gPos
  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.set gPos1 (2, totalAcc, pAcc1, ((0, 0), 0)))

private def emitStep4cW3 (s : EmitState) : EmitState :=
  let rem := s.1.1.1
  let K := s.1.2.1.1; let r := s.1.2.1.2.1; let p := s.1.2.1.2.2.1; let U := s.1.2.1.2.2.2
  let B := s.1.2.2.1.1; let base := s.1.2.2.1.2.1; let gPos := s.1.2.2.1.2.2.1
  let kB := s.1.2.2.1.2.2.2
  let rowIdx := s.1.2.2.2.1.2.1; let curSz := s.1.2.2.2.1.2.2.2
  let linAcc := s.1.2.2.2.2.1; let e := s.1.2.2.2.2.2.1; let pAcc := s.1.2.2.2.2.2.2.1
  let pCur := s.1.2.2.2.2.2.2.2.1; let wPos := s.1.2.2.2.2.2.2.2.2
  let half := e / 2
  let isOdd := e - 2 * half
  let pAcc1 := if isOdd = 1 then curSz else pAcc
  let curSz1 := if isOdd = 1 then curSz + 1 else curSz
  let gPos1 := if isOdd = 1 then gPos + 1 else gPos
  let curSz2 := curSz1 + 1
  let gPos2 := gPos1 + 1
  let dir' := s.2.2.2.1.set B (base, curSz2, curSz2 - 1)
  let B' := B + 1
  let ph' := if B' < K then 0 else 5
  (((rem - 1, ph'), (K, r, p, U), (B', gPos2, gPos2, kB),
    (0, rowIdx + 1, curSz1, curSz2),
    (linAcc, 0, pAcc1, pCur, wPos)), (s.2.1, s.2.2.1, dir', s.2.2.2.2))

private noncomputable def emitStep0Region : VerifiedRegion emitStep0 := verified_action(emitStep0)
private noncomputable def emitStep1Region : VerifiedRegion emitStep1 := verified_action(emitStep1)

private noncomputable def emitStep2Region : VerifiedRegion emitStep2 :=
  ((verified_action(emitStep2w1)).thenDo (verified_action(emitStep2w2))).congr (fun _ => rfl)

set_option maxHeartbeats 600000 in -- 3-stage 1-write emitStep3 composition
private noncomputable def emitStep3Region : VerifiedRegion emitStep3 :=
  (((verified_action(emitStep3w1)).thenDo (verified_action(emitStep3w2))).thenDo
    (verified_action(emitStep3w3))).congr (fun _ => rfl)

private noncomputable def emitOddProbe : CheckedProbe emitIsOdd := compile_checked_probe(emitIsOdd)

private noncomputable def emitStep4OddRegion :=
  VerifiedRegion.branch emitIsOdd emitOddProbe
    (verified_action(emitStep4OddWrite)) (verified_action(emitStep4Id))

private noncomputable def emitStep4aRegion : VerifiedRegion emitStep4a :=
  (emitStep4OddRegion.thenDo (verified_action(emitStep4aW2))).congr (fun s => by
    unfold emitStep4a emitStep4aW2 emitStep4OddWrite emitStep4Id emitIsOdd
    dsimp only; split_ifs <;> rfl)

private noncomputable def emitStep4bRegion : VerifiedRegion emitStep4b :=
  (emitStep4OddRegion.thenDo (verified_action(emitStep4bW2))).congr (fun s => by
    unfold emitStep4b emitStep4bW2 emitStep4OddWrite emitStep4Id emitIsOdd
    dsimp only; split_ifs <;> rfl)

private noncomputable def emitStep4cRegion : VerifiedRegion emitStep4c :=
  ((emitStep4OddRegion.thenDo (verified_action(emitStep4cW2))).thenDo
    (verified_action(emitStep4cW3))).congr (fun s => by
      unfold emitStep4c emitStep4cW2 emitStep4cW3 emitStep4OddWrite emitStep4Id emitIsOdd
      dsimp only; split_ifs <;> rfl)

private noncomputable def emitPh0Probe : CheckedProbe emitIsPh0 := compile_checked_probe(emitIsPh0)
private noncomputable def emitPh1Probe : CheckedProbe emitIsPh1 := compile_checked_probe(emitIsPh1)
private noncomputable def emitPh2Probe : CheckedProbe emitIsPh2 := compile_checked_probe(emitIsPh2)
private noncomputable def emitPh3Probe : CheckedProbe emitIsPh3 := compile_checked_probe(emitIsPh3)
private noncomputable def emitHalfProbe : CheckedProbe emitIsHalfPos :=
  compile_checked_probe(emitIsHalfPos)
private noncomputable def emitMoreRowsProbe : CheckedProbe emitIsMoreRows :=
  compile_checked_probe(emitIsMoreRows)

private noncomputable def emitStepRegion : VerifiedRegion emitStep :=
  let r4bc := VerifiedRegion.branch emitIsMoreRows emitMoreRowsProbe emitStep4bRegion emitStep4cRegion
  let r4 := VerifiedRegion.branch emitIsHalfPos emitHalfProbe emitStep4aRegion r4bc
  let r34 := VerifiedRegion.branch emitIsPh3 emitPh3Probe emitStep3Region r4
  let r234 := VerifiedRegion.branch emitIsPh2 emitPh2Probe emitStep2Region r34
  let r1234 := VerifiedRegion.branch emitIsPh1 emitPh1Probe emitStep1Region r234
  (VerifiedRegion.branch emitIsPh0 emitPh0Probe emitStep0Region r1234).congr (fun s => by
    unfold emitStep emitStep0 emitStep1 emitStep2 emitStep3 emitStep4a emitStep4b emitStep4c
      emitIsPh0 emitIsPh1 emitIsPh2 emitIsPh3 emitIsHalfPos emitIsMoreRows
    rfl)

private theorem emitStepRegion_cost_le (s : EmitState) : emitStepRegion.plan.cost s ≤ 11 := by
  dsimp only [emitStepRegion, VerifiedRegion.congr, VerifiedRegion.branch, VerifiedRegion.thenDo,
    emitStep0Region, emitStep1Region, emitStep2Region, emitStep3Region, emitStep4aRegion,
    emitStep4bRegion, emitStep4cRegion, emitStep4OddRegion, VerifiedRegion.action,
    Algorithm.congr, Algorithm.branchMetered, Algorithm.thenDo, Algorithm.act]
  split_ifs <;> omega

private noncomputable def emitProbe : CheckedProbe (Countdown.more emitRem emitFlag) :=
  compile_checked_probe(Countdown.more emitRem emitFlag)

private theorem sizeOK_ratRow {M : ℕ} {a b c d1 d2 e : ℕ}
    (ha : a < M) (hb : b < M) (hc : c < M) (hd1 : d1 < M) (hd2 : d2 < M) (he : e < M) :
    SizeOK M ((a, b, c, ((d1, d2), e)) : Rational.RatRow) :=
  SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ha,
    SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hb,
      SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hc,
        SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hd1, SizeOK.nat_iff.mpr hd2⟩,
          SizeOK.nat_iff.mpr he⟩⟩⟩⟩

private theorem sizeOK_triple {M a b c : ℕ} (ha : a < M) (hb : b < M) (hc : c < M) :
    SizeOK M ((a, b, c) : ℕ × ℕ × ℕ) :=
  SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ha,
    SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hb, SizeOK.nat_iff.mpr hc⟩⟩

private def emitBound : IterationBound (Kernel.call emitStep emitStepRegion.plan.cost) where
  cap := Envelope.linear 6
  inv m k s :=
    let M := m + 6 * k
    SizeOK M s.1 ∧ SizeOK M s.2.1 ∧ SizeOK M s.2.2.1 ∧ SizeOK M s.2.2.2.1 ∧ SizeOK M s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    exact ⟨by simpa using h1, by simpa using h21, by simpa using h221,
      by simpa using h2221, by simpa using h2222⟩
  step := by
    intro m k s y _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    rcases s with
      ⟨⟨⟨rem, ph⟩, ⟨K, r, p, U⟩, ⟨B, base, gPos, kB⟩, ⟨t, rowIdx, tot, curSz⟩,
        ⟨lin, e, pAcc, pCur, wPos⟩⟩, str, cnt, dir, rows⟩
    obtain ⟨hs1, hstr, hcnt, hdir, hrows⟩ := hst
    set M := m + 6 * k
    set M' := m + 6 * (k + 1)
    have hMM' : M + 6 = M' := by omega
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp hs1
    obtain ⟨hrem, hph⟩ := SizeOK.pair_iff.mp h11
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨hK, h1212⟩ := SizeOK.pair_iff.mp h121
    obtain ⟨hr, h12122⟩ := SizeOK.pair_iff.mp h1212
    obtain ⟨hp, hU⟩ := SizeOK.pair_iff.mp h12122
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨hB, h12212⟩ := SizeOK.pair_iff.mp h1221
    obtain ⟨hbase, h122122⟩ := SizeOK.pair_iff.mp h12212
    obtain ⟨hgPos, hkB⟩ := SizeOK.pair_iff.mp h122122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨ht, h122212⟩ := SizeOK.pair_iff.mp h12221
    obtain ⟨hrowIdx, h1222122⟩ := SizeOK.pair_iff.mp h122212
    obtain ⟨htot, hcurSz⟩ := SizeOK.pair_iff.mp h1222122
    obtain ⟨hlin, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨he, h1222222⟩ := SizeOK.pair_iff.mp h122222
    obtain ⟨hpAcc, h12222222⟩ := SizeOK.pair_iff.mp h1222222
    obtain ⟨hpCur, hwPos⟩ := SizeOK.pair_iff.mp h12222222
    have hremV : rem < M := SizeOK.nat_iff.mp hrem
    have hphV : ph < M := SizeOK.nat_iff.mp hph
    have hKV : K < M := SizeOK.nat_iff.mp hK
    have hrV : r < M := SizeOK.nat_iff.mp hr
    have hpV : p < M := SizeOK.nat_iff.mp hp
    have hUV : U < M := SizeOK.nat_iff.mp hU
    have hBV : B < M := SizeOK.nat_iff.mp hB
    have hbaseV : base < M := SizeOK.nat_iff.mp hbase
    have hgPosV : gPos < M := SizeOK.nat_iff.mp hgPos
    have hkBV : kB < M := SizeOK.nat_iff.mp hkB
    have htV : t < M := SizeOK.nat_iff.mp ht
    have hrowIdxV : rowIdx < M := SizeOK.nat_iff.mp hrowIdx
    have htotV : tot < M := SizeOK.nat_iff.mp htot
    have hcurSzV : curSz < M := SizeOK.nat_iff.mp hcurSz
    have hlinV : lin < M := SizeOK.nat_iff.mp hlin
    have heV : e < M := SizeOK.nat_iff.mp he
    have hpAccV : pAcc < M := SizeOK.nat_iff.mp hpAcc
    have hpCurV : pCur < M := SizeOK.nat_iff.mp hpCur
    have hwPosV : wPos < M := SizeOK.nat_iff.mp hwPos
    have hMpos : 0 < M := by omega
    have hgetCnt : cnt.getD B 0 < M := by
      rw [List.getD_eq_getElem?_getD]
      exact SizeOK.nat_iff.mp (SizeOK.rowGet hcnt (SizeOK.nat_iff.mpr hMpos))
    have hgetStr : str.getD wPos 0 < M := by
      rw [List.getD_eq_getElem?_getD]
      exact SizeOK.nat_iff.mp (SizeOK.rowGet hstr (SizeOK.nat_iff.mpr hMpos))
    have hstr' : SizeOK M' str := hstr.widen (by omega)
    have hcnt' : SizeOK M' cnt := hcnt.widen (by omega)
    have hdir' : SizeOK M' dir := hdir.widen (by omega)
    have hrows' : SizeOK M' rows := hrows.widen (by omega)
    have hmkSc : ∀ {a1 a2 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e1 e2 e3 e4 e5 : ℕ},
        a1 < M' → a2 < M' → b1 < M' → b2 < M' → b3 < M' → b4 < M' →
        c1 < M' → c2 < M' → c3 < M' → c4 < M' →
        d1 < M' → d2 < M' → d3 < M' → d4 < M' →
        e1 < M' → e2 < M' → e3 < M' → e4 < M' → e5 < M' →
        SizeOK M' (((a1, a2), (b1, b2, b3, b4), (c1, c2, c3, c4), (d1, d2, d3, d4),
          (e1, e2, e3, e4, e5)) : EmitScalars) := fun
        ha1 ha2 hb1 hb2 hb3 hb4 hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4 he1 he2 he3 he4 he5 =>
      SizeOK.pair_iff.mpr ⟨
        SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ha1, SizeOK.nat_iff.mpr ha2⟩,
        SizeOK.pair_iff.mpr ⟨
          SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hb1,
            SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hb2,
              SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hb3, SizeOK.nat_iff.mpr hb4⟩⟩⟩,
          SizeOK.pair_iff.mpr ⟨
            SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hc1,
              SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hc2,
                SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hc3, SizeOK.nat_iff.mpr hc4⟩⟩⟩,
            SizeOK.pair_iff.mpr ⟨
              SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hd1,
                SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hd2,
                  SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hd3, SizeOK.nat_iff.mpr hd4⟩⟩⟩,
              SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr he1,
                SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr he2,
                  SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr he3,
                    SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr he4,
                      SizeOK.nat_iff.mpr he5⟩⟩⟩⟩⟩⟩⟩⟩
    unfold emitStep
    dsimp only
    by_cases hp0 : ph = 0
    · simp only [hp0, ↓reduceIte]
      refine ⟨hmkSc (by omega) (by split_ifs <;> omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hstr', hcnt', hdir', hrows'⟩
    · simp only [hp0, ↓reduceIte]
      by_cases hp1 : ph = 1
      · simp only [hp1, ↓reduceIte]
        refine ⟨hmkSc (by omega) (by split_ifs <;> omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hstr', hcnt', hdir',
          SizeOK.rowSet hrows' (sizeOK_ratRow (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega))⟩
      · simp only [hp1, ↓reduceIte]
        by_cases hp2 : ph = 2
        · simp only [hp2, ↓reduceIte]
          refine ⟨hmkSc (by omega) (by split_ifs <;> omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            hstr', hcnt', hdir',
            SizeOK.rowSet (SizeOK.rowSet hrows'
              (sizeOK_ratRow (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
              (sizeOK_ratRow (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩
        · simp only [hp2, ↓reduceIte]
          by_cases hp3 : ph = 3
          · simp only [hp3, ↓reduceIte]
            refine ⟨hmkSc (by omega) (by split_ifs <;> omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hstr', hcnt', hdir',
              SizeOK.rowSet (SizeOK.rowSet (SizeOK.rowSet hrows'
                (sizeOK_ratRow (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
                (sizeOK_ratRow (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
                (sizeOK_ratRow (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩
          · simp only [hp3, ↓reduceIte]
            have hrows1 : SizeOK M'
                (if e - 2 * (e / 2) = 1 then
                  rows.set gPos (3, pAcc, pCur, ((0, 0), 0))
                else rows) := by
              split_ifs
              · exact SizeOK.rowSet hrows' (sizeOK_ratRow (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega))
              · exact hrows'
            by_cases hhalf : 0 < e / 2
            · simp only [hhalf, ↓reduceIte]
              refine ⟨hmkSc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by split_ifs <;> omega) (by omega)
                (by omega) (by omega) (by omega) (by split_ifs <;> omega)
                (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega),
                hstr', hcnt', hdir',
                SizeOK.rowSet hrows1 (sizeOK_ratRow (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega))⟩
            · simp only [hhalf, ↓reduceIte]
              by_cases hmore : rowIdx + 1 < r
              · simp only [hmore, ↓reduceIte]
                refine ⟨hmkSc (by omega) (by split_ifs <;> omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by split_ifs <;> omega) (by omega)
                  (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
                  (by omega) (by omega) (by omega) (by omega) (by omega),
                  hstr', hcnt', hdir',
                  SizeOK.rowSet hrows1 (sizeOK_ratRow (by omega) (by omega)
                    (by split_ifs <;> omega) (by omega) (by omega) (by omega))⟩
              · simp only [hmore, ↓reduceIte]
                refine ⟨hmkSc (by omega) (by split_ifs <;> omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega)
                  (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
                  (by omega) (by omega) (by split_ifs <;> omega) (by omega) (by omega),
                  hstr', hcnt',
                  SizeOK.rowSet hdir' (sizeOK_triple (by omega) (by split_ifs <;> omega)
                    (by split_ifs <;> omega)),
                  SizeOK.rowSet hrows1 (sizeOK_ratRow (by omega) (by omega)
                    (by split_ifs <;> omega) (by omega) (by omega) (by omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨h1, h2, h3, h4, h5⟩ := hst
    exact SizeOK.pair_iff.mpr ⟨h1,
      SizeOK.pair_iff.mpr ⟨h2,
        SizeOK.pair_iff.mpr ⟨h3, SizeOK.pair_iff.mpr ⟨h4, h5⟩⟩⟩⟩

private instance : Growth emitRem := by unfold emitRem; infer_instance

private noncomputable def emitLoopRegion :
    VerifiedRegion (Countdown.output emitRem emitFlag emitStep) :=
  VerifiedRegion.countdown emitRem emitFlag emitStep emitStepRegion emitProbe
    (fun s _ => by unfold emitRem emitStep; dsimp only; split_ifs <;> rfl) emitBound

/-! ## 6. Exact correctness of the 5-phase emitter -/

/-- Helper: `rows` agrees with a list `L` on `[pos .. pos + L.length - 1]`. -/
private structure MatchesAt {α : Type*} (rows : List α) (pos : ℕ) (L : List α) : Prop where
  le : pos + L.length ≤ rows.length
  at_eq : ∀ i (hi : i < L.length), rows[pos + i]'(by have := le; omega) = L[i]'hi

private theorem matchesAt_nil {α : Type*} (rows : List α) (pos : ℕ) (h : pos ≤ rows.length) :
    MatchesAt rows pos [] :=
  ⟨by simpa using h, fun _ hi => by simp at hi⟩

private theorem matchesAt_append {α : Type*} {rows : List α} {pos : ℕ} {L1 L2 : List α}
    (h1 : MatchesAt rows pos L1) (h2 : MatchesAt rows (pos + L1.length) L2) :
    MatchesAt rows pos (L1 ++ L2) := by
  refine ⟨by rw [List.length_append]; have := h2.le; omega, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hlt : i < L1.length
  · rw [List.getElem_append_left hlt]
    exact h1.at_eq i hlt
  · rw [List.getElem_append_right (by omega)]
    have h := h2.at_eq (i - L1.length) (by omega)
    have hidx : pos + L1.length + (i - L1.length) = pos + i := by omega
    simpa [hidx] using h

private theorem matchesAt_singleton_set {α : Type*} {rows : List α} {pos : ℕ} {v : α}
    (hpos : pos < rows.length) :
    MatchesAt (rows.set pos v) pos [v] := by
  refine ⟨by simp; omega, fun i hi => ?_⟩
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  simp [List.getElem_set_self]

/-- Helper: `Countdown.run` splits across `n + 1` steps when `flag` is `0`. -/
private theorem countdown_run_step {A : Type} (flag : A → ℕ) (step : A → A)
    (n : ℕ) (s : A) (hf : flag s = 0) :
    Countdown.run flag step (n + 1) s = Countdown.run flag step n (step s) := by
  rw [Countdown.run, if_pos hf]

/-- Phase 1: emits `kB - t` input gates `[t .. kB - 1]` and enters phase 2. -/
private theorem emit_phase1 (K r p U B base kB rowIdx totalAcc curSz linAcc e pAcc pCur wPos : ℕ)
    (stream counts : List ℕ) (dir : List (ℕ × ℕ × ℕ)) :
    ∀ (steps t : ℕ) (ht : t + steps = kB) (hsteps : 1 ≤ steps) (rem : ℕ) (hrem : steps ≤ rem)
      (rows : List Rational.RatRow) (hrows : base + kB ≤ rows.length),
      ∃ (rows' : List Rational.RatRow) (hlen : rows'.length = rows.length),
        (∀ idx (hidx : idx < base + t), rows'[idx]'(by omega) = rows[idx]'(by omega)) ∧
        MatchesAt rows' (base + t)
          ((List.range steps).map fun j => (0, t + j, 0, ((0, 0), 0))) ∧
        Countdown.run emitFlag emitStep rem
          (((rem, 1), (K, r, p, U), (B, base, base + t, kB), (t, rowIdx, totalAcc, curSz),
            (linAcc, e, pAcc, pCur, wPos)), (stream, counts, dir, rows)) =
        Countdown.run emitFlag emitStep (rem - steps)
          (((rem - steps, 2), (K, r, p, U), (B, base, base + kB, kB),
            (kB, rowIdx, totalAcc, curSz), (linAcc, e, pAcc, pCur, wPos)),
            (stream, counts, dir, rows')) := by
  intro steps
  induction steps with
  | zero => intro _ _ h0; omega
  | succ s ih =>
    intro t ht _ rem hrem rows hrows
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hfl : emitFlag (((rem' + 1, 1), (K, r, p, U), (B, base, base + t, kB),
        (t, rowIdx, totalAcc, curSz), (linAcc, e, pAcc, pCur, wPos)),
        (stream, counts, dir, rows)) = 0 := rfl
    rw [countdown_run_step _ _ _ _ hfl]
    set rows1 := rows.set (base + t) (0, t, 0, ((0, 0), 0))
    have hstep1 : emitStep (((rem' + 1, 1), (K, r, p, U), (B, base, base + t, kB),
        (t, rowIdx, totalAcc, curSz), (linAcc, e, pAcc, pCur, wPos)),
        (stream, counts, dir, rows)) =
        (((rem' + 1 - 1, if t + 1 < kB then 1 else 2), (K, r, p, U), (B, base, base + t + 1, kB),
          (t + 1, rowIdx, totalAcc, curSz), (linAcc, e, pAcc, pCur, wPos)),
          (stream, counts, dir, rows1)) := rfl
    rw [hstep1]
    have hlen1 : rows1.length = rows.length := List.length_set
    have hrem1 : rem' + 1 - 1 = rem' := by omega
    rw [hrem1]
    cases s with
    | zero =>
      have ht1 : t + 1 = kB := by omega
      have hsub : rem' + 1 - 1 = rem' := by omega
      simp only [ht1, Nat.lt_irrefl, ↓reduceIte, hsub]
      refine ⟨rows1, hlen1, fun idx hidx => by
          dsimp only [rows1]; rw [List.getElem_set_ne (by omega)],
        ?_, ?_⟩
      · simpa [List.range_one] using matchesAt_singleton_set (rows := rows) (pos := base + t)
          (v := (0, t, 0, ((0, 0), 0))) (by omega)
      · have hg : base + t + 1 = base + kB := by omega
        rw [hg]
    | succ s' =>
      have hlt : t + 1 < kB := by omega
      simp only [hlt, ↓reduceIte]
      have hg : base + t + 1 = base + (t + 1) := by omega
      rw [hg]
      obtain ⟨rows', hlen', hpre', hmat', hrun'⟩ :=
        ih (t + 1) (by omega) (by omega) rem' (by omega) rows1 (by omega)
      refine ⟨rows', hlen'.trans hlen1, fun idx hidx => ?_, ?_, ?_⟩
      · rw [hpre' idx (by omega)]
        dsimp only [rows1]; rw [List.getElem_set_ne (by omega)]
      · have hfirst : MatchesAt rows' (base + t) [(0, t, 0, ((0, 0), 0))] := by
          refine ⟨by simp only [List.length_cons, List.length_nil]; omega, fun i hi => ?_⟩
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [hpre' (base + t) (by omega)]
          simp [rows1]
        have hcat := matchesAt_append hfirst (by simpa [Nat.add_assoc] using hmat')
        have hrng : (List.range (s' + 1 + 1)).map (fun j => (0, t + j, 0, ((0, 0), 0))) =
            [(0, t, 0, ((0, 0), 0))] ++
            (List.range (s' + 1)).map (fun j => (0, t + 1 + j, 0, ((0, 0), 0))) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [List.singleton_append, Nat.add_zero]
          congr 1; apply List.map_congr_left; intro x _
          simp only [Function.comp]
          have : t + (x + 1) = t + 1 + x := by omega
          rw [this]
        simpa [hrng, Nat.add_assoc] using hcat
      · have hsub : rem' + 1 - (s' + 1 + 1) = rem' - (s' + 1) := by omega
        rw [hsub]; exact hrun'

/-- Clean tail-recursive characterization of `linCombRows` starting from `t` up to `t + steps`. -/
private def linCombRowsFrom (U : ℕ) (w : ℕ → ℕ) (t : ℕ) :
    ℕ → ℕ → ℕ → ℕ × ℕ × List Rational.RatRow
  | sz, acc, 0 => (sz, acc, [])
  | sz, acc, s + 1 =>
    let row0 : Rational.RatRow := (1, 0, 0, ((w t, 0), U))
    let row1 : Rational.RatRow := (3, sz, t, ((0, 0), 0))
    let row2 : Rational.RatRow := (2, acc, sz + 1, ((0, 0), 0))
    let res := linCombRowsFrom U w (t + 1) (sz + 3) (sz + 2) s
    (res.1, res.2.1, row0 :: row1 :: row2 :: res.2.2)

private theorem linCombRowsFrom_append (U : ℕ) (w : ℕ → ℕ) (t sz acc m : ℕ) :
    let r := linCombRowsFrom U w t sz acc m
    linCombRowsFrom U w t sz acc (m + 1) =
      (r.1 + 3, r.1 + 2,
        r.2.2 ++ [(1, 0, 0, ((w (t + m), 0), U)), (3, r.1, t + m, ((0, 0), 0)),
          (2, r.2.1, r.1 + 1, ((0, 0), 0))]) := by
  induction m generalizing t sz acc with
  | zero => simp [linCombRowsFrom]
  | succ m ih =>
    have h := ih (t + 1) (sz + 3) (sz + 2)
    dsimp only at h
    have hstep : linCombRowsFrom U w t sz acc (m + 1 + 1) =
        ((linCombRowsFrom U w (t + 1) (sz + 3) (sz + 2) (m + 1)).1,
         (linCombRowsFrom U w (t + 1) (sz + 3) (sz + 2) (m + 1)).2.1,
         (1, 0, 0, ((w t, 0), U)) :: (3, sz, t, ((0, 0), 0)) ::
           (2, acc, sz + 1, ((0, 0), 0)) ::
           (linCombRowsFrom U w (t + 1) (sz + 3) (sz + 2) (m + 1)).2.2) := rfl
    have hbase : linCombRowsFrom U w t sz acc (m + 1) =
        ((linCombRowsFrom U w (t + 1) (sz + 3) (sz + 2) m).1,
         (linCombRowsFrom U w (t + 1) (sz + 3) (sz + 2) m).2.1,
         (1, 0, 0, ((w t, 0), U)) :: (3, sz, t, ((0, 0), 0)) ::
           (2, acc, sz + 1, ((0, 0), 0)) ::
           (linCombRowsFrom U w (t + 1) (sz + 3) (sz + 2) m).2.2) := rfl
    rw [hstep, h, hbase]
    simp only [List.cons_append, show t + 1 + m = t + (m + 1) by omega]

private theorem linCombRowsFrom_zero_eq (U : ℕ) (w : ℕ → ℕ) (sz acc m : ℕ) :
    linCombRowsFrom U w 0 sz acc m = linCombRows U w sz acc m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [linCombRowsFrom_append, linCombRows, ih]
    simp

private theorem linCombRowsFrom_spec (U : ℕ) (w : ℕ → ℕ) (t sz acc s : ℕ) :
    (linCombRowsFrom U w t sz acc s).1 = sz + 3 * s ∧
    (linCombRowsFrom U w t sz acc s).2.2.length = 3 * s := by
  induction s generalizing t sz acc with
  | zero => simp [linCombRowsFrom]
  | succ s ih =>
    have h := ih (t + 1) (sz + 3) (sz + 2)
    simp only [linCombRowsFrom, List.length_cons]
    omega

/-- Phase 3 (exact): emits `(linCombRowsFrom U w t curSz linAcc steps).2.2` and enters phase 4. -/
private theorem emit_phase3_exact (K r p U B base kB rowIdx totalAcc : ℕ)
    (stream counts : List ℕ) (dir : List (ℕ × ℕ × ℕ)) (w : ℕ → ℕ) :
    ∀ (steps t curSz linAcc e pAcc pCur wPos : ℕ) (ht : t + steps = kB) (hsteps : 1 ≤ steps)
      (hw : ∀ j < steps, stream.getD (wPos + j) 0 = w (t + j))
      (rem : ℕ) (hrem : steps ≤ rem)
      (rows : List Rational.RatRow) (hrows : base + curSz + 3 * steps ≤ rows.length),
      let lr := linCombRowsFrom U w t curSz linAcc steps
      ∃ (rows' : List Rational.RatRow) (hlen : rows'.length = rows.length),
        (∀ idx (hidx : idx < base + curSz), rows'[idx]'(by omega) = rows[idx]'(by omega)) ∧
        MatchesAt rows' (base + curSz) lr.2.2 ∧
        Countdown.run emitFlag emitStep rem
          (((rem, 3), (K, r, p, U), (B, base, base + curSz, kB),
            (t, rowIdx, totalAcc, curSz),
            (linAcc, e, pAcc, pCur, wPos)), (stream, counts, dir, rows)) =
        Countdown.run emitFlag emitStep (rem - steps)
          (((rem - steps, 4), (K, r, p, U), (B, base, base + lr.1, kB),
            (kB, rowIdx, totalAcc, lr.1),
            (lr.2.1, p, kB + 1, lr.2.1, wPos + steps)), (stream, counts, dir, rows')) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ _ h0; omega
  | succ s ih =>
    intro t curSz linAcc e pAcc pCur wPos ht _ hw rem hrem rows hrows
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hfl : emitFlag (((rem' + 1, 3), (K, r, p, U), (B, base, base + curSz, kB),
        (t, rowIdx, totalAcc, curSz),
        (linAcc, e, pAcc, pCur, wPos)), (stream, counts, dir, rows)) = 0 := rfl
    rw [countdown_run_step _ _ _ _ hfl]
    have hw0 : stream.getD wPos 0 = w t := by simpa using hw 0 (by omega)
    set r0 : Rational.RatRow := (1, 0, 0, ((w t, 0), U))
    set r1 : Rational.RatRow := (3, curSz, t, ((0, 0), 0))
    set r2 : Rational.RatRow := (2, linAcc, curSz + 1, ((0, 0), 0))
    set rows1 := ((rows.set (base + curSz) r0).set (base + curSz + 1) r1).set (base + curSz + 2) r2
    have hstep3 : emitStep (((rem' + 1, 3), (K, r, p, U), (B, base, base + curSz, kB),
        (t, rowIdx, totalAcc, curSz), (linAcc, e, pAcc, pCur, wPos)),
        (stream, counts, dir, rows)) =
        (((rem' + 1 - 1, if t + 1 < kB then 3 else 4), (K, r, p, U), (B, base, base + curSz + 3, kB),
          (t + 1, rowIdx, totalAcc, curSz + 3),
          (curSz + 2, p, kB + 1, curSz + 2, wPos + 1)),
          (stream, counts, dir, rows1)) := by
      unfold emitStep; dsimp only; rw [hw0]; rfl
    rw [hstep3]
    have hlen1 : rows1.length = rows.length := by simp [rows1]
    have hrem1 : rem' + 1 - 1 = rem' := by omega
    rw [hrem1]
    have hpre1 : ∀ idx (hidx : idx < base + curSz),
        rows1[idx]'(by omega) = rows[idx]'(by omega) := by
      intro idx hidx
      simp only [rows1]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega)]
    have hm3 : MatchesAt rows1 (base + curSz) [r0, r1, r2] := by
      refine ⟨by simp [hlen1]; omega, fun i hi => ?_⟩
      simp only [List.length_cons, List.length_nil] at hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · simp only [rows1, Nat.add_zero, List.getElem_cons_zero]
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self]
      · simp only [rows1, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      · simp only [rows1, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [List.getElem_set_self]
    cases s with
    | zero =>
      have ht1 : t + 1 = kB := by omega
      have hremS : rem'.succ - (0 + 1) = rem' := by omega
      simp only [ht1, Nat.lt_irrefl, ↓reduceIte, hremS, Nat.zero_add, linCombRowsFrom]
      refine ⟨rows1, hlen1, hpre1, hm3, ?_⟩
      have hg : base + curSz + 3 = base + (curSz + 3) := by omega
      rw [hg]
    | succ s' =>
      have hlt : t + 1 < kB := by omega
      simp only [hlt, ↓reduceIte]
      have hg : base + curSz + 3 = base + (curSz + 3) := by omega
      rw [hg]
      have hw' : ∀ j < s' + 1, stream.getD (wPos + 1 + j) 0 = w (t + 1 + j) := fun j hj => by
        have h := hw (j + 1) (by omega)
        have h1 : wPos + (j + 1) = wPos + 1 + j := by omega
        have h2 : t + (j + 1) = t + 1 + j := by omega
        rwa [h1, h2] at h
      obtain ⟨rows', hlen', hpre', hmat', hrun'⟩ :=
        ih (t + 1) (curSz + 3) (curSz + 2) p (kB + 1) (curSz + 2) (wPos + 1)
          (by omega) (by omega) hw' rem' (by omega) rows1 (by omega)
      refine ⟨rows', hlen'.trans hlen1, fun idx hidx => ?_, ?_, ?_⟩
      · rw [hpre' idx (by omega), hpre1 idx hidx]
      · have hfirst : MatchesAt rows' (base + curSz) [r0, r1, r2] := by
          refine ⟨by simp [hlen', hlen1]; omega, fun i hi => ?_⟩
          have hi3 : i < 3 := by simpa using hi
          rw [hpre' (base + curSz + i) (by omega)]
          exact hm3.at_eq i hi
        have hcat := matchesAt_append hfirst
          (by simpa [List.length_cons, List.length_nil, Nat.add_assoc] using hmat')
        simpa [linCombRowsFrom] using hcat
      · dsimp only [linCombRowsFrom]
        have hsub : rem' + 1 - (s' + 1 + 1) = rem' - (s' + 1) := by omega
        have hwp : wPos + (s' + 1 + 1) = wPos + 1 + (s' + 1) := by omega
        rw [hsub, hwp]
        exact hrun'

/-- Phase 4 (exact): starting at `e ≥ 1`, emits `powExpRows` plus the final row-add gate in
`Nat.log 2 e + 1` steps, then advances to the next row or next block (or phase 5). -/
private theorem emit_phase4_exact (K r p U B base kB rowIdx totalAcc : ℕ)
    (stream counts : List ℕ) (dir : List (ℕ × ℕ × ℕ)) (hB : B < K) (hrow : rowIdx < r)
    (hdirLen : dir.length = K) :
    ∀ (e : ℕ) (he : 1 ≤ e) (t curSz linAcc pAcc pCur wPos : ℕ)
      (rem : ℕ) (hrem : Nat.log 2 e + 1 ≤ rem)
      (rows : List Rational.RatRow) (hrows : base + curSz + powGateCount e + 1 ≤ rows.length),
      let pr := powExpRows curSz pAcc pCur e
      let addRow : Rational.RatRow := (2, totalAcc, pr.2.1, ((0, 0), 0))
      ∃ (rows' : List Rational.RatRow) (pCurF : ℕ) (hlen : rows'.length = rows.length),
        (∀ idx (hidx : idx < base + curSz), rows'[idx]'(by omega) = rows[idx]'(by omega)) ∧
        MatchesAt rows' (base + curSz) (pr.2.2 ++ [addRow]) ∧
        Countdown.run emitFlag emitStep rem
          (((rem, 4), (K, r, p, U), (B, base, base + curSz, kB),
            (t, rowIdx, totalAcc, curSz),
            (linAcc, e, pAcc, pCur, wPos)), (stream, counts, dir, rows)) =
        if rowIdx + 1 < r then
          Countdown.run emitFlag emitStep (rem - (Nat.log 2 e + 1))
            (((rem - (Nat.log 2 e + 1), if 0 < kB then 3 else 4),
              (K, r, p, U), (B, base, base + (pr.1 + 1), kB),
              (0, rowIdx + 1, pr.1, pr.1 + 1),
              (kB, p, kB + 1, kB, wPos + 1)), (stream, counts, dir, rows'))
        else
          Countdown.run emitFlag emitStep (rem - (Nat.log 2 e + 1))
            (((rem - (Nat.log 2 e + 1), if B + 1 < K then 0 else 5),
              (K, r, p, U), (B + 1, base + (pr.1 + 1), base + (pr.1 + 1), kB),
              (0, rowIdx + 1, pr.1, pr.1 + 1),
              (linAcc, 0, pr.2.1, pCurF, wPos)),
              (stream, counts, dir.set B (base, pr.1 + 1, pr.1), rows')) := by
  intro e
  induction e using Nat.strongRecOn with
  | ind n ih =>
    intro he t curSz linAcc pAcc pCur wPos rem hrem rows hrows
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
      have hfl : emitFlag (((rem' + 1, 4), (K, r, p, U), (B, base, base + curSz, kB),
          (t, rowIdx, totalAcc, curSz),
          (linAcc, m + 1, pAcc, pCur, wPos)), (stream, counts, dir, rows)) = 0 := rfl
      rw [countdown_run_step _ _ _ _ hfl]
      have hstep4 : emitStep (((rem' + 1, 4), (K, r, p, U), (B, base, base + curSz, kB),
          (t, rowIdx, totalAcc, curSz), (linAcc, m + 1, pAcc, pCur, wPos)),
          (stream, counts, dir, rows)) =
          let half := (m + 1) / 2
          let isOdd := (m + 1) - 2 * half
          let rows1 := if isOdd = 1 then rows.set (base + curSz) (3, pAcc, pCur, ((0, 0), 0)) else rows
          let pAcc1 := if isOdd = 1 then curSz else pAcc
          let curSz1 := if isOdd = 1 then curSz + 1 else curSz
          let gPos1 := if isOdd = 1 then base + curSz + 1 else base + curSz
          if 0 < half then
            let rows2 := rows1.set gPos1 (3, pCur, pCur, ((0, 0), 0))
            (((rem' + 1 - 1, 4), (K, r, p, U), (B, base, gPos1 + 1, kB),
              (t, rowIdx, totalAcc, curSz1 + 1),
              (linAcc, half, pAcc1, curSz1, wPos)), (stream, counts, dir, rows2))
          else
            let rows2 := rows1.set gPos1 (2, totalAcc, pAcc1, ((0, 0), 0))
            let curSz2 := curSz1 + 1
            let gPos2 := gPos1 + 1
            if rowIdx + 1 < r then
              let ph' := if 0 < kB then 3 else 4
              (((rem' + 1 - 1, ph'), (K, r, p, U), (B, base, gPos2, kB),
                (0, rowIdx + 1, curSz1, curSz2),
                (kB, p, kB + 1, kB, wPos + 1)), (stream, counts, dir, rows2))
            else
              let dir' := dir.set B (base, curSz2, curSz2 - 1)
              let B' := B + 1
              let ph' := if B' < K then 0 else 5
              (((rem' + 1 - 1, ph'), (K, r, p, U), (B', gPos2, gPos2, kB),
                (0, rowIdx + 1, curSz1, curSz2),
                (linAcc, 0, pAcc1, pCur, wPos)), (stream, counts, dir', rows2)) := rfl
      rw [hstep4]; dsimp only
      have hrem1 : rem' + 1 - 1 = rem' := by omega
      rw [hrem1]
      have hmod : (m + 1) - 2 * ((m + 1) / 2) = 1 ↔ (m + 1) % 2 = 1 := by omega
      have hpg : powGateCount (m + 1) =
          (if (m + 1) % 2 = 1 then 1 else 0) + (if (m + 1) / 2 > 0 then 1 else 0) +
          powGateCount ((m + 1) / 2) := by
        rw [powGateCount]
      by_cases hhalf : 0 < (m + 1) / 2
      · -- Recursive step: half > 0
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
        have hlog : Nat.log 2 ((m + 1) / 2) + 1 = Nat.log 2 (m + 1) :=
          (Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ m + 1)).symm
        set isOdd := (m + 1) % 2 = 1
        set r1 : List Rational.RatRow := if isOdd then [(3, pAcc, pCur, ((0, 0), 0))] else []
        set pAcc1 := if isOdd then curSz else pAcc
        set curSz1 := if isOdd then curSz + 1 else curSz
        set r2 : Rational.RatRow := (3, pCur, pCur, ((0, 0), 0))
        set rows1 := if isOdd then rows.set (base + curSz) (3, pAcc, pCur, ((0, 0), 0)) else rows
        set rows2 := rows1.set (base + curSz1) r2
        have hlen1 : rows1.length = rows.length := by
          dsimp only [rows1]; split_ifs <;> simp
        have hlen2 : rows2.length = rows.length := by simp [rows2, hlen1]
        have hpre2 : ∀ idx (hidx : idx < base + curSz),
            rows2[idx]'(by omega) = rows[idx]'(by omega) := by
          intro idx hidx
          have hne2 : base + curSz1 ≠ idx := by dsimp only [curSz1]; split_ifs <;> omega
          dsimp only [rows2]
          rw [List.getElem_set_ne hne2]
          dsimp only [rows1]
          split_ifs
          · rw [List.getElem_set_ne (by omega)]
          · rfl
        have hmat12 : MatchesAt rows2 (base + curSz) (r1 ++ [r2]) := by
          by_cases hodd : isOdd
          · simp only [r1, curSz1, rows2, rows1, hodd, ↓reduceIte, List.cons_append,
              List.nil_append]
            refine ⟨by
              have hgt : (m + 1) / 2 > 0 := hhalf
              have hodd' : (m + 1) % 2 = 1 := hodd
              simp only [hgt, hodd', ↓reduceIte] at hpg
              simp only [List.length_set, List.length_cons, List.length_nil]; omega,
              fun i hi => ?_⟩
            simp only [List.length_cons, List.length_nil] at hi
            have hc : i = 0 ∨ i = 1 := by omega
            rcases hc with rfl | rfl
            · simp only [Nat.add_zero, List.getElem_cons_zero]
              rw [List.getElem_set_ne (by omega), List.getElem_set_self]
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
              simp only [show base + curSz + 1 = base + (curSz + 1) by omega, List.getElem_set_self]
          · simp only [r1, curSz1, rows2, rows1, hodd, ↓reduceIte, List.nil_append]
            exact matchesAt_singleton_set (by omega)
        have hlen12 : (r1 ++ [r2]).length = curSz1 + 1 - curSz := by
          dsimp only [r1, curSz1]; split_ifs <;> simp <;> omega
        have hrows_rec : base + (curSz1 + 1) + powGateCount ((m + 1) / 2) + 1 ≤ rows2.length := by
          rw [hlen2]
          dsimp only [curSz1] at hpg ⊢
          have hgt : (m + 1) / 2 > 0 := hhalf
          simp only [hgt, ↓reduceIte] at hpg
          by_cases hodd : isOdd
          · have hodd' : (m + 1) % 2 = 1 := hodd
            simp only [hodd, hodd', ↓reduceIte] at hpg ⊢; omega
          · have hodd' : ¬ ((m + 1) % 2 = 1) := hodd
            simp only [hodd, hodd', ↓reduceIte] at hpg ⊢; omega
        have hrec := ih ((m + 1) / 2) hlt hhalf t (curSz1 + 1) linAcc pAcc1 curSz1 wPos
          rem' (by omega) rows2 hrows_rec
        obtain ⟨rows', pCurF, hlen', hpre', hmat', hrun'⟩ := hrec
        -- Match the step output with the recursive call
        have hcond : (if (m + 1) - 2 * ((m + 1) / 2) = 1 then base + curSz + 1 else base + curSz) + 1 =
            base + (curSz1 + 1) := by
          dsimp only [curSz1, isOdd]; split_ifs <;> omega
        have hstep_eq :
            (if (m + 1) - 2 * ((m + 1) / 2) = 1 then
              rows.set (base + curSz) (3, pAcc, pCur, ((0, 0), 0))
            else rows).set
              (if (m + 1) - 2 * ((m + 1) / 2) = 1 then base + curSz + 1 else base + curSz)
              r2 = rows2 := by
          dsimp only [rows2, rows1, curSz1, r2, isOdd]
          by_cases hodd : (m + 1) % 2 = 1
          · have h1 : (m + 1) - 2 * ((m + 1) / 2) = 1 := hmod.mpr hodd
            simp only [h1, hodd, ↓reduceIte, Nat.add_assoc]
          · have h1 : ¬ ((m + 1) - 2 * ((m + 1) / 2) = 1) := fun h => hodd (hmod.mp h)
            simp only [h1, hodd, ↓reduceIte]
        have hpAcc1_eq : (if (m + 1) - 2 * ((m + 1) / 2) = 1 then curSz else pAcc) = pAcc1 := by
          dsimp only [pAcc1, isOdd]; by_cases hodd : (m + 1) % 2 = 1
          · simp [hmod.mpr hodd, hodd]
          · simp [show ¬ ((m + 1) - 2 * ((m + 1) / 2) = 1) from fun h => hodd (hmod.mp h), hodd]
        have hcurSz1_eq : (if (m + 1) - 2 * ((m + 1) / 2) = 1 then curSz + 1 else curSz) = curSz1 := by
          dsimp only [curSz1, isOdd]; by_cases hodd : (m + 1) % 2 = 1
          · simp [hmod.mpr hodd, hodd]
          · simp [show ¬ ((m + 1) - 2 * ((m + 1) / 2) = 1) from fun h => hodd (hmod.mp h), hodd]
        simp only [hhalf, ↓reduceIte, hcond, hstep_eq, hpAcc1_eq, hcurSz1_eq]
        rw [powExpRows]
        simp only [hhalf, ↓reduceIte]
        refine ⟨rows', pCurF, hlen'.trans hlen2, fun idx hidx => ?_, ?_, ?_⟩
        · rw [hpre' idx (by dsimp only [curSz1]; split_ifs <;> omega), hpre2 idx hidx]
        · have hfirst : MatchesAt rows' (base + curSz) (r1 ++ [r2]) := by
            refine ⟨by omega, fun i hi => ?_⟩
            have hi' : base + curSz + i < base + (curSz1 + 1) := by
              rw [hlen12] at hi; dsimp only [curSz1] at hi ⊢; split_ifs at hi ⊢ <;> omega
            rw [hpre' (base + curSz + i) hi']
            exact hmat12.at_eq i hi
          have hpos2 : base + curSz + (r1 ++ [r2]).length = base + (curSz1 + 1) := by
            rw [hlen12]; dsimp only [curSz1]; split_ifs <;> omega
          have hcat := matchesAt_append hfirst (by rwa [hpos2])
          simpa [r1, r2, pAcc1, curSz1, isOdd, List.append_assoc] using hcat
        · have hsub : rem' + 1 - (Nat.log 2 (m + 1) + 1) = rem' - (Nat.log 2 ((m + 1) / 2) + 1) := by
            omega
          have hsub2 : rem' - (Nat.log 2 (m + 1) - 1 + 1) = rem' - (Nat.log 2 ((m + 1) / 2) + 1) := by
            omega
          rw [hsub]
          simpa [pAcc1, curSz1, isOdd, hsub2] using hrun'
      · -- Base step: half = 0, so m + 1 = 1 (hence isOdd = 1 and Nat.log 2 1 = 0)
        have hm0 : m = 0 := by omega
        subst hm0
        simp only [show ¬ (0 < (0 + 1) / 2) by decide, ↓reduceIte,
          show (0 + 1) - 2 * ((0 + 1) / 2) = 1 by decide,
          show Nat.log 2 (0 + 1) = 0 by decide, Nat.zero_add, Nat.add_sub_cancel]
        set rows1 := rows.set (base + curSz) (3, pAcc, pCur, ((0, 0), 0))
        set rows2 := rows1.set (base + curSz + 1) (2, totalAcc, curSz, ((0, 0), 0))
        have hlen2 : rows2.length = rows.length := by simp [rows2, rows1]
        have hpg1 : powGateCount 1 = 1 := by simp [powGateCount]
        have hpre2 : ∀ idx (hidx : idx < base + curSz),
            rows2[idx]'(by omega) = rows[idx]'(by omega) := by
          intro idx hidx
          simp only [rows2, rows1]
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        have hpr1 : powExpRows curSz pAcc pCur 1 =
            (curSz + 1, curSz, [(3, pAcc, pCur, ((0, 0), 0))]) := by
          rw [powExpRows]
          simp [powExpRows]
        rw [hpr1]
        refine ⟨rows2, pCur, hlen2, hpre2, ?_, ?_⟩
        · refine ⟨by rw [hpg1] at hrows; simp [hlen2]; omega, fun i hi => ?_⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hi
          have hc : i = 0 ∨ i = 1 := by omega
          rcases hc with rfl | rfl
          · simp only [Nat.add_zero, List.cons_append, List.nil_append, List.getElem_cons_zero,
              rows2, rows1]
            rw [List.getElem_set_ne (by omega), List.getElem_set_self]
          · simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
              List.getElem_cons_zero, rows2, rows1]
            rw [List.getElem_set_self]
        · have hg2 : base + curSz + 1 + 1 = base + (curSz + 1 + 1) := by omega
          have hsub : curSz + 1 + 1 - 1 = curSz + 1 := by omega
          have hremS : rem'.succ - 1 = rem' := by omega
          dsimp only
          split_ifs <;> simp [hg2, hsub, hremS]

/-- Run the remaining `remRows = r - rowIdx` rows of block `B` and finish block `B`. -/
private theorem emit_rows_gen (K r p U B base kB : ℕ) (hB : B < K) (hr : 1 ≤ r) (hp : 1 ≤ p)
    (stream counts : List ℕ) (dir : List (ℕ × ℕ × ℕ)) (hdirLen : dir.length = K)
    (w : ℕ → ℕ → ℕ) (wPos0 : ℕ)
    (hw : ∀ i < r, ∀ t < kB, stream.getD (wPos0 + i * (1 + kB) + 1 + t) 0 = w i t) :
    ∀ (remRows rowIdx : ℕ) (hrr : rowIdx + remRows = r) (hpos : 1 ≤ remRows)
      (curSz totalAcc rem : ℕ)
      (hrem : remRows * (kB + Nat.log 2 p + 1) ≤ rem)
      (rows : List Rational.RatRow)
      (hrows : base + curSz + remRows * (3 * kB + powGateCount p + 1) ≤ rows.length)
      (prev : ℕ × ℕ × List Rational.RatRow)
      (_hprev : prev = powRowsList kB p U w (kB + 2) kB rowIdx)
      (_hcur : curSz = prev.1) (_htot : totalAcc = prev.2.1),
      let pr := powRowsList kB p U w (kB + 2) kB r
      ∃ (rows' : List Rational.RatRow) (tail : List Rational.RatRow) (linF pAccF pCurF : ℕ)
          (hlen : rows'.length = rows.length),
        (∀ idx (hidx : idx < base + curSz), rows'[idx]'(by omega) = rows[idx]'(by omega)) ∧
        pr.2.2 = prev.2.2 ++ tail ∧
        MatchesAt rows' (base + curSz) tail ∧
        Countdown.run emitFlag emitStep rem
          (((rem, if 0 < kB then 3 else 4), (K, r, p, U), (B, base, base + curSz, kB),
            (0, rowIdx, totalAcc, curSz),
            (kB, p, kB + 1, kB, wPos0 + rowIdx * (1 + kB) + 1)), (stream, counts, dir, rows)) =
        Countdown.run emitFlag emitStep (rem - remRows * (kB + Nat.log 2 p + 1))
          (((rem - remRows * (kB + Nat.log 2 p + 1), if B + 1 < K then 0 else 5),
            (K, r, p, U), (B + 1, base + pr.1, base + pr.1, kB),
            (0, r, pr.2.1, pr.1),
            (linF, 0, pAccF, pCurF, wPos0 + r * (1 + kB))),
            (stream, counts, dir.set B (base, pr.1, pr.1 - 1), rows')) := by
  intro remRows
  induction remRows with
  | zero => intro _ _ h0; omega
  | succ s ih =>
    intro rowIdx hrr _ curSz totalAcc rem hrem rows hrows prev hprev hcur htot
    have hrow_lt : rowIdx < r := by omega
    have hlr_spec := linCombRows_spec U (w rowIdx) curSz kB kB
    generalize hlr_eq : linCombRows U (w rowIdx) curSz kB kB = lr at hlr_spec ⊢
    obtain ⟨hlr1, hlr2⟩ := hlr_spec
    have hphase3 : ∃ (rows1 : List Rational.RatRow) (hlen1 : rows1.length = rows.length),
        (∀ idx (hidx : idx < base + curSz), rows1[idx]'(by omega) = rows[idx]'(by omega)) ∧
        MatchesAt rows1 (base + curSz) lr.2.2 ∧
        Countdown.run emitFlag emitStep rem
          (((rem, if 0 < kB then 3 else 4), (K, r, p, U), (B, base, base + curSz, kB),
            (0, rowIdx, totalAcc, curSz),
            (kB, p, kB + 1, kB, wPos0 + rowIdx * (1 + kB) + 1)), (stream, counts, dir, rows)) =
        Countdown.run emitFlag emitStep (rem - kB)
          (((rem - kB, 4), (K, r, p, U), (B, base, base + lr.1, kB),
            (kB, rowIdx, totalAcc, lr.1),
            (lr.2.1, p, kB + 1, lr.2.1, wPos0 + rowIdx * (1 + kB) + 1 + kB)),
            (stream, counts, dir, rows1)) := by
      by_cases hk : 0 < kB
      · simp only [hk, ↓reduceIte]
        have hrem_kB : kB ≤ rem := by
          have : kB ≤ (s + 1) * (kB + Nat.log 2 p + 1) := by nlinarith
          omega
        have hrows_kB : base + curSz + 3 * kB ≤ rows.length := by
          have : 3 * kB ≤ (s + 1) * (3 * kB + powGateCount p + 1) := by nlinarith
          omega
        have hlin := emit_phase3_exact K r p U B base kB rowIdx totalAcc stream counts dir
          (w rowIdx) kB 0 curSz kB p (kB + 1) kB (wPos0 + rowIdx * (1 + kB) + 1)
          (Nat.zero_add kB) hk (fun j hj => by simpa using hw rowIdx hrow_lt j hj)
          rem hrem_kB rows hrows_kB
        rw [linCombRowsFrom_zero_eq, hlr_eq] at hlin
        exact hlin
      · have hk0 : kB = 0 := by omega
        subst hk0
        have hlr1_0 : lr.1 = curSz := by omega
        have hlr2_0 : lr.2.1 = 0 := by rw [← hlr_eq]; rfl
        have hlr3_0 : lr.2.2 = [] := by rw [← hlr_eq]; rfl
        simp only [hlr1_0, hlr2_0, hlr3_0, Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
        exact ⟨rows, rfl, fun _ _ => rfl, matchesAt_nil rows (base + curSz) (by omega), rfl⟩
    obtain ⟨rows1, hlen1, hpre1, hmat1, hrun1⟩ := hphase3
    have hpr1_spec := powExpRows_spec lr.1 (kB + 1) lr.2.1 p
    generalize hpr1_eq : powExpRows lr.1 (kB + 1) lr.2.1 p = pr1 at hpr1_spec ⊢
    obtain ⟨hpr1_1, hpr1_2⟩ := hpr1_spec
    have hrem1 : Nat.log 2 p + 1 ≤ rem - kB := by
      have : kB + Nat.log 2 p + 1 ≤ (s + 1) * (kB + Nat.log 2 p + 1) := by nlinarith
      omega
    have hrows1 : base + lr.1 + powGateCount p + 1 ≤ rows1.length := by
      have : 3 * kB + powGateCount p + 1 ≤ (s + 1) * (3 * kB + powGateCount p + 1) := by nlinarith
      omega
    obtain ⟨rows2, pCurF2, hlen2, hpre2, hmat2, hrun2⟩ :=
      emit_phase4_exact K r p U B base kB rowIdx totalAcc stream counts dir hB hrow_lt hdirLen
        p hp kB lr.1 lr.2.1 (kB + 1) lr.2.1 (wPos0 + rowIdx * (1 + kB) + 1 + kB)
        (rem - kB) hrem1 rows1 hrows1
    rw [hpr1_eq] at hmat2 hrun2
    set addRow : Rational.RatRow := (2, totalAcc, pr1.2.1, ((0, 0), 0))
    have hnextPrev : powRowsList kB p U w (kB + 2) kB (rowIdx + 1) =
        (pr1.1 + 1, pr1.1, prev.2.2 ++ lr.2.2 ++ pr1.2.2 ++ [addRow]) := by
      simp only [powRowsList, ← hprev, ← hcur, ← htot, hlr_eq, hpr1_eq, addRow]
    have hmatRow : MatchesAt rows2 (base + curSz) (lr.2.2 ++ (pr1.2.2 ++ [addRow])) := by
      have h1' : MatchesAt rows2 (base + curSz) lr.2.2 := by
        refine ⟨by omega, fun i hi => ?_⟩
        rw [hpre2 (base + curSz + i) (by omega)]
        exact hmat1.at_eq i hi
      have hpos1 : base + curSz + lr.2.2.length = base + lr.1 := by omega
      exact matchesAt_append h1' (by rwa [hpos1])
    cases s with
    | zero =>
      have hrr' : rowIdx + 1 = r := by omega
      have hnotlt : ¬ (rowIdx + 1 < r) := by omega
      rw [hrun1, hrun2, if_neg hnotlt]
      have hprEq : powRowsList kB p U w (kB + 2) kB r =
          (pr1.1 + 1, pr1.1, prev.2.2 ++ lr.2.2 ++ pr1.2.2 ++ [addRow]) := by
        rw [← hrr']; exact hnextPrev
      have hwp : wPos0 + rowIdx * (1 + kB) + 1 + kB = wPos0 + r * (1 + kB) := by
        rw [← hrr', Nat.succ_mul]; omega
      have hrem_eq : rem - kB - (Nat.log 2 p + 1) = rem - 1 * (kB + Nat.log 2 p + 1) := by omega
      refine ⟨rows2, lr.2.2 ++ (pr1.2.2 ++ [addRow]), lr.2.1, pr1.2.1, pCurF2,
        hlen2.trans hlen1,
        fun idx hidx => (hpre2 idx (by omega)).trans (hpre1 idx hidx),
        by rw [hprEq]; simp [List.append_assoc],
        hmatRow, ?_⟩
      rw [hprEq, hwp, hrem_eq, show pr1.1 + 1 - 1 = pr1.1 by omega, hrr']
    | succ s' =>
      have hlt_r : rowIdx + 1 < r := by omega
      rw [hrun1, hrun2, if_pos hlt_r]
      have hwp : wPos0 + rowIdx * (1 + kB) + 1 + kB + 1 = wPos0 + (rowIdx + 1) * (1 + kB) + 1 := by
        rw [Nat.succ_mul]; omega
      rw [hwp]
      have hrem_rec : (s' + 1) * (kB + Nat.log 2 p + 1) ≤ rem - kB - (Nat.log 2 p + 1) := by
        rw [Nat.succ_mul] at hrem; omega
      have hrows_rec : base + (pr1.1 + 1) + (s' + 1) * (3 * kB + powGateCount p + 1) ≤
          rows2.length := by
        rw [Nat.succ_mul] at hrows; omega
      obtain ⟨rows3, tail3, linF, pAccF, pCurF, hlen3, hpre3, hpr3, hmat3, hrun3⟩ :=
        ih (rowIdx + 1) (by omega) (by omega) (pr1.1 + 1) pr1.1
          (rem - kB - (Nat.log 2 p + 1)) hrem_rec rows2 hrows_rec
          (powRowsList kB p U w (kB + 2) kB (rowIdx + 1)) rfl
          (by rw [hnextPrev]) (by rw [hnextPrev])
      have hrem_eq : rem - kB - (Nat.log 2 p + 1) - (s' + 1) * (kB + Nat.log 2 p + 1) =
          rem - (s' + 2) * (kB + Nat.log 2 p + 1) := by
        have hmul : (s' + 2) * (kB + Nat.log 2 p + 1) =
            (s' + 1) * (kB + Nat.log 2 p + 1) + (kB + Nat.log 2 p + 1) := by
          rw [show s' + 2 = (s' + 1) + 1 by omega, Nat.succ_mul]
        omega
      refine ⟨rows3, (lr.2.2 ++ (pr1.2.2 ++ [addRow])) ++ tail3, linF, pAccF, pCurF,
        hlen3.trans (hlen2.trans hlen1),
        fun idx hidx => (hpre3 idx (by omega)).trans ((hpre2 idx (by omega)).trans (hpre1 idx hidx)),
        by rw [hpr3, hnextPrev]; simp [List.append_assoc],
        ?_, ?_⟩
      · have hfirst : MatchesAt rows3 (base + curSz) (lr.2.2 ++ (pr1.2.2 ++ [addRow])) := by
          refine ⟨by simp [List.length_append, hlen3, hlen2, hlen1]; omega, fun i hi => ?_⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hi
          rw [hpre3 (base + curSz + i) (by omega)]
          exact hmatRow.at_eq i (by simpa [List.length_append] using hi)
        have hpos2 : base + curSz + (lr.2.2 ++ (pr1.2.2 ++ [addRow])).length =
            base + (pr1.1 + 1) := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        exact matchesAt_append hfirst (by rwa [hpos2])
      · rw [hrun3, hrem_eq]

/-- Execute one full block `B` from `phase = 0` to block `B + 1` (or phase 5). -/
private theorem emit_one_block (K r p U B base kB kB0 : ℕ) (hB : B < K) (hr : 1 ≤ r) (hp : 1 ≤ p)
    (stream counts : List ℕ) (hcntB : counts.getD B 0 = kB)
    (dir : List (ℕ × ℕ × ℕ)) (hdirLen : dir.length = K)
    (w : ℕ → ℕ → ℕ) (wPos0 : ℕ)
    (hw : ∀ i < r, ∀ t < kB, stream.getD (wPos0 + 1 + i * (1 + kB) + 1 + t) 0 = w i t)
    (t0 rowIdx0 totalAcc0 curSz0 linAcc0 e0 pAcc0 pCur0 : ℕ)
    (rem : ℕ) (hrem : 2 + kB + r * (kB + Nat.log 2 p + 1) ≤ rem)
    (rows : List Rational.RatRow) (hrows : base + powBlockSize kB r p ≤ rows.length) :
    ∃ (rows' : List Rational.RatRow) (linF pAccF pCurF : ℕ) (hlen : rows'.length = rows.length),
      (∀ idx (hidx : idx < base), rows'[idx]'(by omega) = rows[idx]'(by omega)) ∧
      MatchesAt rows' base (powBlockRows kB r p U w) ∧
      Countdown.run emitFlag emitStep rem
        (((rem, 0), (K, r, p, U), (B, base, base, kB0),
          (t0, rowIdx0, totalAcc0, curSz0),
          (linAcc0, e0, pAcc0, pCur0, wPos0)), (stream, counts, dir, rows)) =
      Countdown.run emitFlag emitStep (rem - (2 + kB + r * (kB + Nat.log 2 p + 1)))
        (((rem - (2 + kB + r * (kB + Nat.log 2 p + 1)), if B + 1 < K then 0 else 5),
          (K, r, p, U), (B + 1, base + powBlockSize kB r p, base + powBlockSize kB r p, kB),
          (0, r, (powRowsList kB p U w (kB + 2) kB r).2.1, powBlockSize kB r p),
          (linF, 0, pAccF, pCurF, wPos0 + (1 + r * (1 + kB)))),
          (stream, counts, dir.set B (base, powBlockSize kB r p, powBlockSize kB r p - 1), rows')) := by
  -- Step 0: phase 0
  obtain ⟨rem1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
  have hfl0 : emitFlag (((rem1 + 1, 0), (K, r, p, U), (B, base, base, kB0),
      (t0, rowIdx0, totalAcc0, curSz0),
      (linAcc0, e0, pAcc0, pCur0, wPos0)), (stream, counts, dir, rows)) = 0 := rfl
  rw [countdown_run_step _ _ _ _ hfl0]
  have hstep0 : emitStep (((rem1 + 1, 0), (K, r, p, U), (B, base, base, kB0),
      (t0, rowIdx0, totalAcc0, curSz0),
      (linAcc0, e0, pAcc0, pCur0, wPos0)), (stream, counts, dir, rows)) =
      (((rem1 + 1 - 1, if 0 < counts.getD B 0 then 1 else 2), (K, r, p, U),
        (B, base, base, counts.getD B 0), (0, rowIdx0, totalAcc0, curSz0),
        (linAcc0, e0, pAcc0, pCur0, wPos0 + 1)), (stream, counts, dir, rows)) := rfl
  rw [hstep0, hcntB, show rem1 + 1 - 1 = rem1 by omega]
  -- Step 1: phase 1 (kB steps, or 0 if kB = 0)
  have hphase1 : ∃ (rows1 : List Rational.RatRow) (hlen1 : rows1.length = rows.length),
      (∀ idx (hidx : idx < base), rows1[idx]'(by omega) = rows[idx]'(by omega)) ∧
      MatchesAt rows1 base ((List.range kB).map fun j => (0, j, 0, ((0, 0), 0))) ∧
      Countdown.run emitFlag emitStep rem1
        (((rem1, if 0 < kB then 1 else 2), (K, r, p, U), (B, base, base, kB),
          (0, rowIdx0, totalAcc0, curSz0),
          (linAcc0, e0, pAcc0, pCur0, wPos0 + 1)), (stream, counts, dir, rows)) =
      Countdown.run emitFlag emitStep (rem1 - kB)
        (((rem1 - kB, 2), (K, r, p, U), (B, base, base + kB, kB),
          (kB, rowIdx0, totalAcc0, curSz0),
          (linAcc0, e0, pAcc0, pCur0, wPos0 + 1)), (stream, counts, dir, rows1)) := by
    by_cases hk : 0 < kB
    · simp only [hk, ↓reduceIte]
      have h1 := emit_phase1 K r p U B base kB rowIdx0 totalAcc0 curSz0 linAcc0 e0 pAcc0 pCur0
        (wPos0 + 1) stream counts dir kB 0 (Nat.zero_add kB) hk rem1 (by omega) rows
        (by unfold powBlockSize at hrows; omega)
      simpa [Nat.add_zero, Nat.zero_add] using h1
    · have hk0 : kB = 0 := by omega
      subst hk0
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
      exact ⟨rows, rfl, fun _ _ => rfl, matchesAt_nil rows base (by omega), rfl⟩
  obtain ⟨rows1, hlen1, hpre1, hmat1, hrun1⟩ := hphase1
  rw [hrun1]
  -- Step 2: phase 2 (emit constants 0 and 1)
  obtain ⟨rem2, hrem2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem1 - kB ≠ 0)
  rw [hrem2]
  have hfl2 : emitFlag (((rem2 + 1, 2), (K, r, p, U), (B, base, base + kB, kB),
      (kB, rowIdx0, totalAcc0, curSz0),
      (linAcc0, e0, pAcc0, pCur0, wPos0 + 1)), (stream, counts, dir, rows1)) = 0 := rfl
  rw [countdown_run_step _ _ _ _ hfl2]
  set rows2 := (rows1.set (base + kB) (1, 0, 0, ((0, 0), 1))).set
    (base + kB + 1) (1, 0, 0, ((1, 0), 1))
  have hstep2 : emitStep (((rem2 + 1, 2), (K, r, p, U), (B, base, base + kB, kB),
      (kB, rowIdx0, totalAcc0, curSz0),
      (linAcc0, e0, pAcc0, pCur0, wPos0 + 1)), (stream, counts, dir, rows1)) =
      (((rem2 + 1 - 1, if 0 < kB then 3 else 4), (K, r, p, U), (B, base, base + kB + 2, kB),
        (0, 0, kB, kB + 2),
        (kB, p, kB + 1, kB, wPos0 + 1 + 1)), (stream, counts, dir, rows2)) := rfl
  rw [hstep2, show rem2 + 1 - 1 = rem2 by omega]
  have hlen2 : rows2.length = rows.length := by simp [rows2, hlen1]
  have hpre2 : ∀ idx (hidx : idx < base + kB),
      rows2[idx]'(by unfold powBlockSize at hrows; omega) =
      rows1[idx]'(by unfold powBlockSize at hrows; omega) := by
    intro idx hidx
    simp only [rows2]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have hmatC : MatchesAt rows2 (base + kB) [(1, 0, 0, ((0, 0), 1)), (1, 0, 0, ((1, 0), 1))] := by
    refine ⟨by simp [hlen2]; unfold powBlockSize at hrows; omega, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with rfl | rfl
    · simp only [Nat.add_zero, List.getElem_cons_zero, rows2]
      rw [List.getElem_set_ne (by omega), List.getElem_set_self]
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, rows2]
      rw [List.getElem_set_self]
  -- Step 3: all r rows
  have hrows_spec := powRowsList_spec kB p U w (kB + 2) kB r
  have hpr1_eq : (powRowsList kB p U w (kB + 2) kB r).1 = powBlockSize kB r p := by
    rw [hrows_spec.1]; rfl
  have hrem_rows : r * (kB + Nat.log 2 p + 1) ≤ rem2 := by omega
  have hrows_rows : base + (kB + 2) + r * (3 * kB + powGateCount p + 1) ≤ rows2.length := by
    rw [hlen2]; unfold powBlockSize at hrows; omega
  obtain ⟨rows3, tail3, linF, pAccF, pCurF, hlen3, hpre3, hpr3, hmat3, hrun3⟩ :=
    emit_rows_gen K r p U B base kB hB hr hp stream counts dir hdirLen w (wPos0 + 1) hw
      r 0 (Nat.zero_add r) hr (kB + 2) kB rem2 hrem_rows rows2 hrows_rows
      (powRowsList kB p U w (kB + 2) kB 0) rfl rfl rfl
  have hg2 : base + kB + 2 = base + (kB + 2) := by omega
  have hwp0 : wPos0 + 1 + 1 = wPos0 + 1 + 0 * (1 + kB) + 1 := by omega
  rw [hg2, hwp0, hrun3]
  have hrem_fin : rem2 - r * (kB + Nat.log 2 p + 1) =
      rem1 + 1 - (2 + kB + r * (kB + Nat.log 2 p + 1)) := by omega
  have hwp_fin : wPos0 + 1 + r * (1 + kB) = wPos0 + (1 + r * (1 + kB)) := by omega
  refine ⟨rows3, linF, pAccF, pCurF, hlen3.trans hlen2,
    fun idx hidx => (hpre3 idx (by omega)).trans ((hpre2 idx (by omega)).trans (hpre1 idx hidx)),
    ?_, ?_⟩
  · -- Stitch `inputs ++ [0, 1] ++ tail3 = powBlockRows`
    have hmat_in : MatchesAt rows3 base ((List.range kB).map fun j => (0, j, 0, ((0, 0), 0))) := by
      refine ⟨by simp [hlen3, hlen2]; unfold powBlockSize at hrows; omega, fun i hi => ?_⟩
      have hi' : i < kB := by simpa using hi
      rw [hpre3 (base + i) (by omega), hpre2 (base + i) (by omega)]
      exact hmat1.2 i hi
    have hmat_c' : MatchesAt rows3 (base + kB)
        [(1, 0, 0, ((0, 0), 1)), (1, 0, 0, ((1, 0), 1))] := by
      refine ⟨by simp [hlen3, hlen2]; unfold powBlockSize at hrows; omega, fun i hi => ?_⟩
      have hi' : i < 2 := by simpa using hi
      rw [hpre3 (base + kB + i) (by omega)]
      exact hmatC.at_eq i hi
    have h12 := matchesAt_append hmat_in
      (by simpa [List.length_map, List.length_range] using hmat_c')
    have h123 := matchesAt_append h12 (by
      have hlen12 : ((List.range kB).map (fun j => (0, j, 0, ((0, 0), 0))) ++
          [(1, 0, 0, ((0, 0), 1)), (1, 0, 0, ((1, 0), 1))]).length = kB + 2 := by simp
      rw [hlen12]; exact hmat3)
    have htail_eq : tail3 = (powRowsList kB p U w (kB + 2) kB r).2.2 := by
      simpa [powRowsList] using hpr3.symm
    simpa [powBlockRows, htail_eq] using h123
  · rw [hpr1_eq, hrem_fin, hwp_fin]

/-- Canonical weight function for block `B` of `PowData`. -/
def powWeightFn (d : PowData) (B : Fin d.K) (i t : ℕ) : ℕ :=
  if hi : i < d.r then
    if ht : t < (members d.block B).card then d.weight B ⟨i, hi⟩ ⟨t, ht⟩ else 0
  else 0

/-- Starting gate offset of block `B` inside the flattened `rows` list of `PowData`. -/
def powGateOff (d : PowData) (B : ℕ) : ℕ :=
  ∑ j : Fin (min B d.K), powBlockSize (members d.block ⟨j.val, by omega⟩).card d.r d.p

theorem powGateOff_succ (d : PowData) (B : ℕ) (hB : B < d.K) :
    powGateOff d (B + 1) =
      powGateOff d B + powBlockSize (members d.block ⟨B, hB⟩).card d.r d.p := by
  unfold powGateOff
  have hsum1 := sum_fin_congr (Nat.min_eq_left hB)
    (fun i hi => powBlockSize (members d.block ⟨i, by omega⟩).card d.r d.p)
    (fun i hi => powBlockSize (members d.block ⟨i, by omega⟩).card d.r d.p)
    (fun _ _ _ => rfl)
  have hsum2 := sum_fin_congr (Nat.min_eq_left (Nat.le_of_lt hB))
    (fun i hi => powBlockSize (members d.block ⟨i, by omega⟩).card d.r d.p)
    (fun i hi => powBlockSize (members d.block ⟨i, by omega⟩).card d.r d.p)
    (fun _ _ _ => rfl)
  rw [hsum1, hsum2, Fin.sum_univ_castSucc]
  rfl

/-- Canonical directory list for `PowData` (`r ≥ 1`). -/
def powDir (d : PowData) : List (ℕ × ℕ × ℕ) :=
  List.ofFn fun B : Fin d.K =>
    let sz := powBlockSize (members d.block B).card d.r d.p
    (powGateOff d B.val, sz, sz - 1)

/-- Canonical flattened gate-row list for `PowData` (`r ≥ 1`). -/
def powRows (d : PowData) : List Rational.RatRow :=
  (List.ofFn fun B : Fin d.K =>
    powBlockRows (members d.block B).card d.r d.p d.U (powWeightFn d B)).flatten

theorem powSumMembers (d : PowData) :
    (∑ B : Fin d.K, (members d.block B).card) = d.J := by
  have h : (∑ B : Fin d.K, (members d.block B).card) =
      (Finset.univ : Finset (Fin d.J)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext j; simp [members]
    · intro B1 _ B2 _ hne
      exact Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [members, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        exact hne (hj1.symm.trans hj2)
  simpa using h

theorem powTotalGates_eq (d : PowData) :
    powGateOff d d.K =
      d.J + 2 * d.K + d.r * (3 * d.J + d.K * (powGateCount d.p + 1)) := by
  unfold powGateOff
  have hmin := sum_fin_congr (Nat.min_self d.K)
    (fun i hi => powBlockSize (members d.block ⟨i, by omega⟩).card d.r d.p)
    (fun i hi => powBlockSize (members d.block ⟨i, hi⟩).card d.r d.p)
    (fun _ _ _ => rfl)
  rw [hmin]
  have hsum := powSumMembers d
  calc ∑ B : Fin d.K, powBlockSize (members d.block B).card d.r d.p
      = ∑ B : Fin d.K, ((members d.block B).card + 2 +
          (d.r * (3 * (members d.block B).card) + d.r * (powGateCount d.p + 1))) := by
        apply Finset.sum_congr rfl; intro B _; unfold powBlockSize; ring
    _ = (∑ B : Fin d.K, (members d.block B).card) + (∑ _B : Fin d.K, 2) +
          (d.r * (3 * ∑ B : Fin d.K, (members d.block B).card) +
            ∑ _B : Fin d.K, d.r * (powGateCount d.p + 1)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = d.J + 2 * d.K + d.r * (3 * d.J + d.K * (powGateCount d.p + 1)) := by
        rw [hsum, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, smul_eq_mul]
        ring

theorem powRows_length (d : PowData) : (powRows d).length = powGateOff d d.K := by
  unfold powRows powGateOff
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  have hmin := sum_fin_congr (Nat.min_self d.K)
    (fun i hi => powBlockSize (members d.block ⟨i, by omega⟩).card d.r d.p)
    (fun i hi => powBlockSize (members d.block ⟨i, hi⟩).card d.r d.p)
    (fun _ _ _ => rfl)
  rw [hmin]
  apply Finset.sum_congr rfl
  intro B _
  exact powBlockRows_length _ _ _ _ _

theorem powGateOff_mono (d : PowData) :
    ∀ n, n ≤ d.K → ∀ m, m ≤ n → powGateOff d m ≤ powGateOff d n := by
  intro n
  induction n with
  | zero => intro _ m hm; rw [Nat.le_zero.mp hm]
  | succ n ih' =>
    intro hn m hm
    by_cases hmn : m = n + 1
    · subst hmn; exact le_rfl
    · exact (ih' (by omega) m (by omega)).trans
        (by rw [powGateOff_succ d n (by omega)]; exact Nat.le_add_right _ _)

/-- Execute the remaining `remBlks = d.K - B` blocks of `d` to reach `phase = 5`. -/
private theorem emit_all_blocks (d : PowData) (hr : 1 ≤ d.r) (hp : 1 ≤ d.p)
    (counts : List ℕ) (hcnt : ∀ B : Fin d.K, counts.getD B.val 0 = (members d.block B).card) :
    ∀ (remBlks B : ℕ) (hBK : B + remBlks = d.K) (hpos : 1 ≤ remBlks)
      (kB0 t0 rowIdx0 totalAcc0 curSz0 linAcc0 e0 pAcc0 pCur0 rem : ℕ)
      (hrem : powGateOff d d.K - powGateOff d B ≤ rem)
      (dir : List (ℕ × ℕ × ℕ)) (hdirLen : dir.length = d.K)
      (hdirPre : ∀ j (hj : j < B), dir[j]'(by omega) = (powDir d)[j]'(by simp [powDir]; omega))
      (rows : List Rational.RatRow) (hrowsLen : rows.length = powGateOff d d.K)
      (hrowsPre : ∀ idx (hidx : idx < powGateOff d B),
        rows[idx]'(by have := powGateOff_mono d d.K le_rfl B (by omega); omega) =
          (powRows d)[idx]'(by
            rw [powRows_length]; have := powGateOff_mono d d.K le_rfl B (by omega); omega)),
      let fin := Countdown.run emitFlag emitStep rem
        (((rem, 0), (d.K, d.r, d.p, d.U), (B, powGateOff d B, powGateOff d B, kB0),
          (t0, rowIdx0, totalAcc0, curSz0),
          (linAcc0, e0, pAcc0, pCur0, powWeightOff d B)),
          (Formalgo.Code.encode (Value := ℕ) d.sections, counts, dir, rows))
      fin.2.2.2.1 = powDir d ∧ fin.2.2.2.2 = powRows d := by
  intro remBlks
  induction remBlks with
  | zero => intro _ _ h0; omega
  | succ s ih =>
    intro B hBK _ kB0 t0 rowIdx0 totalAcc0 curSz0 linAcc0 e0 pAcc0 pCur0 rem hrem
      dir hdirLen hdirPre rows hrowsLen hrowsPre
    have hB : B < d.K := by omega
    set kB := (members d.block ⟨B, hB⟩).card
    have hpg_ge : Nat.log 2 d.p + 1 ≤ powGateCount d.p := powGateCount_ge_log_succ d.p hp
    have hsteps_le : 2 + kB + d.r * (kB + Nat.log 2 d.p + 1) ≤ powBlockSize kB d.r d.p := by
      unfold powBlockSize
      have : d.r * (kB + Nat.log 2 d.p + 1) ≤ d.r * (3 * kB + powGateCount d.p + 1) :=
        Nat.mul_le_mul_left d.r (by omega)
      omega
    have hoff_succ : powGateOff d (B + 1) = powGateOff d B + powBlockSize kB d.r d.p :=
      powGateOff_succ d B hB
    have hoff_le_K : powGateOff d (B + 1) ≤ powGateOff d d.K :=
      powGateOff_mono d d.K le_rfl (B + 1) hB
    have hwB : ∀ i < d.r, ∀ t < kB,
        (Formalgo.Code.encode (Value := ℕ) d.sections).getD
          (powWeightOff d B + 1 + i * (1 + kB) + 1 + t) 0 = powWeightFn d ⟨B, hB⟩ i t := by
      intro i hi t ht
      have hget := powSections_weight_getD d ⟨B, hB⟩ ⟨i, hi⟩ ⟨t, ht⟩
      simpa [powWeightFn, kB, hi, ht] using hget
    obtain ⟨rows', linF, pAccF, pCurF, hlen', hpre', hmat', hrun'⟩ :=
      emit_one_block d.K d.r d.p d.U B (powGateOff d B) kB kB0 hB hr hp
        (Formalgo.Code.encode (Value := ℕ) d.sections) counts (hcnt ⟨B, hB⟩)
        dir hdirLen (powWeightFn d ⟨B, hB⟩) (powWeightOff d B) hwB
        t0 rowIdx0 totalAcc0 curSz0 linAcc0 e0 pAcc0 pCur0
        rem (by omega) rows (by omega)
    -- Show `rows'` matches `powRows d` on `[0 .. powGateOff d (B + 1) - 1]`
    have hpowRows_slice : MatchesAt (powRows d) (powGateOff d B)
        (powBlockRows kB d.r d.p d.U (powWeightFn d ⟨B, hB⟩)) := by
      set L := List.ofFn fun B' : Fin d.K =>
        powBlockRows (members d.block B').card d.r d.p d.U (powWeightFn d B')
      have htakeLen : (L.take B).flatten.length = powGateOff d B := by
        have hlenTake : ∀ n (hn : n ≤ d.K), (L.take n).flatten.length = powGateOff d n := by
          intro n
          induction n with
          | zero =>
            intro _
            unfold powGateOff
            exact (Finset.sum_eq_zero fun j _ => by
              have hj := j.isLt; simp at hj).symm
          | succ n ih' =>
            intro hn
            have hlt : n < L.length := by simp [L]; omega
            rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
              List.flatten_append, List.length_append, ih' (by omega), List.flatten_singleton]
            have hgetL : L[n]'hlt = powBlockRows (members d.block ⟨n, hn⟩).card d.r d.p d.U
                (powWeightFn d ⟨n, hn⟩) := by simp [L]
            rw [hgetL, powBlockRows_length, powGateOff_succ d n hn]
        exact hlenTake B (Nat.le_of_lt hB)
      have hBL : B < L.length := by simp [L]; exact hB
      have hsplit : L = L.take B ++ L[B]'hBL :: L.drop (B + 1) := by
        rw [← List.drop_eq_getElem_cons hBL, List.take_append_drop]
      have hElem : L[B]'hBL = powBlockRows kB d.r d.p d.U (powWeightFn d ⟨B, hB⟩) := by
        simp [L, kB]
      refine ⟨by rw [powRows_length, powBlockRows_length]; omega, fun i hi => ?_⟩
      have hprEq : powRows d = (L.take B).flatten ++
          (powBlockRows kB d.r d.p d.U (powWeightFn d ⟨B, hB⟩) ++ (L.drop (B + 1)).flatten) := by
        change L.flatten = _
        conv_lhs => rw [hsplit]
        rw [List.flatten_append, List.flatten_cons, hElem]
      have hge : (L.take B).flatten.length ≤ powGateOff d B + i := by omega
      have hi' : i < powBlockSize kB d.r d.p := by rwa [powBlockRows_length] at hi
      have hget : (powRows d)[powGateOff d B + i]'(by rw [powRows_length]; omega) =
          ((L.take B).flatten ++
            (powBlockRows kB d.r d.p d.U (powWeightFn d ⟨B, hB⟩) ++
              (L.drop (B + 1)).flatten))[powGateOff d B + i]'(by
                rw [← hprEq, powRows_length]; omega) := by
        simp only [hprEq]
      rw [hget, List.getElem_append_right hge]
      have hsub : powGateOff d B + i - (L.take B).flatten.length = i := by omega
      simp only [hsub, List.getElem_append_left hi]
    have hrowsPre' : ∀ idx (hidx : idx < powGateOff d (B + 1)),
        rows'[idx]'(by omega) = (powRows d)[idx]'(by rw [powRows_length]; omega) := by
      intro idx hidx
      by_cases hlt : idx < powGateOff d B
      · exact (hpre' idx hlt).trans (hrowsPre idx hlt)
      · have hj : idx - powGateOff d B <
            (powBlockRows kB d.r d.p d.U (powWeightFn d ⟨B, hB⟩)).length := by
          rw [powBlockRows_length]; omega
        have h1 := hmat'.at_eq (idx - powGateOff d B) hj
        have h2 := hpowRows_slice.at_eq (idx - powGateOff d B) hj
        have hadd : powGateOff d B + (idx - powGateOff d B) = idx := by omega
        simpa [hadd] using h1.trans h2.symm
    have hdirPre' : ∀ j (hj : j < B + 1),
        (dir.set B (powGateOff d B, powBlockSize kB d.r d.p, powBlockSize kB d.r d.p - 1))[j]'(by
          simp [hdirLen]; omega) = (powDir d)[j]'(by simp [powDir]; omega) := by
      intro j hj
      by_cases hjb : j = B
      · subst hjb
        simp [powDir, kB]
      · rw [List.getElem_set_ne (by omega)]
        exact hdirPre j (by omega)
    -- Advance to next block or finish!
    dsimp only
    rw [hrun', ← hoff_succ, ← powWeightOff_succ d B hB]
    cases s with
    | zero =>
      have hBK' : B + 1 = d.K := by omega
      have hnotlt : ¬ (B + 1 < d.K) := by omega
      simp only [hnotlt, ↓reduceIte]
      have hstop : ∀ n st, emitFlag st = 1 → Countdown.run emitFlag emitStep n st = st := by
        intro n st hf
        cases n with
        | zero => rfl
        | succ n' => rw [Countdown.run, if_neg (by omega)]
      rw [hstop _ _ rfl]
      constructor
      · apply List.ext_getElem
        · simp [hdirLen, powDir]
        · intro j hj1 hj2
          exact hdirPre' j (by simp [hdirLen] at hj1; omega)
      · apply List.ext_getElem
        · rw [hlen', hrowsLen, powRows_length]
        · intro idx h1 h2
          exact hrowsPre' idx (by rw [hlen', hrowsLen] at h1; rwa [hBK'])
    | succ s' =>
      have hlt_K : B + 1 < d.K := by omega
      simp only [hlt_K, ↓reduceIte]
      exact ih (B + 1) (by omega) (by omega) kB 0 d.r
        (powRowsList kB d.p d.U (powWeightFn d ⟨B, hB⟩) (kB + 2) kB d.r).2.1
        (powBlockSize kB d.r d.p) linF 0 pAccF pCurF
        (rem - (2 + kB + d.r * (kB + Nat.log 2 d.p + 1))) (by omega)
        (dir.set B (powGateOff d B, powBlockSize kB d.r d.p, powBlockSize kB d.r d.p - 1))
        (by simp [hdirLen]) hdirPre' rows' (hlen'.trans hrowsLen) hrowsPre'

/-! ## 7. Assembling `powEmitRegion` and `powFrontRegion` -/

private abbrev EmitInput :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)

private def zeroDirEntry (_ : ℕ) (_ : ℕ) : ℕ × ℕ × ℕ := (0, 0, 0)
private def zeroDirKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ × ℕ) := (z, (0, 0, 0))
private noncomputable def zeroDirKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, zeroDirEntry z.1 z.2)) :=
  (verified_action(zeroDirKeepFn)).congr (fun _ => rfl)
private noncomputable def zeroDirKeepTree : InvariantProgram zeroDirKeepRegion.plan.kernel :=
  .infer _
private noncomputable def zeroDirKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, zeroDirEntry z.1 z.2)) :=
  Classical.choice
    (zeroDirKeepRegion.code.outputBound (ht := zeroDirKeepRegion.growth)
      zeroDirKeepRegion.plan.correct)
private noncomputable def zeroDirPlan :
    Algorithm (fun K : ℕ => (K, (List.range K).map (zeroDirEntry K))) :=
  OwnedTabulate.plan zeroDirEntry zeroDirKeepRegion.plan (fun K => K)
private instance : Growth zeroDirPlan.cost := by
  letI := zeroDirKeepRegion.growth
  change Growth (fun K : ℕ =>
    K + 1 + OwnedTabulate.traverseWork zeroDirEntry zeroDirKeepRegion.plan (fun K => K) K)
  unfold OwnedTabulate.traverseWork
  infer_instance
private noncomputable def zeroDirTree : InvariantProgram zeroDirPlan.kernel :=
  OwnedTabulate.tree zeroDirEntry zeroDirKeepRegion.plan (fun K => K)
    zeroDirKeepRegion.code zeroDirKeepTree zeroDirKeepBound
private noncomputable def zeroDirRegion :
    VerifiedRegion (fun K : ℕ => (K, (List.range K).map (zeroDirEntry K))) :=
  VerifiedRegion.ofPlan zeroDirPlan (compile_invariant_region(zeroDirTree))

private theorem zeroDirRegion_cost (K : ℕ) : zeroDirRegion.plan.cost K = 6 * K + 4 :=
  ownedTabulate_action_cost (fun K : ℕ => K) zeroDirEntry zeroDirKeepRegion.plan (fun _ => rfl) K

private def zeroRowEntry (_ : ℕ) (_ : ℕ) : Rational.RatRow := (0, 0, 0, ((0, 0), 0))
private def zeroRowKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × Rational.RatRow := (z, (0, 0, 0, ((0, 0), 0)))
private noncomputable def zeroRowKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, zeroRowEntry z.1 z.2)) :=
  (verified_action(zeroRowKeepFn)).congr (fun _ => rfl)
private noncomputable def zeroRowKeepTree : InvariantProgram zeroRowKeepRegion.plan.kernel :=
  .infer _
private noncomputable def zeroRowKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, zeroRowEntry z.1 z.2)) :=
  Classical.choice
    (zeroRowKeepRegion.code.outputBound (ht := zeroRowKeepRegion.growth)
      zeroRowKeepRegion.plan.correct)
private noncomputable def zeroRowPlan :
    Algorithm (fun N : ℕ => (N, (List.range N).map (zeroRowEntry N))) :=
  OwnedTabulate.plan zeroRowEntry zeroRowKeepRegion.plan (fun N => N)
private instance : Growth zeroRowPlan.cost := by
  letI := zeroRowKeepRegion.growth
  change Growth (fun N : ℕ =>
    N + 1 + OwnedTabulate.traverseWork zeroRowEntry zeroRowKeepRegion.plan (fun N => N) N)
  unfold OwnedTabulate.traverseWork
  infer_instance
private noncomputable def zeroRowTree : InvariantProgram zeroRowPlan.kernel :=
  OwnedTabulate.tree zeroRowEntry zeroRowKeepRegion.plan (fun N => N)
    zeroRowKeepRegion.code zeroRowKeepTree zeroRowKeepBound
private noncomputable def zeroRowRegion :
    VerifiedRegion (fun N : ℕ => (N, (List.range N).map (zeroRowEntry N))) :=
  VerifiedRegion.ofPlan zeroRowPlan (compile_invariant_region(zeroRowTree))

private theorem zeroRowRegion_cost (N : ℕ) : zeroRowRegion.plan.cost N = 6 * N + 4 :=
  ownedTabulate_action_cost (fun N : ℕ => N) zeroRowEntry zeroRowKeepRegion.plan (fun _ => rfl) N

private def emitOpen (z : EmitInput) : EmitState :=
  let J := z.1.1
  let K := z.1.2.1
  let r := z.1.2.2.1
  let p := z.1.2.2.2.1
  let U := z.1.2.2.2.2.1
  let pGates := z.1.2.2.2.2.2.1
  let wBase := z.1.2.2.2.2.2.2
  let totalGates := J + 2 * K + r * (3 * J + K * (pGates + 1))
  let ph0 := if K = 0 then 5 else 0
  let rem0 := if K = 0 then 0 else totalGates
  (((rem0, ph0), (K, r, p, U), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0, wBase)),
    (z.2.1, z.2.2, (List.range K).map (zeroDirEntry K),
      (List.range totalGates).map (zeroRowEntry totalGates)))

private def emitPrepDir (z : EmitInput) : ℕ × EmitInput := (z.1.2.1, z)

private def emitPrepRows (z : (ℕ × List (ℕ × ℕ × ℕ)) × EmitInput) :
    ℕ × (List (ℕ × ℕ × ℕ) × EmitInput) :=
  let sc := z.2.1
  let totalGates := sc.1 + 2 * sc.2.1 + sc.2.2.1 * (3 * sc.1 + sc.2.1 * (sc.2.2.2.2.2.1 + 1))
  (totalGates, (z.1.2, z.2))

private def emitPackState (z : (ℕ × List Rational.RatRow) × (List (ℕ × ℕ × ℕ) × EmitInput)) :
    EmitState :=
  let sc := z.2.2.1
  let K := sc.2.1
  let r := sc.2.2.1
  let p := sc.2.2.2.1
  let U := sc.2.2.2.2.1
  let wBase := sc.2.2.2.2.2.2
  let totalGates := z.1.1
  let ph0 := if K = 0 then 5 else 0
  let rem0 := if K = 0 then 0 else totalGates
  (((rem0, ph0), (K, r, p, U), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0, wBase)),
    (z.2.2.2.1, z.2.2.2.2, z.2.1, z.1.2))

private noncomputable def emitOpenRegion : VerifiedRegion emitOpen :=
  let r1 := verified_action(emitPrepDir)
  let r2 := zeroDirRegion.first EmitInput
  let r3 := verified_action(emitPrepRows)
  let r4 := zeroRowRegion.first (List (ℕ × ℕ × ℕ) × EmitInput)
  let r5 := verified_action(emitPackState)
  ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).congr (fun _ => rfl)

private def emitClose (s : EmitState) : List (ℕ × ℕ × ℕ) × List Rational.RatRow :=
  (s.2.2.2.1, s.2.2.2.2)

/-- Compiled `O(totalGates + 1)` emitter returning `(dir, rows)`. -/
def powEmitCircuits (z : EmitInput) : List (ℕ × ℕ × ℕ) × List Rational.RatRow :=
  emitClose (Countdown.output emitRem emitFlag emitStep (emitOpen z))

noncomputable def powEmitRegion : VerifiedRegion powEmitCircuits :=
  ((emitOpenRegion.thenDo emitLoopRegion).thenDo (verified_action(emitClose))).congr (fun _ => rfl)

theorem powEmitCircuits_eq (d : PowData) (hr : 1 ≤ d.r) (hp : 1 ≤ d.p)
    (counts : List ℕ) (hcnt : ∀ B : Fin d.K, counts.getD B.val 0 = (members d.block B).card) :
    powEmitCircuits
      ((d.J, d.K, d.r, d.p, d.U, powGateCount d.p, netEnd d.n d.m + 8 + 3 * d.m + 2 * d.J),
        (Formalgo.Code.encode (Value := ℕ) d.sections, counts)) =
      (powDir d, powRows d) := by
  unfold powEmitCircuits emitClose Countdown.output emitRem emitOpen
  dsimp only
  by_cases hK : d.K = 0
  · simp only [hK, ↓reduceIte, Countdown.run]
    apply Prod.ext
    · simp [powDir, hK]
    · simp only [powRows, hK, List.ofFn_zero, List.flatten_nil]
      have hJ : d.J = 0 := by
        have h := powSumMembers d
        rw [← h]
        haveI : IsEmpty (Fin d.K) := by rw [hK]; infer_instance
        simp
      simp [hJ]
  · simp only [hK, ↓reduceIte]
    have hKpos : 1 ≤ d.K := by omega
    have htot : d.J + 2 * d.K + d.r * (3 * d.J + d.K * (powGateCount d.p + 1)) =
        powGateOff d d.K := (powTotalGates_eq d).symm
    have hw0 : netEnd d.n d.m + 8 + 3 * d.m + 2 * d.J = powWeightOff d 0 := by
      simp [powWeightOff]
    have hg0 : (0 : ℕ) = powGateOff d 0 := by
      unfold powGateOff
      rw [sum_fin_congr (Nat.zero_min d.K)
        (fun i hi => powBlockSize (members d.block ⟨i, by omega⟩).card d.r d.p)
        (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
        (fun _ _ hb => False.elim (Nat.not_lt_zero _ hb))]
      simp
    rw [htot, hw0, hg0]
    have hall := emit_all_blocks d hr hp counts hcnt d.K 0 (Nat.zero_add d.K) hKpos
      0 0 0 0 0 0 0 0 0 (powGateOff d d.K) (by rw [← hg0]; omega)
      ((List.range d.K).map (zeroDirEntry d.K)) (by simp) (fun _ hj => by omega)
      ((List.range (powGateOff d d.K)).map (zeroRowEntry (powGateOff d d.K))) (by simp)
      (fun _ hidx => by rw [← hg0] at hidx; omega)
    exact Prod.ext hall.1 hall.2

private theorem countdown_charge_le_const (flag : EmitState → ℕ) (step : EmitState → EmitState)
    (cost : EmitState → ℕ) (c : ℕ) (hcost : ∀ s, cost s ≤ c)
    (n : ℕ) (s : EmitState) :
    Countdown.charge flag step cost n s ≤ (c + 2) * n + 1 := by
  induction n generalizing s with
  | zero => simp [Countdown.charge]
  | succ n ih =>
    rw [Countdown.charge]
    split_ifs
    · have h1 := ih (step s)
      have h2 := hcost s
      have hmul : (c + 2) * (n + 1) = (c + 2) * n + (c + 2) := Nat.mul_succ _ _
      rw [hmul]; omega
    · omega

theorem powEmitRegion_cost (z : EmitInput) :
    let totalGates := z.1.1 + 2 * z.1.2.1 +
      z.1.2.2.1 * (3 * z.1.1 + z.1.2.1 * (z.1.2.2.2.2.2.1 + 1))
    powEmitRegion.plan.cost z ≤ 20 * totalGates + 6 * z.1.2.1 + 16 := by
  have h := countdown_charge_le_const emitFlag emitStep emitStepRegion.plan.cost 11
    emitStepRegion_cost_le (emitRem (emitOpen z)) (emitOpen z)
  dsimp only [powEmitRegion, emitOpenRegion, VerifiedRegion.congr, VerifiedRegion.thenDo,
    VerifiedRegion.first, VerifiedRegion.action, emitLoopRegion, VerifiedRegion.countdown,
    Algorithm.congr, Algorithm.thenDo, Algorithm.first, Algorithm.act,
    Countdown.metered, emitPrepDir, emitPrepRows, emitRem, emitOpen] at h ⊢
  rw [zeroDirRegion_cost, zeroRowRegion_cost]
  split_ifs at h ⊢ <;> omega

/-! ## 8. Complete front codec `powFront` and `powFrontRegion` -/

private abbrev PowHdr := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Zero-row branch (`r = 0`): trivial `min m 1` group/block instance with 1-gate zero circuit. -/
def powFrontZero (z : List ℕ × PowHdr) : ParsedCore × CircuitStore :=
  let s := z.1
  let n := z.2.1
  let m := z.2.2.1
  let U := z.2.2.2.1
  let eps := z.2.2.2.2.1
  let delta := z.2.2.2.2.2.1
  let K := z.2.2.2.2.2.2.2.1
  let r := z.2.2.2.2.2.2.2.2.1
  let p := z.2.2.2.2.2.2.2.2.2
  let N := 2 + n + m + K + U + r
  let Rpub := 2 * max N p
  let J' := if m = 0 then 0 else 1
  let edges := edgeListZero (s, m, U)
  let demands := demandList (s, n, m)
  let blocks : List ℕ := if m = 0 then [] else [0]
  let dir : List (ℕ × ℕ × ℕ) := if m = 0 then [] else [(0, 1, 0)]
  let rows : List Rational.RatRow := if m = 0 then [] else [(1, 0, 0, ((0, 0), 1))]
  ((((n, m, J', J'), (U, eps, delta)), (1, 1), (Rpub, 1, 1), edges, demands, blocks),
    (1, dir, rows))

private def powZeroOpen (z : List ℕ × PowHdr) : (List ℕ × ℕ × ℕ) × PowHdr :=
  ((z.1, z.2.2.1, z.2.2.2.1), z.2)

private def powZeroToDem (z : ((List ℕ × ℕ × ℕ) × List ParsedEdge) × PowHdr) :
    (List ℕ × ℕ × ℕ) × (List ParsedEdge × PowHdr) :=
  ((z.1.1.1, z.2.1, z.2.2.1), (z.1.2, z.2))

private def zeroBlkEntry (_ : ℕ) (_ : ℕ) : ℕ := 0
private def zeroBlkKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × ℕ := (z, 0)
private noncomputable def zeroBlkKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, zeroBlkEntry z.1 z.2)) :=
  (verified_action(zeroBlkKeepFn)).congr (fun _ => rfl)
private noncomputable def zeroBlkKeepTree :
    InvariantProgram zeroBlkKeepRegion.plan.kernel := .infer _
private noncomputable def zeroBlkKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, zeroBlkEntry z.1 z.2)) :=
  Classical.choice (zeroBlkKeepRegion.code.outputBound (ht := zeroBlkKeepRegion.growth)
    zeroBlkKeepRegion.plan.correct)
private noncomputable def zeroBlkPlan :
    Algorithm (fun k : ℕ => (k, (List.range k).map (zeroBlkEntry k))) :=
  OwnedTabulate.plan zeroBlkEntry zeroBlkKeepRegion.plan (fun k => k)
private instance : Growth zeroBlkPlan.cost := by
  letI := zeroBlkKeepRegion.growth
  change Growth (fun k : ℕ =>
    k + 1 + OwnedTabulate.traverseWork zeroBlkEntry zeroBlkKeepRegion.plan (fun k => k) k)
  unfold OwnedTabulate.traverseWork; infer_instance
private noncomputable def zeroBlkTree : InvariantProgram zeroBlkPlan.kernel :=
  OwnedTabulate.tree zeroBlkEntry zeroBlkKeepRegion.plan (fun k => k)
    zeroBlkKeepRegion.code zeroBlkKeepTree zeroBlkKeepBound
private noncomputable def zeroBlkRegion : VerifiedRegion (fun k : ℕ => (k, List.replicate k 0)) :=
  (VerifiedRegion.ofPlan zeroBlkPlan (compile_invariant_region(zeroBlkTree))).congr (fun k =>
    Prod.ext rfl (by apply List.ext_getElem <;> simp [zeroBlkEntry]))

private theorem zeroBlkRegion_cost (k : ℕ) : zeroBlkRegion.plan.cost k = 6 * k + 4 :=
  ownedTabulate_action_cost (fun k => k) zeroBlkEntry zeroBlkKeepRegion.plan (fun _ => rfl) k

private def zeroOneDirEntry (_ : ℕ) (_ : ℕ) : ℕ × ℕ × ℕ := (0, 1, 0)
private def zeroOneDirKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ × ℕ) := (z, (0, 1, 0))
private noncomputable def zeroOneDirKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, zeroOneDirEntry z.1 z.2)) :=
  (verified_action(zeroOneDirKeepFn)).congr (fun _ => rfl)
private noncomputable def zeroOneDirKeepTree :
    InvariantProgram zeroOneDirKeepRegion.plan.kernel := .infer _
private noncomputable def zeroOneDirKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, zeroOneDirEntry z.1 z.2)) :=
  Classical.choice (zeroOneDirKeepRegion.code.outputBound (ht := zeroOneDirKeepRegion.growth)
    zeroOneDirKeepRegion.plan.correct)
private noncomputable def zeroOneDirPlan :
    Algorithm (fun k : ℕ => (k, (List.range k).map (zeroOneDirEntry k))) :=
  OwnedTabulate.plan zeroOneDirEntry zeroOneDirKeepRegion.plan (fun k => k)
private instance : Growth zeroOneDirPlan.cost := by
  letI := zeroOneDirKeepRegion.growth
  change Growth (fun k : ℕ =>
    k + 1 + OwnedTabulate.traverseWork zeroOneDirEntry zeroOneDirKeepRegion.plan (fun k => k) k)
  unfold OwnedTabulate.traverseWork; infer_instance
private noncomputable def zeroOneDirTree : InvariantProgram zeroOneDirPlan.kernel :=
  OwnedTabulate.tree zeroOneDirEntry zeroOneDirKeepRegion.plan (fun k => k)
    zeroOneDirKeepRegion.code zeroOneDirKeepTree zeroOneDirKeepBound
private noncomputable def zeroOneDirRegion :
    VerifiedRegion (fun k : ℕ => (k, List.replicate k (0, 1, 0))) :=
  (VerifiedRegion.ofPlan zeroOneDirPlan (compile_invariant_region(zeroOneDirTree))).congr (fun k =>
    Prod.ext rfl (by apply List.ext_getElem <;> simp [zeroOneDirEntry]))

private theorem zeroOneDirRegion_cost (k : ℕ) : zeroOneDirRegion.plan.cost k = 6 * k + 4 :=
  ownedTabulate_action_cost (fun k => k) zeroOneDirEntry zeroOneDirKeepRegion.plan (fun _ => rfl) k

private def zeroOneRowEntry (_ : ℕ) (_ : ℕ) : Rational.RatRow := (1, 0, 0, ((0, 0), 1))
private def zeroOneRowKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × Rational.RatRow :=
  (z, (1, 0, 0, ((0, 0), 1)))
private noncomputable def zeroOneRowKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, zeroOneRowEntry z.1 z.2)) :=
  (verified_action(zeroOneRowKeepFn)).congr (fun _ => rfl)
private noncomputable def zeroOneRowKeepTree :
    InvariantProgram zeroOneRowKeepRegion.plan.kernel := .infer _
private noncomputable def zeroOneRowKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, zeroOneRowEntry z.1 z.2)) :=
  Classical.choice (zeroOneRowKeepRegion.code.outputBound (ht := zeroOneRowKeepRegion.growth)
    zeroOneRowKeepRegion.plan.correct)
private noncomputable def zeroOneRowPlan :
    Algorithm (fun k : ℕ => (k, (List.range k).map (zeroOneRowEntry k))) :=
  OwnedTabulate.plan zeroOneRowEntry zeroOneRowKeepRegion.plan (fun k => k)
private instance : Growth zeroOneRowPlan.cost := by
  letI := zeroOneRowKeepRegion.growth
  change Growth (fun k : ℕ =>
    k + 1 + OwnedTabulate.traverseWork zeroOneRowEntry zeroOneRowKeepRegion.plan (fun k => k) k)
  unfold OwnedTabulate.traverseWork; infer_instance
private noncomputable def zeroOneRowTree : InvariantProgram zeroOneRowPlan.kernel :=
  OwnedTabulate.tree zeroOneRowEntry zeroOneRowKeepRegion.plan (fun k => k)
    zeroOneRowKeepRegion.code zeroOneRowKeepTree zeroOneRowKeepBound
private noncomputable def zeroOneRowRegion :
    VerifiedRegion (fun k : ℕ => (k, List.replicate k ((1, 0, 0, ((0, 0), 1)) : Rational.RatRow))) :=
  (VerifiedRegion.ofPlan zeroOneRowPlan (compile_invariant_region(zeroOneRowTree))).congr (fun k =>
    Prod.ext rfl (by apply List.ext_getElem <;> simp [zeroOneRowEntry]))

private theorem zeroOneRowRegion_cost (k : ℕ) : zeroOneRowRegion.plan.cost k = 6 * k + 4 :=
  ownedTabulate_action_cost (fun k => k) zeroOneRowEntry zeroOneRowKeepRegion.plan (fun _ => rfl) k

private def powZeroToBlk (z : ((List ℕ × ℕ × ℕ) × List Parts) × (List ParsedEdge × PowHdr)) :
    ℕ × (List Parts × List ParsedEdge × PowHdr) :=
  (if z.2.2.2.1 = 0 then 0 else 1, (z.1.2, z.2.1, z.2.2))

private def powZeroToDir (z : (ℕ × List ℕ) × (List Parts × List ParsedEdge × PowHdr)) :
    ℕ × (List ℕ × List Parts × List ParsedEdge × PowHdr) :=
  (z.1.1, (z.1.2, z.2))

private def powZeroToRow
    (z : (ℕ × List (ℕ × ℕ × ℕ)) × (List ℕ × List Parts × List ParsedEdge × PowHdr)) :
    ℕ × (List (ℕ × ℕ × ℕ) × List ℕ × List Parts × List ParsedEdge × PowHdr) :=
  (z.1.1, (z.1.2, z.2))

private def powZeroClose
    (z : (ℕ × List Rational.RatRow) ×
      (List (ℕ × ℕ × ℕ) × List ℕ × List Parts × List ParsedEdge × PowHdr)) :
    ParsedCore × CircuitStore :=
  let J' := z.1.1
  let rows := z.1.2
  let dir := z.2.1
  let blocks := z.2.2.1
  let dems := z.2.2.2.1
  let edges := z.2.2.2.2.1
  let h := z.2.2.2.2.2
  let n := h.1
  let m := h.2.1
  let U := h.2.2.1
  let eps := h.2.2.2.1
  let delta := h.2.2.2.2.1
  let K := h.2.2.2.2.2.2.1
  let r := h.2.2.2.2.2.2.2.1
  let p := h.2.2.2.2.2.2.2.2
  let N := 2 + n + m + K + U + r
  let Rpub := 2 * max N p
  ((((n, m, J', J'), (U, eps, delta)), (1, 1), (Rpub, 1, 1), edges, dems, blocks),
    (1, dir, rows))

private noncomputable def powFrontZeroRegion : VerifiedRegion powFrontZero :=
  let r1 := verified_action(powZeroOpen)
  let r2 := edgeListZeroRegion.first PowHdr
  let r3 := verified_action(powZeroToDem)
  let r4 := demandListRegion.first (List ParsedEdge × PowHdr)
  let r5 := verified_action(powZeroToBlk)
  let r6 := zeroBlkRegion.first (List Parts × List ParsedEdge × PowHdr)
  let r7 := verified_action(powZeroToDir)
  let r8 := zeroOneDirRegion.first (List ℕ × List Parts × List ParsedEdge × PowHdr)
  let r9 := verified_action(powZeroToRow)
  let r10 := zeroOneRowRegion.first
    (List (ℕ × ℕ × ℕ) × List ℕ × List Parts × List ParsedEdge × PowHdr)
  let r11 := verified_action(powZeroClose)
  ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo
    r9).thenDo r10).thenDo r11).congr (fun z => by
      unfold powFrontZero powZeroOpen powZeroToDem powZeroToBlk powZeroToDir powZeroToRow
        powZeroClose
      dsimp only
      split_ifs <;> rfl)

/-- Positive-row branch (`r ≥ 1`): full binary-exponentiation circuit emitter. -/
def powFrontPos (z : List ℕ × PowHdr) : ParsedCore × CircuitStore :=
  let s := z.1
  let n := z.2.1
  let m := z.2.2.1
  let U := z.2.2.2.1
  let eps := z.2.2.2.2.1
  let delta := z.2.2.2.2.2.1
  let J := z.2.2.2.2.2.2.1
  let K := z.2.2.2.2.2.2.2.1
  let r := z.2.2.2.2.2.2.2.2.1
  let p := z.2.2.2.2.2.2.2.2.2
  let ne := 10 + 9 * m + 3 * n
  let N := 2 + n + m + K + U + r
  let Rpub := 2 * max N p
  let edges := edgeListGC (s, m, ne + 7)
  let demands := demandList (s, n, m)
  let blks0 := powBlkList (s, J, ne + 7 + 3 * m)
  let scanned := blockScan (K, blks0)
  let blocks := scanned.1
  let counts := scanned.2.1
  let arity := scanned.2.2.2
  let pGates := powGateCountIter p
  let emitted := powEmitCircuits
    ((J, K, r, p, U, pGates, ne + 8 + 3 * m + 2 * J), (s, counts))
  let sMax := arity + 2 + r * (3 * arity + pGates + 1)
  let Q := max (2 * p + 1) sMax
  ((((n, m, J, K), (U, eps, delta)), (p, 1), (Rpub, arity, sMax + arity + 1),
      edges, demands, blocks),
    (Q, emitted.1, emitted.2))

private def powPosOpen (z : List ℕ × PowHdr) : (List ℕ × ℕ × ℕ) × PowHdr :=
  let n := z.2.1
  let m := z.2.2.1
  let ne := 10 + 9 * m + 3 * n
  ((z.1, m, ne + 7), z.2)

private def powPosToDem (z : ((List ℕ × ℕ × ℕ) × List ParsedEdge) × PowHdr) :
    (List ℕ × ℕ × ℕ) × (List ParsedEdge × PowHdr) :=
  ((z.1.1.1, z.2.1, z.2.2.1), (z.1.2, z.2))

private def powPosToBlk (z : ((List ℕ × ℕ × ℕ) × List Parts) × (List ParsedEdge × PowHdr)) :
    (List ℕ × ℕ × ℕ) × (List Parts × List ParsedEdge × PowHdr) :=
  let h := z.2.2
  let ne := 10 + 9 * h.2.1 + 3 * h.1
  let J := h.2.2.2.2.2.1
  ((z.1.1.1, J, ne + 7 + 3 * h.2.1), (z.1.2, z.2.1, h))

private def powPosToScan
    (z : ((List ℕ × ℕ × ℕ) × List ℕ) × (List Parts × List ParsedEdge × PowHdr)) :
    (ℕ × List ℕ) × (List ℕ × List Parts × List ParsedEdge × PowHdr) :=
  let K := z.2.2.2.2.2.2.2.2.2.1
  ((K, z.1.2), (z.1.1.1, z.2))

private def powPosToPG
    (z : (List ℕ × List ℕ × List ℕ × ℕ) × (List ℕ × List Parts × List ParsedEdge × PowHdr)) :
    ℕ × (List ℕ × List ℕ × ℕ × List ℕ × List Parts × List ParsedEdge × PowHdr) :=
  let p := z.2.2.2.2.2.2.2.2.2.2.2.2
  (p, (z.1.1, z.1.2.1, z.1.2.2.2, z.2))

private def powPosToEmit
    (z : ℕ × (List ℕ × List ℕ × ℕ × List ℕ × List Parts × List ParsedEdge × PowHdr)) :
    EmitInput × (ℕ × ℕ × List ℕ × List Parts × List ParsedEdge × PowHdr) :=
  let pGates := z.1
  let blocks := z.2.1
  let counts := z.2.2.1
  let arity := z.2.2.2.1
  let s := z.2.2.2.2.1
  let dems := z.2.2.2.2.2.1
  let edges := z.2.2.2.2.2.2.1
  let h := z.2.2.2.2.2.2.2
  let n := h.1
  let m := h.2.1
  let U := h.2.2.1
  let J := h.2.2.2.2.2.1
  let K := h.2.2.2.2.2.2.1
  let r := h.2.2.2.2.2.2.2.1
  let p := h.2.2.2.2.2.2.2.2
  let wBase := 10 + 9 * m + 3 * n + 8 + 3 * m + 2 * J
  (((J, K, r, p, U, pGates, wBase), (s, counts)),
    (pGates, arity, blocks, dems, edges, h))

private def powPosClose
    (z : (List (ℕ × ℕ × ℕ) × List Rational.RatRow) ×
      (ℕ × ℕ × List ℕ × List Parts × List ParsedEdge × PowHdr)) :
    ParsedCore × CircuitStore :=
  let pGates := z.2.1
  let arity := z.2.2.1
  let blocks := z.2.2.2.1
  let dems := z.2.2.2.2.1
  let edges := z.2.2.2.2.2.1
  let h := z.2.2.2.2.2.2
  let n := h.1
  let m := h.2.1
  let U := h.2.2.1
  let eps := h.2.2.2.1
  let delta := h.2.2.2.2.1
  let J := h.2.2.2.2.2.1
  let K := h.2.2.2.2.2.2.1
  let r := h.2.2.2.2.2.2.2.1
  let p := h.2.2.2.2.2.2.2.2
  let N := 2 + n + m + K + U + r
  let Rpub := 2 * max N p
  let sMax := arity + 2 + r * (3 * arity + pGates + 1)
  let Q := max (2 * p + 1) sMax
  ((((n, m, J, K), (U, eps, delta)), (p, 1), (Rpub, arity, sMax + arity + 1),
      edges, dems, blocks),
    (Q, z.1.1, z.1.2))

private noncomputable def powFrontPosRegion : VerifiedRegion powFrontPos :=
  let r1 := verified_action(powPosOpen)
  let r2 := edgeListGCRegion.first PowHdr
  let r3 := verified_action(powPosToDem)
  let r4 := demandListRegion.first (List ParsedEdge × PowHdr)
  let r5 := verified_action(powPosToBlk)
  let r6 := powBlkListRegion.first (List Parts × List ParsedEdge × PowHdr)
  let r7 := verified_action(powPosToScan)
  let r8 := blockScanRegion.first (List ℕ × List Parts × List ParsedEdge × PowHdr)
  let r9 := verified_action(powPosToPG)
  let r10 := powGateCountRegion.first
    (List ℕ × List ℕ × ℕ × List ℕ × List Parts × List ParsedEdge × PowHdr)
  let r11 := verified_action(powPosToEmit)
  let r12 := powEmitRegion.first (ℕ × ℕ × List ℕ × List Parts × List ParsedEdge × PowHdr)
  let r13 := verified_action(powPosClose)
  ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo
    r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).congr (fun _ => rfl)

def powReadHdr (inp : List ℕ × ℕ) : List ℕ × PowHdr :=
  let s := inp.1
  let n := s.getD 3 0
  let m := s.getD 4 0
  let U := s.getD 5 0
  let eps := s.getD 6 0
  let delta := s.getD 7 0
  let ne := 10 + 9 * m + 3 * n
  let J := s.getD (ne + 2) 0
  let K := s.getD (ne + 3) 0
  let r := s.getD (ne + 4) 0
  let p := s.getD (ne + 5) 0
  (s, (n, m, U, eps, delta, J, K, r, p))

private def powIsZeroRow (z : List ℕ × PowHdr) : Prop := z.2.2.2.2.2.2.2.2.1 = 0

private instance : DecidablePred powIsZeroRow := fun z =>
  inferInstanceAs (Decidable (z.2.2.2.2.2.2.2.2.1 = 0))

private noncomputable def powZeroProbe : CheckedProbe powIsZeroRow :=
  compile_checked_probe(powIsZeroRow)

/-- Complete front codec for `PowInput`. -/
def powFront (inp : List ℕ × ℕ) : ParsedCore × CircuitStore :=
  let z := powReadHdr inp
  if powIsZeroRow z then powFrontZero z else powFrontPos z

noncomputable def powFrontRegion : VerifiedRegion powFront :=
  ((verified_action(powReadHdr)).thenDo
    (VerifiedRegion.branch powIsZeroRow powZeroProbe powFrontZeroRegion powFrontPosRegion)).congr
    (fun _ => rfl)

/-! ## 9. Cost bound for `powFrontRegion` -/

theorem powFrontRegion_cost (inp : List ℕ × ℕ) :
    let z := powReadHdr inp
    let n := z.2.1
    let m := z.2.2.1
    let J := z.2.2.2.2.2.2.1
    let K := z.2.2.2.2.2.2.2.1
    let r := z.2.2.2.2.2.2.2.2.1
    let p := z.2.2.2.2.2.2.2.2.2
    powFrontRegion.plan.cost inp ≤
      if r = 0 then 6 * m + 6 * n + 60
      else
        6 * m + 6 * n + 16 * J + 16 * K + 3 * (Nat.log 2 p + 1) +
          20 * (J + 2 * K + r * (3 * J + K * (powGateCount p + 1))) + 80 := by
  dsimp only [powFrontRegion, VerifiedRegion.congr, VerifiedRegion.thenDo, VerifiedRegion.branch,
    VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo, Algorithm.branchMetered,
    Algorithm.act, powIsZeroRow]
  split_ifs with hr
  · dsimp only [powFrontZeroRegion, VerifiedRegion.congr, VerifiedRegion.thenDo,
      VerifiedRegion.first, VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo,
      Algorithm.first, Algorithm.act, powZeroOpen, powZeroToDem, powZeroToBlk, powZeroToDir,
      powZeroToRow]
    have h1 := edgeListZeroRegion_cost ((powReadHdr inp).1, (powReadHdr inp).2.2.1,
      (powReadHdr inp).2.2.2.1)
    have h2 := demandListRegion_cost ((powReadHdr inp).1, (powReadHdr inp).2.1,
      (powReadHdr inp).2.2.1)
    have h3 := zeroBlkRegion_cost (if (powReadHdr inp).2.2.1 = 0 then 0 else 1)
    have h4 := zeroOneDirRegion_cost (if (powReadHdr inp).2.2.1 = 0 then 0 else 1)
    have h5 := zeroOneRowRegion_cost (if (powReadHdr inp).2.2.1 = 0 then 0 else 1)
    dsimp only at h1 h2 h3 h4 h5
    split_ifs at h3 h4 h5 ⊢ <;> omega
  · dsimp only [powFrontPosRegion, VerifiedRegion.congr, VerifiedRegion.thenDo,
      VerifiedRegion.first, VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo,
      Algorithm.first, Algorithm.act, powPosOpen, powPosToDem, powPosToBlk, powPosToScan,
      powPosToPG, powPosToEmit]
    set z := powReadHdr inp
    set n := z.2.1
    set m := z.2.2.1
    set U := z.2.2.2.1
    set J := z.2.2.2.2.2.2.1
    set K := z.2.2.2.2.2.2.2.1
    set r := z.2.2.2.2.2.2.2.2.1
    set p := z.2.2.2.2.2.2.2.2.2
    have h1 := edgeListGCRegion_cost (z.1, m, 10 + 9 * m + 3 * n + 7)
    have h2 := demandListRegion_cost (z.1, n, m)
    have h3 := powBlkListRegion_cost (z.1, J, 10 + 9 * m + 3 * n + 7 + 3 * m)
    have h4 := blockScanRegion_cost (K, powBlkList (z.1, J, 10 + 9 * m + 3 * n + 7 + 3 * m))
    have hblkLen : (powBlkList (z.1, J, 10 + 9 * m + 3 * n + 7 + 3 * m)).length = J := by
      simp [powBlkList]
    have h5 := powGateCountRegion_cost p
    have h6 := powEmitRegion_cost
      ((J, K, r, p, U, powGateCountIter p, 10 + 9 * m + 3 * n + 8 + 3 * m + 2 * J),
        (z.1, (blockScan (K, powBlkList (z.1, J, 10 + 9 * m + 3 * n + 7 + 3 * m))).2.1))
    dsimp only at h1 h2 h3 h4 h5 h6
    rw [hblkLen] at h4
    rw [powGateCountIter_eq] at h6 ⊢
    omega

end BlockFlow.Word.Applications.Direct
