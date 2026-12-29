import BlockFlow.Word.Program.CircuitCodec.Front

/-!
# WP6: exact stream decoding for `CircInput` (`CircFront.frontOut`)

Proves that on `stream = Code.encode (Value := ℕ) (PublicInput.encode x)` for any
`x : CircInput`:
1. Passes 0–3 recover `(n, m, J, K, U, eps, delta)`, `edges`, `demands`, and `blocks`
   matching `CoreInstance.toParsed`.
2. Pass 4 recovers `arity = blockArity d.block` and ascending local ranks matching
   `WordSpec.member d.block`.
3. Pass 5 recovers the circuit directory `(off_B, sz_B, out_B)`, `tot = ∑ B, sz_B`,
   and `maxSize = d.size` (immediately giving `frontRegion.plan.cost ≤ C * (size x + 1)`).
4. Pass 6 (when `d.degree ≤ tapeLen`) recovers `maxDeg = d.degree` and gate rows
   representing every localized block circuit in `Rational.RowsRep`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.CircFront

open Engine Engine.Library Engine.FixedGrid Engine.Coordinates
open MachineKit.Control Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word BlockFlow.Word.Eval

/-! ## 1. Elementary `Code.encode` & `Coordinates.read` lemmas -/

theorem code_list_nat (xs : List ℕ) :
    Formalgo.Code.encode (Value := ℕ) xs = xs.length :: xs := by
  change [xs.length] ++ xs.flatMap (fun n => [n]) = _
  simp

theorem code_table_nat (rows : List (List ℕ)) :
    Formalgo.Code.encode (Value := ℕ) rows =
      rows.length :: rows.flatMap (fun r => r.length :: r) := by
  change [rows.length] ++ rows.flatMap (fun r => Formalgo.Code.encode (Value := ℕ) r) = _
  simp [code_list_nat]

theorem code_sections_nat (secs : List (List (List ℕ))) :
    Formalgo.Code.encode (Value := ℕ) secs =
      secs.length :: secs.flatMap (fun t => t.length :: t.flatMap (fun r => r.length :: r)) := by
  change [secs.length] ++ secs.flatMap (fun t => Formalgo.Code.encode (Value := ℕ) t) = _
  simp [code_table_nat]

theorem read_eq_getElem {α : Type} [Inhabited α] (xs : List α) {i : ℕ} (hi : i < xs.length) :
    read xs i = xs[i] := by
  simp [Coordinates.read, hi]

theorem read_append_left {α : Type} [Inhabited α] (xs ys : List α) {i : ℕ} (hi : i < xs.length) :
    read (xs ++ ys) i = read xs i := by
  simp [Coordinates.read, List.getElem?_append_left hi]

theorem read_append_right {α : Type} [Inhabited α] (xs ys : List α) {i : ℕ} (hi : xs.length ≤ i) :
    read (xs ++ ys) i = read ys (i - xs.length) := by
  simp [Coordinates.read, List.getElem?_append_right hi]

theorem flatMap_const_len {α β : Type} (xs : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ a ∈ xs, (f a).length = k) :
    (xs.flatMap f).length = k * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hk a List.mem_cons_self, ih (fun b hb => hk b (List.mem_cons_of_mem _ hb))]
    ring

theorem read_flatMap_const {α β : Type} [Inhabited β] (xs : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ a ∈ xs, (f a).length = k) {i j : ℕ} (hi : i < xs.length) (hj : j < k) :
    read (xs.flatMap f) (k * i + j) = read (f xs[i]) j := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    have ha : (f a).length = k := hk a List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact read_append_left (f a) _ (by omega)
    | succ i =>
      have hge : (f a).length ≤ k * (i + 1) + j := by rw [ha]; rw [Nat.mul_succ]; omega
      rw [read_append_right _ _ hge, ha]
      have hsub : k * (i + 1) + j - k = k * i + j := by rw [Nat.mul_succ]; omega
      rw [hsub]
      exact ih (fun b hb => hk b (List.mem_cons_of_mem _ hb)) (Nat.lt_of_succ_lt_succ hi)

/-! ## 2. Exact flat stream decomposition of `CircData.sections` -/

section CircStream

variable (d : CircData)

def sec0Enc : List ℕ := [1, 5, d.n, d.m, d.U, d.eps, d.delta]

def sec1Enc : List ℕ :=
  d.m :: (List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)

def sec2Enc : List ℕ :=
  d.n :: (List.ofFn fun v => NetData.signed (d.demand v)).flatMap (fun r => r.length :: r)

def sec3Enc : List ℕ := [1, 2, d.J, d.K]

def sec4Enc : List ℕ :=
  d.m :: (List.ofFn fun e => [(d.group e).val, d.coeff e]).flatMap (fun r => r.length :: r)

def sec5Enc : List ℕ :=
  d.J :: (List.ofFn fun j => [(d.block j).val]).flatMap (fun r => r.length :: r)

noncomputable def circTableEnc (B : Fin d.K) : List ℕ :=
  let c := (d.cost B).circuit
  (1 + c.size) :: 1 :: c.out.val ::
    (gateRows d.U c.dag).flatMap (fun r => r.length :: r)

noncomputable def secCircEnc : List ℕ :=
  (List.ofFn (circTableEnc d)).flatten

theorem sec0Enc_len : (sec0Enc d).length = 7 := rfl

theorem edgeRow_len (e : Fin d.m) : (d.edgeRow e).length = 8 := by
  simp [NetData.edgeRow, NetData.signed]

theorem sec1Enc_len : (sec1Enc d).length = 1 + 9 * d.m := by
  unfold sec1Enc
  rw [List.length_cons, flatMap_const_len _ _ 9 (fun r hr => by
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hr
    simp [edgeRow_len]), List.length_ofFn]
  omega

theorem sec2Enc_len : (sec2Enc d).length = 1 + 3 * d.n := by
  unfold sec2Enc
  rw [List.length_cons, flatMap_const_len _ _ 3 (fun r hr => by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    simp [NetData.signed]), List.length_ofFn]
  omega

theorem sec3Enc_len : (sec3Enc d).length = 4 := rfl

theorem sec4Enc_len : (sec4Enc d).length = 1 + 3 * d.m := by
  unfold sec4Enc
  rw [List.length_cons, flatMap_const_len _ _ 3 (fun r hr => by
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hr
    simp), List.length_ofFn]
  omega

theorem sec5Enc_len : (sec5Enc d).length = 1 + 2 * d.J := by
  unfold sec5Enc
  rw [List.length_cons, flatMap_const_len _ _ 2 (fun r hr => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    simp), List.length_ofFn]
  omega

theorem gateRow_len {J n : ℕ} (U : ℕ) (g : Circuit.Gate J n) :
    (gateRow U g).length = 3 := by
  cases g <;> rfl

theorem gateRows_row_len {J : ℕ} (U : ℕ) :
    ∀ {n : ℕ} (dag : Circuit.DAG J n), ∀ r ∈ gateRows U dag, r.length = 3
  | _, .empty, _, h => by simp [gateRows] at h
  | _, .snoc dag g, r, h => by
    simp only [gateRows, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact gateRows_row_len U dag r h
    · exact gateRow_len U g

theorem circTableEnc_len (B : Fin d.K) :
    (circTableEnc d B).length = 3 + 4 * (d.cost B).circuit.size := by
  unfold circTableEnc
  simp only [List.length_cons]
  rw [flatMap_const_len _ _ 4 (fun r hr => by
    simp [gateRows_row_len d.U _ r hr]), gateRows_length]
  omega

theorem circStream_eq :
    Formalgo.Code.encode (Value := ℕ) d.sections =
      (6 + d.K) ::
        (sec0Enc d ++ sec1Enc d ++ sec2Enc d ++ sec3Enc d ++ sec4Enc d ++ sec5Enc d ++
          secCircEnc d) := by
  rw [code_sections_nat]
  unfold CircData.sections NetData.sections
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_ofFn,
    List.flatMap_cons, List.append_assoc]
  congr 1
  · omega
  · have hcirc : (List.ofFn fun B => circuitRows d.U (d.cost B).circuit).flatMap
        (fun t => t.length :: t.flatMap (fun r => r.length :: r)) = secCircEnc d := by
      unfold secCircEnc circTableEnc
      rw [List.flatMap_def, List.map_ofFn]
      congr 1
      apply List.ofFn_inj.mpr
      funext B
      simp only [Function.comp_apply, circuitRows, List.length_cons, List.length_nil,
        gateRows_length, List.flatMap_cons, List.cons_append, List.nil_append, Nat.add_comm 1]
    rw [hcirc]
    simp only [sec0Enc, sec1Enc, sec2Enc, sec3Enc, sec4Enc, sec5Enc, List.length_nil,
      List.flatMap_nil, List.cons_append, List.nil_append]

/-- Prefix before the circuit sections has exact length `16 + 12 * d.m + 3 * d.n + 2 * d.J`. -/
def prefixEnc : List ℕ :=
  (6 + d.K) :: (sec0Enc d ++ sec1Enc d ++ sec2Enc d ++ sec3Enc d ++ sec4Enc d ++ sec5Enc d)

theorem prefixEnc_len :
    (prefixEnc d).length = 16 + 12 * d.m + 3 * d.n + 2 * d.J := by
  unfold prefixEnc
  simp only [List.length_cons, List.length_append, sec0Enc_len, sec1Enc_len, sec2Enc_len,
    sec3Enc_len, sec4Enc_len, sec5Enc_len]
  omega

theorem circStream_split :
    Formalgo.Code.encode (Value := ℕ) d.sections = prefixEnc d ++ secCircEnc d := by
  rw [circStream_eq]
  unfold prefixEnc
  simp only [List.cons_append, List.append_assoc]

/-! ## 3. Exact reads of header, edges, demands, and blocks (Passes 0–3) -/

theorem parseHdr_exact (tapeLen : ℕ) :
    parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen) =
      ((Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen),
       ((d.n, d.m, d.J, d.K), (d.U, d.eps, d.delta), tapeLen)) := by
  have hs0 := circStream_eq d
  set s := Formalgo.Code.encode (Value := ℕ) d.sections
  have hs : s = (6 + d.K) :: (sec0Enc d ++
      (sec1Enc d ++ sec2Enc d ++ sec3Enc d ++ sec4Enc d ++ sec5Enc d ++ secCircEnc d)) := by
    rw [hs0]; simp only [List.append_assoc]
  have h3 : read s 3 = d.n := by rw [hs]; rfl
  have h4 : read s 4 = d.m := by rw [hs]; rfl
  have h5 : read s 5 = d.U := by rw [hs]; rfl
  have h6 : read s 6 = d.eps := by rw [hs]; rfl
  have h7 : read s 7 = d.delta := by rw [hs]; rfl
  have hs3 : s = ((6 + d.K) :: (sec0Enc d ++ sec1Enc d ++ sec2Enc d)) ++
      (sec3Enc d ++ sec4Enc d ++ sec5Enc d ++ secCircEnc d) := by
    rw [hs0]; simp only [List.cons_append, List.append_assoc]
  have hpre3 : ((6 + d.K) :: (sec0Enc d ++ sec1Enc d ++ sec2Enc d)).length =
      10 + 9 * d.m + 3 * d.n := by
    simp only [List.length_cons, List.length_append, sec0Enc_len, sec1Enc_len, sec2Enc_len]
    omega
  have h12 : read s (12 + 9 * d.m + 3 * d.n) = d.J := by
    rw [hs3, read_append_right _ _ (by omega), hpre3]
    have hsub : 12 + 9 * d.m + 3 * d.n - (10 + 9 * d.m + 3 * d.n) = 2 := by omega
    rw [hsub]; rfl
  have h13 : read s (13 + 9 * d.m + 3 * d.n) = d.K := by
    rw [hs3, read_append_right _ _ (by omega), hpre3]
    have hsub : 13 + 9 * d.m + 3 * d.n - (10 + 9 * d.m + 3 * d.n) = 3 := by omega
    rw [hsub]; rfl
  unfold parseHdr
  dsimp only
  rw [h3, h4, h5, h6, h7, h12, h13]

theorem edgeEntry_exact (e : Fin d.m) :
    edgeEntry (Formalgo.Code.encode (Value := ℕ) d.sections, d.n, d.m) e.val =
      (((d.tail e).val, (d.head e).val),
       (((d.lower e).toNat, (-d.lower e).toNat),
        ((d.upper e).toNat, (-d.upper e).toNat),
        ((d.start e).toNat, (-d.start e).toNat)),
       (d.group e).val, d.coeff e) := by
  have hs0 := circStream_eq d
  set s := Formalgo.Code.encode (Value := ℕ) d.sections
  have hsec1 : ∀ k < 8, read s (10 + 9 * e.val + k) = read (d.edgeRow e) k := by
    intro k hk
    have hs1 : s = (((6 + d.K) :: sec0Enc d) ++ [d.m]) ++
        ((List.ofFn d.edgeRow).flatMap (fun r => r.length :: r) ++
          (sec2Enc d ++ sec3Enc d ++ sec4Enc d ++ sec5Enc d ++ secCircEnc d)) := by
      rw [hs0]; unfold sec1Enc; simp only [List.cons_append, List.append_assoc]; rfl
    have hp1 : (((6 + d.K) :: sec0Enc d) ++ [d.m]).length = 9 := by
      simp [sec0Enc_len]
    have hfl : ((List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)).length = 9 * d.m := by
      rw [flatMap_const_len _ _ 9 (fun r hr => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; simp [edgeRow_len]), List.length_ofFn]
    rw [hs1, read_append_right _ _ (by rw [hp1]; omega), hp1]
    have hsub : 10 + 9 * e.val + k - 9 = 9 * e.val + (k + 1) := by omega
    rw [hsub, read_append_left _ _ (by rw [hfl]; have := e.isLt; omega)]
    rw [read_flatMap_const _ _ 9 (fun r hr => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; simp [edgeRow_len])
      (by simp [e.isLt]) (by omega)]
    simp only [List.getElem_ofFn, Coordinates.read, List.getElem?_cons_succ]
  have hsec4 : ∀ k < 2, read s (16 + 9 * d.m + 3 * d.n + 3 * e.val + k) =
      read [(d.group e).val, d.coeff e] k := by
    intro k hk
    have hs4 : s = (((6 + d.K) :: (sec0Enc d ++ sec1Enc d ++ sec2Enc d ++ sec3Enc d)) ++ [d.m]) ++
        ((List.ofFn fun i => [(d.group i).val, d.coeff i]).flatMap (fun r => r.length :: r) ++
          (sec5Enc d ++ secCircEnc d)) := by
      rw [hs0]; unfold sec4Enc; simp only [List.cons_append, List.append_assoc]; rfl
    have hp4 : (((6 + d.K) :: (sec0Enc d ++ sec1Enc d ++ sec2Enc d ++ sec3Enc d)) ++ [d.m]).length =
        15 + 9 * d.m + 3 * d.n := by
      simp only [List.length_cons, List.length_nil, List.length_append, sec0Enc_len, sec1Enc_len,
        sec2Enc_len, sec3Enc_len]
      omega
    have hfl : ((List.ofFn fun i => [(d.group i).val, d.coeff i]).flatMap
        (fun r => r.length :: r)).length = 3 * d.m := by
      rw [flatMap_const_len _ _ 3 (fun r hr => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; simp), List.length_ofFn]
    rw [hs4, read_append_right _ _ (by rw [hp4]; omega), hp4]
    have hsub : 16 + 9 * d.m + 3 * d.n + 3 * e.val + k - (15 + 9 * d.m + 3 * d.n) =
        3 * e.val + (k + 1) := by omega
    rw [hsub, read_append_left _ _ (by rw [hfl]; have := e.isLt; omega)]
    rw [read_flatMap_const _ _ 3 (fun r hr => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; simp) (by simp [e.isLt]) (by omega)]
    simp only [List.getElem_ofFn, Coordinates.read, List.getElem?_cons_succ]
  unfold edgeEntry
  dsimp only
  have r0 := hsec1 0 (by omega)
  have r1 := hsec1 1 (by omega)
  have r2 := hsec1 2 (by omega)
  have r3 := hsec1 3 (by omega)
  have r4 := hsec1 4 (by omega)
  have r5 := hsec1 5 (by omega)
  have r6 := hsec1 6 (by omega)
  have r7 := hsec1 7 (by omega)
  have g0 := hsec4 0 (by omega)
  have g1 := hsec4 1 (by omega)
  have heq1 : 10 + 9 * e.val + 0 = 10 + 9 * e.val := by omega
  have heq2 : 10 + 9 * e.val + 1 = 11 + 9 * e.val := by omega
  have heq3 : 10 + 9 * e.val + 2 = 12 + 9 * e.val := by omega
  have heq4 : 10 + 9 * e.val + 3 = 13 + 9 * e.val := by omega
  have heq5 : 10 + 9 * e.val + 4 = 14 + 9 * e.val := by omega
  have heq6 : 10 + 9 * e.val + 5 = 15 + 9 * e.val := by omega
  have heq7 : 10 + 9 * e.val + 6 = 16 + 9 * e.val := by omega
  have heq8 : 10 + 9 * e.val + 7 = 17 + 9 * e.val := by omega
  have hge0 : 16 + 9 * d.m + 3 * d.n + 3 * e.val + 0 =
      16 + 9 * d.m + 3 * d.n + 3 * e.val := by omega
  have hge1 : 16 + 9 * d.m + 3 * d.n + 3 * e.val + 1 =
      17 + 9 * d.m + 3 * d.n + 3 * e.val := by omega
  rw [heq1] at r0; rw [heq2] at r1; rw [heq3] at r2; rw [heq4] at r3
  rw [heq5] at r4; rw [heq6] at r5; rw [heq7] at r6; rw [heq8] at r7
  rw [hge0] at g0; rw [hge1] at g1
  rw [r0, r1, r2, r3, r4, r5, r6, r7, g0, g1]
  rfl

theorem demandEntry_exact (tapeLen : ℕ) (v : Fin d.n) :
    demandEntry (parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen)) v.val =
      ((d.demand v).toNat, (-d.demand v).toNat) := by
  rw [parseHdr_exact]
  have hs0 := circStream_eq d
  set s := Formalgo.Code.encode (Value := ℕ) d.sections
  have hsec2 : ∀ k < 2, read s (11 + 9 * d.m + 3 * v.val + k) =
      read (NetData.signed (d.demand v)) k := by
    intro k hk
    have hs2 : s = (((6 + d.K) :: (sec0Enc d ++ sec1Enc d)) ++ [d.n]) ++
        ((List.ofFn fun u => NetData.signed (d.demand u)).flatMap (fun r => r.length :: r) ++
          (sec3Enc d ++ sec4Enc d ++ sec5Enc d ++ secCircEnc d)) := by
      rw [hs0]; unfold sec2Enc; simp only [List.cons_append, List.append_assoc]; rfl
    have hp2 : (((6 + d.K) :: (sec0Enc d ++ sec1Enc d)) ++ [d.n]).length = 10 + 9 * d.m := by
      simp only [List.length_cons, List.length_nil, List.length_append, sec0Enc_len, sec1Enc_len]
      omega
    have hfl : ((List.ofFn fun u => NetData.signed (d.demand u)).flatMap
        (fun r => r.length :: r)).length = 3 * d.n := by
      rw [flatMap_const_len _ _ 3 (fun r hr => by
        obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hr; simp [NetData.signed]), List.length_ofFn]
    rw [hs2, read_append_right _ _ (by rw [hp2]; omega), hp2]
    have hsub : 11 + 9 * d.m + 3 * v.val + k - (10 + 9 * d.m) = 3 * v.val + (k + 1) := by omega
    rw [hsub, read_append_left _ _ (by rw [hfl]; have := v.isLt; omega)]
    rw [read_flatMap_const _ _ 3 (fun r hr => by
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hr; simp [NetData.signed])
      (by simp [v.isLt]) (by omega)]
    simp only [List.getElem_ofFn, Coordinates.read, List.getElem?_cons_succ]
  unfold demandEntry hdrM
  dsimp only
  have r0 := hsec2 0 (by omega)
  have r1 := hsec2 1 (by omega)
  simp only [Nat.add_zero] at r0
  rw [r0, r1]
  rfl

theorem blockEntry_exact (tapeLen : ℕ) (j : Fin d.J) :
    blockEntry (parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen)) j.val =
      (d.block j).val := by
  rw [parseHdr_exact]
  have hs0 := circStream_eq d
  set s := Formalgo.Code.encode (Value := ℕ) d.sections
  have hs5 : s = (((6 + d.K) :: (sec0Enc d ++ sec1Enc d ++ sec2Enc d ++ sec3Enc d ++ sec4Enc d)) ++
      [d.J]) ++
      ((List.ofFn fun i => [(d.block i).val]).flatMap (fun r => r.length :: r) ++
        secCircEnc d) := by
    rw [hs0]; unfold sec5Enc; simp only [List.cons_append, List.append_assoc]; rfl
  have hp5 : (((6 + d.K) :: (sec0Enc d ++ sec1Enc d ++ sec2Enc d ++ sec3Enc d ++ sec4Enc d)) ++
      [d.J]).length = 16 + 12 * d.m + 3 * d.n := by
    simp only [List.length_cons, List.length_nil, List.length_append, sec0Enc_len, sec1Enc_len,
      sec2Enc_len, sec3Enc_len, sec4Enc_len]
    omega
  have hfl : ((List.ofFn fun i => [(d.block i).val]).flatMap
      (fun r => r.length :: r)).length = 2 * d.J := by
    rw [flatMap_const_len _ _ 2 (fun r hr => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; simp), List.length_ofFn]
  unfold blockEntry hdrM hdrN
  dsimp only
  rw [hs5, read_append_right _ _ (by rw [hp5]; omega), hp5]
  have hsub : 17 + 12 * d.m + 3 * d.n + 2 * j.val - (16 + 12 * d.m + 3 * d.n) =
      2 * j.val + 1 := by omega
  rw [hsub, read_append_left _ _ (by rw [hfl]; have := j.isLt; omega)]
  rw [read_flatMap_const _ _ 2 (fun r hr => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; simp) (by simp [j.isLt]) (by omega)]
  simp only [List.getElem_ofFn, Coordinates.read, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some]

/-! ## 4. Exact Pass 4: ascending local ranks and block arity -/

def countBefore {J K : ℕ} (block : Fin J → Fin K) (k : ℕ) (B : Fin K) : ℕ :=
  (Finset.univ.filter fun i : Fin J => i.val < k ∧ block i = B).card

theorem countBefore_zero {J K : ℕ} (block : Fin J → Fin K) (B : Fin K) :
    countBefore block 0 B = 0 := by
  simp [countBefore]

theorem countBefore_succ {J K : ℕ} (block : Fin J → Fin K) (k : ℕ) (hk : k < J) (B : Fin K) :
    countBefore block (k + 1) B =
      countBefore block k B + if block ⟨k, hk⟩ = B then 1 else 0 := by
  unfold countBefore
  by_cases hB : block ⟨k, hk⟩ = B
  · rw [if_pos hB]
    have hset : (Finset.univ.filter fun i : Fin J => i.val < k + 1 ∧ block i = B) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin J => i.val < k ∧ block i = B) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hi, hbi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inr ⟨hlt, hbi⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, hbi⟩)
        · exact ⟨Nat.lt_succ_self k, hB⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hbi⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg hB]
    simp only [Nat.add_zero]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hi, hbi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ⟨hlt, hbi⟩
      · exfalso
        have hji : i = ⟨k, hk⟩ := Fin.ext heq
        exact hB (hji ▸ hbi)
    · intro ⟨hlt, hbi⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hbi⟩

theorem countBefore_full {J K : ℕ} (block : Fin J → Fin K) (B : Fin K) :
    countBefore block J B = (members block B).card := by
  unfold countBefore members
  congr 1
  ext i
  simp

theorem rankOf_lt {J K : ℕ} (block : Fin J → Fin K) (j : Fin J) :
    countBefore block j.val (block j) < (members block (block j)).card := by
  rw [← countBefore_full]
  unfold countBefore
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun i hi => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨i.isLt, hi.2⟩
  · have hj : j ∈ Finset.univ.filter (fun i : Fin J => i.val < J ∧ block i = block j) := by
      simp
    rw [← heq] at hj
    simp at hj

/-- The ascending local rank of `j` inside block `block j` agrees with `WordSpec.member`. -/
theorem member_countBefore {J K : ℕ} (block : Fin J → Fin K) (j : Fin J) :
    member block (block j) ⟨countBefore block j.val (block j), rankOf_lt block j⟩ = j := by
  let s := members block (block j)
  let e : Fin s.card ↪o Fin J := s.orderEmbOfFin rfl
  have hj_mem : j ∈ s := by simp [s, members]
  have hrange : Set.range e = (s : Set (Fin J)) := Finset.range_orderEmbOfFin s rfl
  obtain ⟨t, ht⟩ : ∃ t : Fin s.card, e t = j := by
    have : j ∈ Set.range e := by rw [hrange]; exact hj_mem
    exact this
  suffices hval : t.val = countBefore block j.val (block j) by
    change e ⟨countBefore block j.val (block j), _⟩ = j
    have : (⟨countBefore block j.val (block j), rankOf_lt block j⟩ : Fin s.card) = t :=
      Fin.ext hval.symm
    rw [this, ht]
  have hbij : Finset.univ.filter (fun i : Fin J => i.val < j.val ∧ block i = block j) =
      (Finset.univ.filter (fun u : Fin s.card => u.val < t.val)).image e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨hlt, hbi⟩
      have hi_mem : i ∈ s := by simp [s, members, hbi]
      have : i ∈ Set.range e := by rw [hrange]; exact hi_mem
      obtain ⟨u, hu⟩ := this
      refine ⟨u, ?_, hu⟩
      have hlt' : e u < e t := by rw [hu, ht]; exact hlt
      exact (e.lt_iff_lt).mp hlt'
    · rintro ⟨u, hu, rfl⟩
      have hmem : e u ∈ s := by
        have : e u ∈ Set.range e := ⟨u, rfl⟩
        rw [hrange] at this
        exact this
      simp only [s, members, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hlt' : e u < e t := e.lt_iff_lt.mpr hu
      rw [ht] at hlt'
      exact ⟨hlt', hmem⟩
  unfold countBefore
  rw [hbij, Finset.card_image_of_injective _ e.injective]
  have hcard : (Finset.univ.filter (fun u : Fin s.card => u.val < t.val)).card = t.val := by
    have hset : (Finset.univ.filter (fun u : Fin s.card => u.val < t.val)).image Fin.val =
        Finset.range t.val := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hk; exact ⟨⟨k, hk.trans t.isLt⟩, hk, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hset, Finset.card_range]
  exact hcard.symm

theorem rankFold_exact {J K : ℕ} (block : Fin J → Fin K) :
    let blocks := List.ofFn fun j : Fin J => (block j).val
    let counts0 := (List.range K).map (zeroNatEntry K)
    let ranks0 := (List.range J).map (zeroNatEntry J)
    let res := (List.range J).foldl (rankStep (J, blocks)) (1, counts0, ranks0)
    res.1 = blockArity block ∧
    res.2.2.length = J ∧
    ∀ j : Fin J, read res.2.2 j.val = countBefore block j.val (block j) := by
  intro blocks counts0 ranks0
  suffices h : ∀ k ≤ J,
      let st := (List.range k).foldl (rankStep (J, blocks)) (1, counts0, ranks0)
      st.1 = max 1 (Finset.univ.sup fun B : Fin K => countBefore block k B) ∧
      st.2.1.length = K ∧
      (∀ B : Fin K, read st.2.1 B.val = countBefore block k B) ∧
      st.2.2.length = J ∧
      (∀ j : Fin J, j.val < k → read st.2.2 j.val = countBefore block j.val (block j)) by
    obtain ⟨ha, _, _, hrl, hrk⟩ := h J le_rfl
    refine ⟨?_, hrl, fun j => hrk j j.isLt⟩
    rw [ha]
    unfold blockArity
    congr 1
    exact Finset.sup_congr rfl (fun B _ => countBefore_full block B)
  intro k hk
  induction k with
  | zero =>
    refine ⟨?_, by simp [counts0], fun B => ?_, by simp [ranks0], fun j hj => by omega⟩
    · simp [countBefore_zero]
    · simp [counts0, Coordinates.read, B.isLt, zeroNatEntry, countBefore_zero]
  | succ k ih =>
    obtain ⟨ha, hcl, hcr, hrl, hrk⟩ := ih (Nat.le_of_succ_le hk)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range k).foldl (rankStep (J, blocks)) (1, counts0, ranks0)
    set j0 : Fin J := ⟨k, hk⟩
    have hblk : read blocks k = (block j0).val := by
      have hk' : k < J := hk
      simp [blocks, Coordinates.read, hk', j0]
    unfold rankStep
    dsimp only
    rw [hblk, hcr (block j0)]
    refine ⟨?_, by simp [hcl], fun B => ?_, by simp [hrl], fun j hj => ?_⟩
    · rw [ha]
      apply le_antisymm
      · refine max_le ?_ ?_
        · refine max_le (le_max_left _ _) ?_
          refine (Finset.sup_le fun B _ => ?_).trans (le_max_right _ _)
          refine le_trans ?_ (Finset.le_sup (f := fun B => countBefore block (k + 1) B)
            (Finset.mem_univ B))
          rw [countBefore_succ block k hk B]
          omega
        · refine le_trans ?_ (le_max_right _ _)
          refine le_trans ?_ (Finset.le_sup (f := fun B => countBefore block (k + 1) B)
            (Finset.mem_univ (block j0)))
          rw [countBefore_succ block k hk (block j0), if_pos rfl]
      · refine max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_
        refine Finset.sup_le fun B _ => ?_
        rw [countBefore_succ block k hk B]
        by_cases hB : block j0 = B
        · subst hB
          rw [if_pos rfl]
          exact le_max_right _ _
        · rw [if_neg hB, Nat.add_zero]
          exact (Finset.le_sup (f := fun B => countBefore block k B) (Finset.mem_univ B)).trans
            ((le_max_right _ _).trans (le_max_left _ _))
    · rw [countBefore_succ block k hk B]
      by_cases hB : block j0 = B
      · subst hB
        rw [if_pos rfl, read_eq_getElem _ (by simp [hcl, (block j0).isLt]),
          List.getElem_set_self]
      · rw [if_neg hB, Nat.add_zero]
        have hne : (block j0).val ≠ B.val := fun h => hB (Fin.ext h)
        rw [read_eq_getElem _ (by simp [hcl, B.isLt]), List.getElem_set_ne hne]
        simpa [read_eq_getElem _ (by rw [hcl]; exact B.isLt)] using hcr B
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hne : k ≠ j.val := by omega
        rw [read_eq_getElem _ (by simp [hrl, j.isLt]), List.getElem_set_ne hne]
        simpa [read_eq_getElem _ (by rw [hrl]; exact j.isLt)] using hrk j hlt
      · have hj0 : j = j0 := Fin.ext heq
        subst hj0
        rw [read_eq_getElem _ (by simp [hrl]), List.getElem_set_self]

/-! ## 5. Exact Pass 5: circuit directory, total gates, and max circuit size -/

def blockOffset (d : CircData) (b : ℕ) : ℕ :=
  ((List.range b).map fun i => if hi : i < d.K then (d.cost ⟨i, hi⟩).circuit.size else 0).sum

def blockPos (d : CircData) (b : ℕ) : ℕ :=
  16 + 12 * d.m + 3 * d.n + 2 * d.J + 3 * b + 4 * blockOffset d b

theorem blockOffset_zero (d : CircData) : blockOffset d 0 = 0 := rfl

theorem blockOffset_succ (d : CircData) {b : ℕ} (hb : b < d.K) :
    blockOffset d (b + 1) = blockOffset d b + (d.cost ⟨b, hb⟩).circuit.size := by
  unfold blockOffset
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    dif_pos hb]

theorem blockOffset_le_mul (d : CircData) (b : ℕ) (hb : b ≤ d.K) :
    blockOffset d b ≤ b * d.size := by
  induction b with
  | zero => simp [blockOffset_zero]
  | succ b ih =>
    rw [blockOffset_succ d hb]
    have hsz : (d.cost ⟨b, hb⟩).circuit.size ≤ d.size :=
      Finset.le_sup (f := fun B : Fin d.K => (d.cost B).circuit.size)
        (Finset.mem_univ (⟨b, hb⟩ : Fin d.K))
    have hih := ih (Nat.le_of_succ_le hb)
    rw [Nat.succ_mul]
    omega

theorem blockEnc_prefix_len (d : CircData) (b : ℕ) (hb : b ≤ d.K) :
    ((List.ofFn (circTableEnc d)).take b).flatten.length = 3 * b + 4 * blockOffset d b := by
  induction b with
  | zero => simp [blockOffset_zero]
  | succ b ih =>
    have htake : (List.ofFn (circTableEnc d)).take (b + 1) =
        (List.ofFn (circTableEnc d)).take b ++ [circTableEnc d ⟨b, hb⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.flatten_append, List.length_append, ih (Nat.le_of_succ_le hb),
      List.flatten_singleton, circTableEnc_len, blockOffset_succ d hb]
    omega

theorem read_circTable (d : CircData) (B : Fin d.K) (off : ℕ)
    (hoff : off < (circTableEnc d B).length) :
    read (Formalgo.Code.encode (Value := ℕ) d.sections) (blockPos d B.val + off) =
      read (circTableEnc d B) off := by
  rw [circStream_split]
  have hsplit : secCircEnc d =
      ((List.ofFn (circTableEnc d)).take B.val).flatten ++
      (circTableEnc d B ++
      ((List.ofFn (circTableEnc d)).drop (B.val + 1)).flatten) := by
    unfold secCircEnc
    have h1 : List.ofFn (circTableEnc d) =
        (List.ofFn (circTableEnc d)).take B.val ++
        (circTableEnc d B :: (List.ofFn (circTableEnc d)).drop (B.val + 1)) := by
      have h := List.take_append_drop B.val (List.ofFn (circTableEnc d))
      rw [List.drop_eq_getElem_cons (by simp [B.isLt]), List.getElem_ofFn] at h
      exact h.symm
    conv_lhs => rw [h1]
    simp only [List.flatten_append, List.flatten_cons]
  rw [hsplit, ← List.append_assoc]
  have hpre : (prefixEnc d ++ ((List.ofFn (circTableEnc d)).take B.val).flatten).length =
      blockPos d B.val := by
    rw [List.length_append, prefixEnc_len, blockEnc_prefix_len d B.val B.isLt.le]
    unfold blockPos; omega
  rw [read_append_right _ _ (by rw [hpre]; omega), hpre]
  have hsub : blockPos d B.val + off - blockPos d B.val = off := by omega
  rw [hsub, read_append_left _ _ hoff]

theorem dirFold_exact (d : CircData) (tapeLen : ℕ) :
    let z := parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen)
    let dir0 := (List.range d.K).map (zeroDirEntry d.K)
    let res := (List.range d.K).foldl (dirStep z) ((circuitPos0 z.2, 0, 0), dir0)
    res.1.1 = blockPos d d.K ∧
    res.1.2.1 = blockOffset d d.K ∧
    res.1.2.2 = d.size ∧
    res.2.length = d.K ∧
    ∀ B : Fin d.K, read res.2 B.val =
      (blockOffset d B.val, (d.cost B).circuit.size, (d.cost B).circuit.out.val) := by
  intro z dir0
  have hz : z = ((Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen),
      ((d.n, d.m, d.J, d.K), (d.U, d.eps, d.delta), tapeLen)) := parseHdr_exact d tapeLen
  suffices h : ∀ b ≤ d.K,
      let st := (List.range b).foldl (dirStep z) ((circuitPos0 z.2, 0, 0), dir0)
      st.1.1 = blockPos d b ∧
      st.1.2.1 = blockOffset d b ∧
      st.1.2.2 = (Finset.univ.filter fun B : Fin d.K => B.val < b).sup
        (fun B => (d.cost B).circuit.size) ∧
      st.2.length = d.K ∧
      ∀ B : Fin d.K, B.val < b → read st.2 B.val =
        (blockOffset d B.val, (d.cost B).circuit.size, (d.cost B).circuit.out.val) by
    obtain ⟨hp, ht, hm, hl, hd⟩ := h d.K le_rfl
    refine ⟨hp, ht, ?_, hl, fun B => hd B B.isLt⟩
    rw [hm]
    unfold CircData.size
    congr 1
    ext B; simp
  intro b hb
  induction b with
  | zero =>
    refine ⟨?_, rfl, by simp, by simp [dir0], fun B hB => by omega⟩
    rw [hz]; unfold circuitPos0 blockPos blockOffset hdrM hdrN hdrJ; simp
  | succ b ih =>
    obtain ⟨hp, ht, hm, hl, hd⟩ := ih (Nat.le_of_succ_le hb)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range b).foldl (dirStep z) ((circuitPos0 z.2, 0, 0), dir0)
    set B0 : Fin d.K := ⟨b, hb⟩
    have hsz : read z.1.1 st.1.1 - 1 = (d.cost B0).circuit.size := by
      rw [hz, hp]
      have hr := read_circTable d B0 0 (by rw [circTableEnc_len]; omega)
      simp only [Nat.add_zero, circTableEnc] at hr
      rw [hr]
      simp [Coordinates.read]
    have hout : read z.1.1 (st.1.1 + 2) = (d.cost B0).circuit.out.val := by
      rw [hz, hp]
      have hr := read_circTable d B0 2 (by rw [circTableEnc_len]; omega)
      simpa [circTableEnc, Coordinates.read] using hr
    unfold dirStep
    dsimp only
    rw [hsz, hout, hp, ht, hm]
    refine ⟨?_, ?_, ?_, by simp [hl], fun B hB => ?_⟩
    · unfold blockPos; rw [blockOffset_succ d hb]; dsimp only [B0]; omega
    · exact (blockOffset_succ d hb).symm
    · have hset : (Finset.univ.filter fun B : Fin d.K => B.val < b + 1) =
          insert B0 (Finset.univ.filter fun B : Fin d.K => B.val < b) := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self b
          · exact Nat.lt_succ_of_lt hlt
      rw [hset, Finset.sup_insert, max_comm]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hB with hlt | heq
      · have hne : b ≠ B.val := by omega
        rw [read_eq_getElem _ (by simp [hl, B.isLt]), List.getElem_set_ne hne]
        simpa [read_eq_getElem _ (by rw [hl]; exact B.isLt)] using hd B hlt
      · have hB0 : B = B0 := Fin.ext heq
        subst hB0
        rw [read_eq_getElem _ (by simp [hl]), List.getElem_set_self]

/-- Immediate cost bound of `frontRegion` on any `x : CircInput` in terms of
`PublicInput.size x`. -/
theorem frontRegion_cost_circ (x : CircInput) (tapeLen : ℕ) :
    frontRegion.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen) ≤
      120 * (PublicInput.size x + 1) := by
  set d := x.1
  have hcost := frontRegion_cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen)
  have hhdr : parseHdr (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen) =
      ((Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen),
       ((d.n, d.m, d.J, d.K), (d.U, d.eps, d.delta), tapeLen)) := parseHdr_exact d tapeLen
  have hdir := dirFold_exact d tapeLen
  have htot : ((List.range d.K).foldl (dirStep
      (parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen)))
      ((circuitPos0 (parseHdr (Formalgo.Code.encode (Value := ℕ) d.sections, tapeLen)).2, 0, 0),
       (List.range d.K).map (zeroDirEntry d.K))).1.2.1 = blockOffset d d.K := hdir.2.1
  have hoff : blockOffset d d.K ≤ d.K * d.size := blockOffset_le_mul d d.K le_rfl
  have hJ : d.J ≤ d.m := by
    have := Fintype.card_le_of_surjective d.group x.2.onto
    simpa using this
  have hsz : d.n + d.m + d.J + d.K + d.K * d.size + 1 ≤ 2 * PublicInput.size x + 1 := by
    change _ ≤ 2 * solverSize d.n d.m d.K (blockArity d.block)
      (d.size + blockArity d.block + 1) d.degree d.U d.eps + 1
    unfold solverSize
    have hk : 1 ≤ blockArity d.block := le_max_left _ _
    have hdeg : 1 ≤ d.degree := le_max_left _ _
    have hsq : 1 ≤ Nat.sqrt (d.U / d.eps) + 1 := Nat.succ_pos _
    have h1 : 1 ≤ blockArity d.block ^ 2 *
        (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) := by
      have ha2 : 1 ≤ blockArity d.block ^ 2 := Nat.one_le_pow _ _ hk
      exact Nat.mul_pos ha2 (by omega)
    have hm_le : d.m ≤ d.m * blockArity d.block ^ 2 *
        (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ h1
    have hK_le : d.K + d.K * d.size ≤ d.K * (1 + (d.size + blockArity d.block + 1)) := by
      have : d.K + d.K * d.size = d.K * (1 + d.size) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (by omega)
    have hbase : d.n + d.m + d.K + d.K * d.size + 1 ≤
        (d.n + d.m * blockArity d.block ^ 2 *
          (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) +
          d.K * (1 + (d.size + blockArity d.block + 1)) + 1) := by omega
    have hmul : (d.n + d.m * blockArity d.block ^ 2 *
          (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) +
          d.K * (1 + (d.size + blockArity d.block + 1)) + 1) ≤
        (d.n + d.m * blockArity d.block ^ 2 *
          (blockArity d.block ^ 2 + (d.size + blockArity d.block + 1)) +
          d.K * (1 + (d.size + blockArity d.block + 1)) + 1) * d.degree *
          (Nat.sqrt (d.U / d.eps) + 1) := by
      rw [Nat.mul_assoc _ d.degree]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hdeg hsq)
    omega
  have hK : hdrK (parseHdr (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
      tapeLen)).2 = d.K := by rw [hhdr]; rfl
  refine hcost.trans ?_
  change 28 * (hdrN (parseHdr _).2 + hdrM (parseHdr _).2 + hdrJ (parseHdr _).2 +
    hdrK (parseHdr _).2 + ((List.range _).foldl (dirStep _) _).1.2.1 + 1) + 80 ≤ _
  rw [hK]
  have hn : hdrN (parseHdr (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
      tapeLen)).2 = d.n := by rw [hhdr]; rfl
  have hm : hdrM (parseHdr (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
      tapeLen)).2 = d.m := by rw [hhdr]; rfl
  have hJ' : hdrJ (parseHdr (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
      tapeLen)).2 = d.J := by rw [hhdr]; rfl
  rw [hn, hm, hJ']
  have htot' : ((List.range d.K).foldl (dirStep
      (parseHdr (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), tapeLen)))
      ((circuitPos0 (parseHdr (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
          tapeLen)).2, 0, 0),
       (List.range d.K).map (zeroDirEntry d.K))).1.2.1 = blockOffset d d.K := htot
  rw [htot']
  omega

end CircStream

end BlockFlow.Word.Program.CircFront
