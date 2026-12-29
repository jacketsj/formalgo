import BlockFlow.Word.Program.Core.SeedPoly
import BlockFlow.MaxFlow.Public.WriteBits
import BlockFlow.MaxFlow.Public.ReadScan
import Engine.PlanAllocation
import Engine.Tabulate
import MachineKit.Wide.Seed
import MachineKit.Wide.Output

/-!
# WP6 Core helper: generic 6-slot wide bank writer, payload flatteners, and Stage 1/2 bank readers

1. **`writeSeedBankRegion`**: writes the exact binary bank `MachineKit.Wide.seed L T (installPowExps e payload)`
   in `O((L + 1)^2 * (T + 1))` small-word steps, installing the 6 exact powers of two
   `2^ell, 2^unit, 2^kappaBits, 2^capExp, 2^hierWidthExp, 2^floorExp` at payload indices
   `{4, 5, 6, 9, 11, 13}` solely via digit-index equality (Protocol Rule 6).
2. **`stage1PayloadRegion` & `stage2PayloadRegion`**: linear-time small-word flatteners of
   `WideStage1Raw` and `WideStage2Raw` into `List ℕ` agreeing with `Code.encode`.
3. **`readStage1Region` & `readStage2Region`**: reuse `BlockFlow.MaxFlow.Public.Read.scanRegion`
   directly and parse `Stage1Output` and `WordSpec.Output` in `O((L + 1) * count)` time,
   with exact physical tape recovery theorems.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.CoreWideBank

open Engine Engine.Wide Engine.FixedGrid MachineKit.Control MachineKit.Wide Formalgo Formalgo.Lib.IR
open BlockFlow.Word BlockFlow.Word.Program BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.MaxFlow.Public

/-! ## 1. Generic 6-slot wide bank writer -/

/-- Input to the generic 6-slot wide bank writer: `((L, T), powExps, payload)`. -/
abbrev SeedBankInput := (ℕ × ℕ) × PowExps × List ℕ

def sbL (x : SeedBankInput) : ℕ := x.1.1
def sbT (x : SeedBankInput) : ℕ := x.1.2
def sbExps (x : SeedBankInput) : PowExps := x.2.1
def sbPayload (x : SeedBankInput) : List ℕ := x.2.2
def sbSize (x : SeedBankInput) : ℕ := (16 + sbT x + sbT x) * sbL x

/-- Which power-of-2 slot (if any) occupies payload index `i` (0 = none, 1..6 = the 6 slots). -/
def powTag (i : ℕ) : ℕ :=
  if i = 4 then 1
  else if i = 5 then 2
  else if i = 6 then 3
  else if i = 9 then 4
  else if i = 11 then 5
  else if i = 13 then 6
  else 0

/-- Extract the exponent for a given `powTag` from `PowExps`. -/
def powExpAt (e : PowExps) (i : ℕ) : ℕ :=
  if i = 4 then e.1.1
  else if i = 5 then e.1.2.1
  else if i = 6 then e.1.2.2
  else if i = 9 then e.2.1
  else if i = 11 then e.2.2.1
  else e.2.2.2

/-- Mathematical payload obtained by replacing indices `{4, 5, 6, 9, 11, 13}` (when in bounds)
with `2 ^ powExpAt e i`. -/
def installPowExps (e : PowExps) (payload : List ℕ) : List ℕ :=
  Coordinates.tabulate payload.length (fun i =>
    if powTag i = 0 then Coordinates.read payload i else 2 ^ powExpAt e i)

theorem installPowExps_length (e : PowExps) (payload : List ℕ) :
    (installPowExps e payload).length = payload.length :=
  Coordinates.length_tabulate _ _

theorem installPowExps_read (e : PowExps) (payload : List ℕ) (i : ℕ) (hi : i < payload.length) :
    Coordinates.read (installPowExps e payload) i =
      if powTag i = 0 then Coordinates.read payload i else 2 ^ powExpAt e i := by
  unfold installPowExps
  exact Coordinates.read_tabulate _ hi

def sbActive (x : SeedBankInput) (s : ℕ) : Prop :=
  19 ≤ s ∧ s < 16 + sbT x ∧ (s - 19) / 3 < (sbPayload x).length

instance (x : SeedBankInput) (s : ℕ) : Decidable (sbActive x s) := by
  unfold sbActive; infer_instance

def sbPowWord (x : SeedBankInput) (s : ℕ) : Prop :=
  sbActive x s ∧ (s - 19) % 3 = 1 ∧ powTag ((s - 19) / 3) ≠ 0

instance (x : SeedBankInput) (s : ℕ) : Decidable (sbPowWord x s) := by
  unfold sbPowWord; infer_instance

def sbScalarWord (x : SeedBankInput) (s : ℕ) : ℕ :=
  if sbActive x s then
    let j := (s - 19) % 3
    if j = 0 then 1
    else if j = 1 then Coordinates.read (sbPayload x) ((s - 19) / 3)
    else 0
  else 0

theorem sbSeed_word (x : SeedBankInput) (s : ℕ) :
    seedValue (sbT x) (installPowExps (sbExps x) (sbPayload x)) s =
      if sbPowWord x s then 2 ^ powExpAt (sbExps x) ((s - 19) / 3) else sbScalarWord x s := by
  let i := (s - 19) / 3
  let j := (s - 19) % 3
  have hpow_neg (h : ¬sbActive x s) : ¬sbPowWord x s := fun hp => h hp.1
  by_cases hr : s < 16
  · have hn : ¬sbActive x s := fun ha => by have := ha.1; omega
    rw [if_neg (hpow_neg hn)]
    simp [seedValue, hr, sbScalarWord, hn]
  · by_cases ht : s < 16 + sbT x
    · unfold seedValue
      rw [if_neg hr, if_pos ht]
      by_cases hh : s < 19
      · have hn : ¬sbActive x s := fun ha => by have := ha.1; omega
        rw [if_neg (hpow_neg hn)]
        simp only [sbScalarWord, if_neg hn]
        change Coordinates.read (inputTapeWords (installPowExps (sbExps x) (sbPayload x))) (s - 16) = 0
        unfold inputTapeWords Coordinates.read
        rw [List.getElem?_append_left (by simp; omega)]
        have he : s - 16 = 0 ∨ s - 16 = 1 ∨ s - 16 = 2 := by omega
        rcases he with h | h | h <;> rw [h] <;> rfl
      · have he : s - 16 = 3 + 3 * i + j := by
          have hm := Nat.mod_add_div (s - 19) 3
          dsimp only [i, j]; omega
        by_cases hi : i < (sbPayload x).length
        · have ha : sbActive x s := ⟨by omega, ht, hi⟩
          have hi' : i < (installPowExps (sbExps x) (sbPayload x)).length := by
            rw [installPowExps_length]; exact hi
          obtain ⟨h0, h1, h2⟩ := initial_packet (installPowExps (sbExps x) (sbPayload x)) i hi'
          rw [he]
          have hread : (installPowExps (sbExps x) (sbPayload x))[i] =
              Coordinates.read (installPowExps (sbExps x) (sbPayload x)) i := by
            simp [Coordinates.read, List.getElem?_eq_getElem hi']
          have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by dsimp only [j]; omega
          rcases hj' with hz | hz | hz
          · have hn : ¬sbPowWord x s := fun hp => by have : j = 1 := hp.2.1; omega
            rw [if_neg hn, hz, Nat.add_zero, h0]
            unfold sbScalarWord
            simp [ha, show (s - 19) % 3 = 0 from hz]
          · rw [hz, h1, hread, installPowExps_read _ _ _ hi]
            by_cases htag : powTag i = 0
            · have hn : ¬sbPowWord x s := fun hp => hp.2.2 htag
              rw [if_pos htag, if_neg hn]
              unfold sbScalarWord
              simp [ha, show (s - 19) % 3 = 1 from hz, i]
            · have hp : sbPowWord x s := ⟨ha, hz, htag⟩
              rw [if_neg htag, if_pos hp]
          · have hn : ¬sbPowWord x s := fun hp => by have : j = 1 := hp.2.1; omega
            rw [if_neg hn, hz, h2]
            unfold sbScalarWord
            simp [ha, show (s - 19) % 3 = 2 from hz]
        · have hn : ¬sbActive x s := fun ha => hi ha.2.2
          rw [if_neg (hpow_neg hn)]
          simp only [sbScalarWord, if_neg hn]
          exact initial_tape_zero _ (by rw [installPowExps_length, he]; omega)
    · have hn : ¬sbActive x s := fun ha => ht ha.2.1
      rw [if_neg (hpow_neg hn)]
      simp [seedValue, hr, ht, sbScalarWord, hn]

abbrev SBVisit := SeedBankInput × ℕ

def sbSlot (v : SBVisit) : ℕ := v.2 / sbL v.1
def sbDigit (v : SBVisit) : ℕ := v.2 % sbL v.1

def sbSelector (v : SBVisit) : ℕ :=
  let s := sbSlot v
  if sbPowWord v.1 s then
    (if sbDigit v = powExpAt (sbExps v.1) ((s - 19) / 3) then 2 else 1)
  else 0

def sbVisitPrepare (v : SBVisit) : (ℕ × ℕ) × ℕ :=
  ((sbDigit v, sbScalarWord v.1 (sbSlot v)), sbSelector v)

def sbFinishCell (z : ℕ × ℕ) : ℕ := if z.2 = 0 then z.1 % 2 else z.2 - 1

def sbCell (x : SeedBankInput) (i : ℕ) : ℕ :=
  sbFinishCell (Write.quotient (sbScalarWord x (sbSlot (x, i))) (sbDigit (x, i)), sbSelector (x, i))

def sbVisitPlan : Algorithm (fun v : SBVisit => sbCell v.1 v.2) :=
  (((Algorithm.rangeFold (fun (q : ℕ) (_ : ℕ) => q / 2)).first ℕ).prepare sbVisitPrepare).map
    sbFinishCell

theorem sbVisit_cost (v : SBVisit) : sbVisitPlan.cost v = 2 * sbDigit v + 6 := by
  change 1 + (2 * sbDigit v + 3 + 1) + 1 = _
  omega

def writeSeedBank (x : SeedBankInput) : List ℕ := (List.range (sbSize x)).map (sbCell x)

def writeSeedBankPlan : Algorithm writeSeedBank :=
  Algorithm.tabulate sbSize sbCell sbVisitPlan

def writeSeedBankWork (x : SeedBankInput) : ℕ := sbSize x * (2 * sbL x + 12) + 5

theorem writeSeedBank_cost (x : SeedBankInput) :
    writeSeedBankPlan.cost x ≤ writeSeedBankWork x := by
  change ((List.range (sbSize x)).map (fun i => sbVisitPlan.cost (x, i) + 5)).sum + sbSize x + 5 ≤ _
  have hs : ((List.range (sbSize x)).map (fun i => sbVisitPlan.cost (x, i) + 5)).sum ≤
      sbSize x * (2 * sbL x + 11) := by
    calc
      _ ≤ ((List.range (sbSize x)).map (fun _ => 2 * sbL x + 11)).sum := by
        apply List.sum_le_sum
        intro i hi
        have hi' := List.mem_range.mp hi
        have hL : 0 < sbL x := by
          by_contra! hn
          have hz : sbL x = 0 := by omega
          simp [sbSize, hz] at hi'
        have hd : sbDigit (x, i) < sbL x := Nat.mod_lt _ hL
        rw [sbVisit_cost]
        omega
      _ = _ := by simp [List.map_const']
  unfold writeSeedBankWork
  rw [Nat.mul_add _ _ 12, Nat.mul_add _ _ 11] at *
  omega

instance : Growth writeSeedBankWork := by
  unfold writeSeedBankWork sbSize sbL sbT; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 4000000 in
noncomputable def writeSeedBankRegion : VerifiedRegion writeSeedBank :=
  verified_bounded(writeSeedBankPlan, writeSeedBankWork, writeSeedBank_cost)

theorem writeSeedBank_cost_le (x : SeedBankInput) :
    writeSeedBankRegion.plan.cost x ≤ 300 * (sbL x + 1) ^ 2 * (sbT x + 1) + 5 := by
  change writeSeedBankWork x ≤ _
  unfold writeSeedBankWork sbSize
  have h1 : (16 + sbT x + sbT x) ≤ 16 * (sbT x + 1) := by omega
  have h2 : sbL x * (2 * sbL x + 12) ≤ 12 * (sbL x + 1) ^ 2 := by nlinarith only
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : 16 * (sbT x + 1) * (12 * (sbL x + 1) ^ 2) = 192 * (sbL x + 1) ^ 2 * (sbT x + 1) := by ring
  rw [h4] at h3
  have h5 : (16 + sbT x + sbT x) * sbL x * (2 * sbL x + 12) =
      (16 + sbT x + sbT x) * (sbL x * (2 * sbL x + 12)) := Nat.mul_assoc _ _ _
  have h6 : 192 * (sbL x + 1) ^ 2 * (sbT x + 1) ≤ 300 * (sbL x + 1) ^ 2 * (sbT x + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  omega

theorem sbCell_exact (x : SeedBankInput) (i : ℕ) (hL : 0 < sbL x) :
    sbCell x i = Coordinates.read
      (Bits.encode (sbL x)
        (seedValue (sbT x) (installPowExps (sbExps x) (sbPayload x)) (sbSlot (x, i))))
      (sbDigit (x, i)) := by
  have hd : sbDigit (x, i) < sbL x := Nat.mod_lt _ hL
  rw [Write.encode_digit _ _ _ hd, sbSeed_word]
  by_cases hp : sbPowWord x (sbSlot (x, i))
  · rw [if_pos hp, Write.power_digit]
    unfold sbCell sbSelector sbFinishCell
    rw [if_pos hp]
    by_cases h : sbDigit (x, i) = powExpAt (sbExps x) ((sbSlot (x, i) - 19) / 3) <;> simp [h]
  · rw [if_neg hp]
    unfold sbCell sbSelector sbFinishCell
    rw [if_neg hp]
    rfl

theorem writeSeedBank_exact (x : SeedBankInput) :
    writeSeedBank x = seed (sbL x) (sbT x) (installPowExps (sbExps x) (sbPayload x)) := by
  apply List.ext_getElem
  · simp [writeSeedBank, seed_length, sbSize]
  · intro i hi hj
    let l := sbL x
    let t := sbT x
    let n := 16 + t + t
    have hi' : i < n * l := by simpa [writeSeedBank, sbSize, l, t, n] using hi
    have hl : 0 < l := by
      by_contra! hn
      have hz : l = 0 := by omega
      simp [hz] at hi'
    let s := sbSlot (x, i)
    let d := sbDigit (x, i)
    have hs : s < n := (Nat.div_lt_iff_lt_mul hl).2 hi'
    have hd : d < l := Nat.mod_lt _ hl
    have he : s * l + d = i := by
      change (i / l) * l + i % l = i
      have hh := Nat.mod_add_div i l
      rw [Nat.mul_comm]
      omega
    let f := seedValue t (installPowExps (sbExps x) (sbPayload x))
    have hslice := packBits_slice l n f hs
    have hread := congrArg (fun ys : List ℕ => Coordinates.read ys d) hslice
    change Coordinates.read (((packBits l n f).drop (s * l)).take l) d =
      Coordinates.read (Bits.encode l (f s)) d at hread
    unfold Coordinates.read at hread
    rw [List.getElem?_take_of_lt hd, List.getElem?_drop, he] at hread
    change (seed l t (installPowExps (sbExps x) (sbPayload x)))[i]?.getD 0 =
      Coordinates.read (Bits.encode l (f s)) d at hread
    rw [List.getElem?_eq_getElem hj] at hread
    simp only [Option.getD_some] at hread
    change (writeSeedBank x)[i] = (seed l t (installPowExps (sbExps x) (sbPayload x)))[i]
    simp only [writeSeedBank, List.getElem_map, List.getElem_range]
    exact (sbCell_exact x i hl).trans hread.symm

/-! ## 2. Flat `Code.encode` helpers & Stage 1 / Stage 2 payload builders -/

def seedAt (w : WideSeeds) (i : ℕ) : ℕ :=
  if i = 0 then w.1.1
  else if i = 1 then w.1.2.1
  else if i = 2 then w.1.2.2.1
  else if i = 3 then w.1.2.2.2
  else if i = 4 then w.2.1.1
  else if i = 5 then w.2.1.2.1
  else if i = 6 then w.2.1.2.2
  else if i = 7 then w.2.2.1.1
  else if i = 8 then w.2.2.1.2.1
  else if i = 9 then w.2.2.1.2.2
  else if i = 10 then w.2.2.2.1.1
  else if i = 11 then w.2.2.2.1.2.1
  else if i = 12 then w.2.2.2.1.2.2
  else if i = 13 then w.2.2.2.2.1
  else if i = 14 then w.2.2.2.2.2.1
  else w.2.2.2.2.2.2

theorem code_wideSeeds (w : WideSeeds) :
    Code.encode (Value := ℕ) w =
      [w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2,
       w.2.1.1, w.2.1.2.1, w.2.1.2.2,
       w.2.2.1.1, w.2.2.1.2.1, w.2.2.1.2.2,
       w.2.2.2.1.1, w.2.2.2.1.2.1, w.2.2.2.1.2.2,
       w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2] := by
  rcases w with ⟨⟨a0, a1, a2, a3⟩, ⟨a4, a5, a6⟩, ⟨a7, a8, a9⟩, ⟨a10, a11, a12⟩, ⟨a13, a14, a15⟩⟩
  rfl

theorem code_wideSeeds_length (w : WideSeeds) : (Code.encode (Value := ℕ) w).length = 16 := by
  rw [code_wideSeeds]; rfl

theorem code_wideSeeds_read (w : WideSeeds) (i : ℕ) (hi : i < 16) :
    Coordinates.read (Code.encode (Value := ℕ) w) i = seedAt w i := by
  rw [code_wideSeeds]
  interval_cases i <;> rfl

theorem code_list_nat (xs : List ℕ) :
    Code.encode (Value := ℕ) xs = xs.length :: xs := by
  change xs.length :: (xs.flatMap (fun a => [a])) = _
  simp

def flatParts (ps : List Parts) : List ℕ := ps.flatMap (fun p => [p.1, p.2])

theorem flatParts_length (ps : List Parts) : (flatParts ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [flatParts, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢; omega

theorem flatParts_read (ps : List Parts) (k : ℕ) (hk : k < 2 * ps.length) :
    Coordinates.read (flatParts ps) k =
      if k % 2 = 0 then (Coordinates.read ps (k / 2)).1 else (Coordinates.read ps (k / 2)).2 := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
    simp only [flatParts, List.flatMap_cons, List.cons_append, List.nil_append]
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk' : k < 2 * ps.length := by simp at hk; omega
      have h1 : Coordinates.read (p.1 :: p.2 :: flatParts ps) (k + 2) =
          Coordinates.read (flatParts ps) k := rfl
      change Coordinates.read (p.1 :: p.2 :: flatParts ps) (k + 2) = _
      rw [h1, ih k hk']
      have hmod : (k + 2) % 2 = k % 2 := by omega
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [hmod, hdiv]
      rfl

theorem code_list_parts (ps : List Parts) :
    Code.encode (Value := ℕ) ps = ps.length :: flatParts ps := rfl

/-- Stage 1 wide raw input: `WideSeeds` first so power-of-2 slots sit at indices `{4,5,6,9,11,13}`! -/
abbrev WideStage1Raw := WideSeeds × List ℕ × List ℕ

/-- Stage 2 wide raw input: `WideSeeds` first so power-of-2 slots sit at indices `{4,5,6,9,11,13}`! -/
abbrev WideStage2Raw := WideSeeds × List ℕ × ℕ × List Parts × List Parts

def stage1PayloadLen (z : WideStage1Raw) : ℕ := 18 + z.2.1.length + z.2.2.length

def stage1PayloadEntry (z : WideStage1Raw) (i : ℕ) : ℕ :=
  if i < 16 then seedAt z.1 i
  else if i = 16 then z.2.1.length
  else if i < 17 + z.2.1.length then Coordinates.read z.2.1 (i - 17)
  else if i = 17 + z.2.1.length then z.2.2.length
  else Coordinates.read z.2.2 (i - (18 + z.2.1.length))

def stage1Payload (z : WideStage1Raw) : List ℕ :=
  Coordinates.tabulate (stage1PayloadLen z) (stage1PayloadEntry z)

theorem stage1Payload_eq_encode (z : WideStage1Raw) :
    stage1Payload z = Code.encode (Value := ℕ) z := by
  rcases z with ⟨w, raw, xs⟩
  have henc : Code.encode (Value := ℕ) (w, raw, xs) =
      Code.encode (Value := ℕ) w ++ ([raw.length] ++ raw ++ ([xs.length] ++ xs)) := by
    change Code.encode (Value := ℕ) w ++ (Code.encode (Value := ℕ) raw ++ Code.encode (Value := ℕ) xs) = _
    rw [code_list_nat, code_list_nat]
    simp [List.append_assoc]
  rw [henc]
  apply Coordinates.ext (n := 18 + raw.length + xs.length)
  · simp [stage1Payload, stage1PayloadLen]
  · simp [code_wideSeeds_length]; omega
  · funext ⟨i, hi⟩
    change Coordinates.read (stage1Payload (w, raw, xs)) i =
      Coordinates.read (Code.encode (Value := ℕ) w ++ ([raw.length] ++ raw ++ ([xs.length] ++ xs))) i
    unfold stage1Payload stage1PayloadLen
    rw [Coordinates.read_tabulate _ hi]
    unfold stage1PayloadEntry
    by_cases h0 : i < 16
    · rw [if_pos h0]
      unfold Coordinates.read
      rw [List.getElem?_append_left (by rw [code_wideSeeds_length]; exact h0)]
      exact (code_wideSeeds_read w i h0).symm
    · rw [if_neg h0]
      unfold Coordinates.read
      rw [List.getElem?_append_right (by rw [code_wideSeeds_length]; omega), code_wideSeeds_length]
      by_cases h1 : i = 16
      · rw [if_pos h1, h1]; simp
      · rw [if_neg h1]
        by_cases h2 : i < 17 + raw.length
        · rw [if_pos h2]
          simp only [List.cons_append, List.nil_append]
          have hsub : i - 16 = (i - 17) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
        · rw [if_neg h2]
          simp only [List.cons_append, List.nil_append]
          have hsub : i - 16 = (i - 17) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
          by_cases h3 : i = 17 + raw.length
          · rw [if_pos h3, h3]; simp
          · rw [if_neg h3]
            have hsub2 : i - 17 - raw.length = (i - (18 + raw.length)) + 1 := by omega
            rw [hsub2, List.getElem?_cons_succ]

def stage1PayloadPlan : Algorithm stage1Payload :=
  Algorithm.tabulateAction stage1PayloadLen stage1PayloadEntry

def stage1PayloadWork (z : WideStage1Raw) : ℕ := 3 * stage1PayloadLen z + 5

theorem stage1Payload_cost (z : WideStage1Raw) :
    stage1PayloadPlan.cost z ≤ stage1PayloadWork z := by
  change stage1PayloadLen z + 1 + (2 * stage1PayloadLen z + 3) + 1 ≤ _
  unfold stage1PayloadWork; omega

instance : Growth stage1PayloadWork := by
  unfold stage1PayloadWork stage1PayloadLen; infer_instance

set_option maxHeartbeats 4000000 in
noncomputable def stage1PayloadRegion : VerifiedRegion stage1Payload :=
  verified_bounded(stage1PayloadPlan, stage1PayloadWork, stage1Payload_cost)

theorem stage1Payload_cost_le (z : WideStage1Raw) :
    stage1PayloadRegion.plan.cost z ≤ 3 * (z.2.1.length + z.2.2.length) + 60 := by
  change stage1PayloadWork z ≤ _
  unfold stage1PayloadWork stage1PayloadLen; omega

def stage2PayloadLen (z : WideStage2Raw) : ℕ :=
  20 + z.2.1.length + 2 * z.2.2.2.1.length + 2 * z.2.2.2.2.length

def stage2PayloadEntry (z : WideStage2Raw) (i : ℕ) : ℕ :=
  let raw := z.2.1
  let tapeLen := z.2.2.1
  let fl := z.2.2.2.1
  let pr := z.2.2.2.2
  if i < 16 then seedAt z.1 i
  else if i = 16 then raw.length
  else if i < 17 + raw.length then Coordinates.read raw (i - 17)
  else if i = 17 + raw.length then tapeLen
  else if i = 18 + raw.length then fl.length
  else if i < 19 + raw.length + 2 * fl.length then
    let k := i - (19 + raw.length)
    let p := Coordinates.read fl (k / 2)
    if k % 2 = 0 then p.1 else p.2
  else if i = 19 + raw.length + 2 * fl.length then pr.length
  else
    let k := i - (20 + raw.length + 2 * fl.length)
    let p := Coordinates.read pr (k / 2)
    if k % 2 = 0 then p.1 else p.2

def stage2Payload (z : WideStage2Raw) : List ℕ :=
  Coordinates.tabulate (stage2PayloadLen z) (stage2PayloadEntry z)

theorem stage2Payload_eq_encode (z : WideStage2Raw) :
    stage2Payload z = Code.encode (Value := ℕ) z := by
  rcases z with ⟨w, raw, tapeLen, fl, pr⟩
  have henc : Code.encode (Value := ℕ) (w, raw, tapeLen, fl, pr) =
      Code.encode (Value := ℕ) w ++
        (raw.length :: (raw ++ (tapeLen :: (fl.length :: (flatParts fl ++ (pr.length :: flatParts pr)))))) := by
    change Code.encode (Value := ℕ) w ++
      (Code.encode (Value := ℕ) raw ++
        ([tapeLen] ++ (Code.encode (Value := ℕ) fl ++ Code.encode (Value := ℕ) pr))) = _
    rw [code_list_nat, code_list_parts, code_list_parts]
    simp [List.append_assoc]
  rw [henc]
  apply Coordinates.ext (n := 20 + raw.length + 2 * fl.length + 2 * pr.length)
  · simp [stage2Payload, stage2PayloadLen]
  · simp [code_wideSeeds_length, flatParts_length]; omega
  · funext ⟨i, hi⟩
    change Coordinates.read (stage2Payload (w, raw, tapeLen, fl, pr)) i =
      Coordinates.read (Code.encode (Value := ℕ) w ++
        (raw.length :: (raw ++ (tapeLen :: (fl.length :: (flatParts fl ++ (pr.length :: flatParts pr))))))) i
    unfold stage2Payload stage2PayloadLen
    rw [Coordinates.read_tabulate _ hi]
    unfold stage2PayloadEntry
    by_cases h0 : i < 16
    · rw [if_pos h0]
      unfold Coordinates.read
      rw [List.getElem?_append_left (by rw [code_wideSeeds_length]; exact h0)]
      exact (code_wideSeeds_read w i h0).symm
    · rw [if_neg h0]
      unfold Coordinates.read
      rw [List.getElem?_append_right (by rw [code_wideSeeds_length]; omega), code_wideSeeds_length]
      by_cases h1 : i = 16
      · rw [if_pos h1, h1]; simp
      · rw [if_neg h1]
        have hsub1 : i - 16 = (i - 17) + 1 := by omega
        rw [hsub1, List.getElem?_cons_succ]
        by_cases h2 : i < 17 + raw.length
        · rw [if_pos h2, List.getElem?_append_left (by omega)]
        · rw [if_neg h2, List.getElem?_append_right (by omega)]
          by_cases h3 : i = 17 + raw.length
          · rw [if_pos h3, h3]; simp
          · rw [if_neg h3]
            have hsub2 : i - 17 - raw.length = (i - (18 + raw.length)) + 1 := by omega
            rw [hsub2, List.getElem?_cons_succ]
            by_cases h4 : i = 18 + raw.length
            · rw [if_pos h4, h4, Nat.sub_self]; simp
            · rw [if_neg h4]
              have hsub3 : i - (18 + raw.length) = (i - (19 + raw.length)) + 1 := by omega
              rw [hsub3, List.getElem?_cons_succ]
              by_cases h5 : i < 19 + raw.length + 2 * fl.length
              · rw [if_pos h5, List.getElem?_append_left (by rw [flatParts_length]; omega)]
                exact (flatParts_read fl (i - (19 + raw.length)) (by omega)).symm
              · rw [if_neg h5, List.getElem?_append_right (by rw [flatParts_length]; omega),
                  flatParts_length]
                by_cases h6 : i = 19 + raw.length + 2 * fl.length
                · rw [if_pos h6, h6]
                  have : 19 + raw.length + 2 * fl.length - (19 + raw.length) - 2 * fl.length = 0 := by omega
                  rw [this]; simp
                · rw [if_neg h6]
                  have hsub4 : i - (19 + raw.length) - 2 * fl.length =
                      (i - (20 + raw.length + 2 * fl.length)) + 1 := by omega
                  rw [hsub4, List.getElem?_cons_succ]
                  exact (flatParts_read pr (i - (20 + raw.length + 2 * fl.length)) (by omega)).symm

def stage2PayloadPlan : Algorithm stage2Payload :=
  Algorithm.tabulateAction stage2PayloadLen stage2PayloadEntry

def stage2PayloadWork (z : WideStage2Raw) : ℕ := 3 * stage2PayloadLen z + 5

theorem stage2Payload_cost (z : WideStage2Raw) :
    stage2PayloadPlan.cost z ≤ stage2PayloadWork z := by
  change stage2PayloadLen z + 1 + (2 * stage2PayloadLen z + 3) + 1 ≤ _
  unfold stage2PayloadWork; omega

instance : Growth stage2PayloadWork := by
  unfold stage2PayloadWork stage2PayloadLen; infer_instance

set_option maxHeartbeats 4000000 in
noncomputable def stage2PayloadRegion : VerifiedRegion stage2Payload :=
  verified_bounded(stage2PayloadPlan, stage2PayloadWork, stage2Payload_cost)

theorem stage2Payload_cost_le (z : WideStage2Raw) :
    stage2PayloadRegion.plan.cost z ≤
      3 * (z.2.1.length + 2 * z.2.2.2.1.length + 2 * z.2.2.2.2.length) + 70 := by
  change stage2PayloadWork z ≤ _
  unfold stage2PayloadWork stage2PayloadLen; omega

/-- Installing `pkt.2` into any payload beginning with `Code.encode pkt.1` yields the exact
`Code.encode (materializeSeeds pkt) ++ rest`. -/
theorem installPowExps_prefix (pkt : SeedPacket) (rest : List ℕ) :
    installPowExps pkt.2 (Code.encode (Value := ℕ) pkt.1 ++ rest) =
      Code.encode (Value := ℕ) (materializeSeeds pkt) ++ rest := by
  apply Coordinates.ext (n := 16 + rest.length)
  · simp [installPowExps_length, code_wideSeeds_length]
  · simp [code_wideSeeds_length]
  · funext ⟨i, hi⟩
    have hlen : (Code.encode (Value := ℕ) pkt.1 ++ rest).length = 16 + rest.length := by
      simp [code_wideSeeds_length]
    change Coordinates.read (installPowExps pkt.2 (Code.encode (Value := ℕ) pkt.1 ++ rest)) i =
      Coordinates.read (Code.encode (Value := ℕ) (materializeSeeds pkt) ++ rest) i
    rw [installPowExps_read _ _ _ (by omega)]
    by_cases h16 : i < 16
    · unfold Coordinates.read
      rw [List.getElem?_append_left (by rw [code_wideSeeds_length]; exact h16)]
      rw [List.getElem?_append_left (by rw [code_wideSeeds_length]; exact h16)]
      change (if powTag i = 0 then Coordinates.read (Code.encode (Value := ℕ) pkt.1) i
        else 2 ^ powExpAt pkt.2 i) = Coordinates.read (Code.encode (Value := ℕ) (materializeSeeds pkt)) i
      rw [code_wideSeeds_read pkt.1 i h16, code_wideSeeds_read (materializeSeeds pkt) i h16]
      interval_cases i <;> rfl
    · have htag : powTag i = 0 := by unfold powTag; split_ifs <;> omega
      rw [if_pos htag]
      unfold Coordinates.read
      rw [List.getElem?_append_right (by rw [code_wideSeeds_length]; omega),
          List.getElem?_append_right (by rw [code_wideSeeds_length]; omega),
          code_wideSeeds_length, code_wideSeeds_length]

theorem installPowExps_stage1 (pkt : SeedPacket) (raw xs : List ℕ) :
    installPowExps pkt.2 (stage1Payload (pkt.1, raw, xs)) =
      Code.encode (Value := ℕ) (materializeSeeds pkt, raw, xs) := by
  rw [stage1Payload_eq_encode]
  exact installPowExps_prefix pkt _

theorem installPowExps_stage2 (pkt : SeedPacket) (raw : List ℕ) (tapeLen : ℕ)
    (fl pr : List Parts) :
    installPowExps pkt.2 (stage2Payload (pkt.1, raw, tapeLen, fl, pr)) =
      Code.encode (Value := ℕ) (materializeSeeds pkt, raw, tapeLen, fl, pr) := by
  rw [stage2Payload_eq_encode]
  exact installPowExps_prefix pkt _

/-! ## 3. Shared framing helpers for `List Parts` bank readout -/

private theorem read_header (pre rest : List ℕ) (head : ℕ) :
    Coordinates.read (pre ++ head :: rest) pre.length = head := by
  unfold Coordinates.read
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private theorem gather_parts_segment (pre : List ℕ) (ps : List Parts) (rest : List ℕ) :
    Coordinates.tabulate ps.length
      (fun j => (Coordinates.read (pre ++ (flatParts ps ++ rest)) (pre.length + 2 * j),
                 Coordinates.read (pre ++ (flatParts ps ++ rest)) (pre.length + 2 * j + 1))) = ps := by
  apply Coordinates.ext (n := ps.length) (by simp) rfl
  funext ⟨j, hj⟩
  change Coordinates.read (Coordinates.tabulate ps.length _) j = Coordinates.read ps j
  rw [Coordinates.read_tabulate _ hj]
  have h1 : Coordinates.read (pre ++ (flatParts ps ++ rest)) (pre.length + 2 * j) =
      Coordinates.read (flatParts ps) (2 * j) := by
    unfold Coordinates.read
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [flatParts_length]; omega)]
  have h2 : Coordinates.read (pre ++ (flatParts ps ++ rest)) (pre.length + 2 * j + 1) =
      Coordinates.read (flatParts ps) (2 * j + 1) := by
    unfold Coordinates.read
    have : pre.length + 2 * j + 1 = pre.length + (2 * j + 1) := by omega
    rw [this, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [flatParts_length]; omega)]
  rw [h1, h2, flatParts_read ps (2 * j) (by omega), flatParts_read ps (2 * j + 1) (by omega)]
  have hm0 : (2 * j) % 2 = 0 := by omega
  have hm1 : (2 * j + 1) % 2 ≠ 0 := by omega
  have hd0 : (2 * j) / 2 = j := by omega
  have hd1 : (2 * j + 1) / 2 = j := by omega
  rw [if_pos hm0, if_neg hm1, hd0, hd1]

private theorem flatParts_map_min (c : ℕ) (ps : List Parts) :
    flatParts (ps.map fun p => (min c p.1, min c p.2)) = (flatParts ps).map (min c) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, flatParts, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]

private theorem scan_cell_rep {L T inputLen c : ℕ} {xs : List ℕ} {f : ℕ → ℕ}
    (hbank : Bank.Rep L (16 + T + T) f xs) {e : List ℕ}
    (hroom : 3 + 3 * (inputLen + e.length) ≤ T)
    (hfit : ∀ v ∈ e, v < 2 ^ L)
    (hprefix : ∀ j (hj : j < e.length), f (16 + (3 + 3 * inputLen + 3 * j + 1)) = e[j])
    (j : ℕ) (hj : j < e.length) :
    Read.cell (L, inputLen, c, xs) j = min c e[j] := by
  have hs : 16 + (3 + 3 * inputLen + 3 * j + 1) < 16 + T + T := by omega
  change min c (Bits.decode (Bank.read (L, 16 + (3 + 3 * inputLen + 3 * j + 1), xs)).1) = _
  rw [Bank.read_rep hbank _ hs, hprefix j hj, Bits.decode_encode (hfit _ (List.getElem_mem hj))]

private theorem scan_take_prefix {L T inputLen c : ℕ} {xs : List ℕ} {f : ℕ → ℕ}
    (hbank : Bank.Rep L (16 + T + T) f xs) {e : List ℕ}
    (hroom : 3 + 3 * (inputLen + e.length) ≤ T)
    (hfit : ∀ v ∈ e, v < 2 ^ L)
    (hcnt : e.length ≤ Read.count (L, inputLen, c, xs))
    (hprefix : ∀ j (hj : j < e.length), f (16 + (3 + 3 * inputLen + 3 * j + 1)) = e[j]) :
    Read.scan (L, inputLen, c, xs) = e.map (min c) ++ (Read.scan (L, inputLen, c, xs)).drop e.length := by
  let inp : Read.Input := (L, inputLen, c, xs)
  have hs : e.length ≤ (Read.scan inp).length := hcnt.trans_eq (Read.scan_length inp).symm
  have htake : (Read.scan inp).take e.length = e.map (min c) := by
    apply List.ext_getElem
    · simp [List.length_take, min_eq_left hs]
    · intro j h1 h2
      have hj : j < e.length := by simpa using h2
      have hjx : j < (Read.scan inp).length := hj.trans_le hs
      have hr : Coordinates.read (Read.scan inp) j = min c e[j] := by
        unfold Read.scan
        rw [Coordinates.read_tabulate _ (hj.trans_le hcnt)]
        exact scan_cell_rep hbank hroom hfit hprefix j hj
      rw [Coordinates.read, List.getElem?_eq_getElem hjx] at hr
      rw [List.getElem_take, List.getElem_map]
      exact hr
  rw [← htake, List.take_append_drop]

/-! ## 4. Stage 1 capped bank reader (`Stage1Output`) -/

def pLenAt (xs : List ℕ) (i : ℕ) : ℕ := min (Coordinates.read xs i) (xs.length - (i + 1))

def s1FlowLen (xs : List ℕ) : ℕ := pLenAt xs 2
def s1PriceHdr (xs : List ℕ) : ℕ := 3 + 2 * s1FlowLen xs
def s1PriceLen (xs : List ℕ) : ℕ := pLenAt xs (s1PriceHdr xs)

def parseStage1 (xs : List ℕ) : Stage1Output :=
  let fl := Coordinates.tabulate (s1FlowLen xs) (fun j =>
    (Coordinates.read xs (3 + 2 * j), Coordinates.read xs (3 + 2 * j + 1)))
  let pr := Coordinates.tabulate (s1PriceLen xs) (fun j =>
    (Coordinates.read xs (s1PriceHdr xs + 1 + 2 * j),
     Coordinates.read xs (s1PriceHdr xs + 1 + 2 * j + 1)))
  let μ := Coordinates.read xs (s1PriceHdr xs + 1 + 2 * s1PriceLen xs)
  (Coordinates.read xs 0, (Coordinates.read xs 1, fl, pr, μ))

abbrev S1Shape := ℕ × ℕ × List ℕ
abbrev S1FlowFrame := S1Shape × List Parts

def s1FirstHdr (xs : List ℕ) : ℕ × List ℕ := (s1FlowLen xs, xs)
def s1SecondHdr (z : ℕ × List ℕ) : S1Shape := (z.1, pLenAt z.2 (3 + 2 * z.1), z.2)

def s1FlowPlan : Algorithm (fun z : S1Shape =>
    (z, Coordinates.tabulate z.1 (fun j =>
      (Coordinates.read z.2.2 (3 + 2 * j), Coordinates.read z.2.2 (3 + 2 * j + 1))))) :=
  Algorithm.fillRows (fun z : S1Shape => z.1) (fun z j =>
    (Coordinates.read z.2.2 (3 + 2 * j), Coordinates.read z.2.2 (3 + 2 * j + 1)))

def s1PricePlan : Algorithm (fun z : S1FlowFrame =>
    (z, Coordinates.tabulate z.1.2.1 (fun j =>
      (Coordinates.read z.1.2.2 (3 + 2 * z.1.1 + 1 + 2 * j),
       Coordinates.read z.1.2.2 (3 + 2 * z.1.1 + 1 + 2 * j + 1))))) :=
  Algorithm.fillRows (fun z : S1FlowFrame => z.1.2.1) (fun z j =>
    (Coordinates.read z.1.2.2 (3 + 2 * z.1.1 + 1 + 2 * j),
     Coordinates.read z.1.2.2 (3 + 2 * z.1.1 + 1 + 2 * j + 1)))

def parseStage1Plan : Algorithm parseStage1 :=
  ((((Algorithm.act s1FirstHdr).map s1SecondHdr).thenDo s1FlowPlan).thenDo s1PricePlan).map
    (fun z =>
      let xs := z.1.1.2.2
      let fLen := z.1.1.1
      let pLen := z.1.1.2.1
      (Coordinates.read xs 0,
       (Coordinates.read xs 1, z.1.2, z.2, Coordinates.read xs (3 + 2 * fLen + 1 + 2 * pLen))))

def parseStage1Work (xs : List ℕ) : ℕ := 6 * xs.length + 12

theorem parseStage1_cost (xs : List ℕ) : parseStage1Plan.cost xs ≤ parseStage1Work xs := by
  change 1 + 1 + (s1FlowLen xs + 1 + (2 * s1FlowLen xs + 3)) +
    (s1PriceLen xs + 1 + (2 * s1PriceLen xs + 3)) + 1 ≤ _
  have hf : s1FlowLen xs ≤ xs.length := (min_le_right _ _).trans (Nat.sub_le _ _)
  have hp : s1PriceLen xs ≤ xs.length := (min_le_right _ _).trans (Nat.sub_le _ _)
  unfold parseStage1Work; omega

instance : Growth parseStage1Work := by unfold parseStage1Work; infer_instance

set_option maxHeartbeats 4000000 in
noncomputable def parseStage1Region : VerifiedRegion parseStage1 :=
  verified_bounded(parseStage1Plan, parseStage1Work, parseStage1_cost)

def readStage1 (x : Read.Input) : Stage1Output := parseStage1 (Read.scan x)

noncomputable def readStage1Region : VerifiedRegion readStage1 :=
  Read.scanRegion.thenDo parseStage1Region

theorem readStage1_cost_le (x : Read.Input) :
    readStage1Region.plan.cost x ≤ 200 * (x.1 + 1) * (x.2.2.2.length + 1) := by
  change Read.scanRegion.plan.cost x + parseStage1Region.plan.cost (Read.scan x) ≤ _
  rw [Read.scan_region_work]
  change Read.scanWork x + parseStage1Work (Read.scan x) ≤ _
  rw [Read.scanWork, parseStage1Work, Read.scan_length]
  have hc := Read.count_le x
  have h1 : (5 * Read.width x + 26) * Read.count x + 17 ≤
      (5 * Read.width x + 26) * ((Read.bank x).length + 5) + 17 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) 17
  have h2 : (5 * Read.width x + 26) * ((Read.bank x).length + 5) + 17 ≤
      200 * (Read.width x + 1) * ((Read.bank x).length + 1) := by nlinarith only
  have h3 : (5 * Read.width x + 20) * Read.count x + 5 + (6 * Read.count x + 12) =
      (5 * Read.width x + 26) * Read.count x + 17 := by ring
  rw [h3]; exact h1.trans h2

def s1Packet (y : Stage1Output) : List ℕ :=
  [y.1, y.2.1, y.2.2.1.length] ++ flatParts y.2.2.1 ++
    [y.2.2.2.1.length] ++ flatParts y.2.2.2.1 ++ [y.2.2.2.2]

theorem code_stage1 (y : Stage1Output) : Code.encode (Value := ℕ) y = s1Packet y := by
  rcases y with ⟨f1, ef, fl, pr, mu⟩
  change [f1] ++ ([ef] ++ (Code.encode (Value := ℕ) fl ++ (Code.encode (Value := ℕ) pr ++ [mu]))) = _
  rw [code_list_parts, code_list_parts]
  simp [s1Packet, List.append_assoc]

theorem code_stage1_length (y : Stage1Output) :
    (Code.encode (Value := ℕ) y).length = 5 + 2 * y.2.2.1.length + 2 * y.2.2.2.1.length := by
  rw [code_stage1]
  simp only [s1Packet, List.length_append, List.length_cons, List.length_nil, flatParts_length]
  omega

theorem parseStage1_code (y : Stage1Output) (rest : List ℕ) :
    parseStage1 (Code.encode (Value := ℕ) y ++ rest) = y := by
  rw [code_stage1]
  rcases y with ⟨f1, ef, fl, pr, mu⟩
  let fpre := [f1, ef, fl.length]
  let phead := fpre ++ flatParts fl
  let ppre := phead ++ [pr.length]
  let mhead := ppre ++ flatParts pr
  let xs := s1Packet (f1, ef, fl, pr, mu) ++ rest
  have hxs : xs.length = 5 + 2 * fl.length + 2 * pr.length + rest.length := by
    unfold xs s1Packet; simp [flatParts_length]; omega
  have hF : xs = fpre ++ (flatParts fl ++ (pr.length :: (flatParts pr ++ (mu :: rest)))) := by
    simp [xs, s1Packet, fpre, List.append_assoc]
  have hPh : xs = phead ++ pr.length :: (flatParts pr ++ (mu :: rest)) := by
    rw [hF]; simp [phead, List.append_assoc]
  have hP : xs = ppre ++ (flatParts pr ++ (mu :: rest)) := by
    rw [hPh]; simp [ppre, List.append_assoc]
  have hM : xs = mhead ++ mu :: rest := by
    rw [hP]; simp [mhead, List.append_assoc]
  have hfpre : fpre.length = 3 := rfl
  have hphead : phead.length = 3 + 2 * fl.length := by
    simp [phead, fpre, flatParts_length]; omega
  have hppre : ppre.length = 3 + 2 * fl.length + 1 := by simp [ppre, hphead]
  have hmhead : mhead.length = 3 + 2 * fl.length + 1 + 2 * pr.length := by
    simp [mhead, hppre, flatParts_length]
  have hf1 : Coordinates.read xs 0 = f1 := by rw [hF]; rfl
  have hef : Coordinates.read xs 1 = ef := by rw [hF]; rfl
  have hflen : s1FlowLen xs = fl.length := by
    unfold s1FlowLen pLenAt
    have hr : Coordinates.read xs 2 = fl.length := by rw [hF]; rfl
    rw [hr, hxs]; exact min_eq_left (by omega)
  have hphdr : s1PriceHdr xs = phead.length := by unfold s1PriceHdr; rw [hflen, hphead]
  have hplen : s1PriceLen xs = pr.length := by
    unfold s1PriceLen pLenAt
    rw [hphdr, hPh, read_header, hphead]
    have hlen : (phead ++ pr.length :: (flatParts pr ++ (mu :: rest))).length = xs.length :=
      congrArg List.length hPh.symm
    rw [hlen, hxs]
    exact min_eq_left (by omega)
  have hfl_tab : Coordinates.tabulate (s1FlowLen xs) (fun j =>
      (Coordinates.read xs (3 + 2 * j), Coordinates.read xs (3 + 2 * j + 1))) = fl := by
    rw [hflen, hF, ← hfpre]
    exact gather_parts_segment fpre fl _
  have hpr_tab : Coordinates.tabulate (s1PriceLen xs) (fun j =>
      (Coordinates.read xs (s1PriceHdr xs + 1 + 2 * j),
       Coordinates.read xs (s1PriceHdr xs + 1 + 2 * j + 1))) = pr := by
    rw [hplen, hphdr, hphead, ← hppre, hP]
    exact gather_parts_segment ppre pr _
  have hmu : Coordinates.read xs (s1PriceHdr xs + 1 + 2 * s1PriceLen xs) = mu := by
    rw [hphdr, hplen, hphead, ← hmhead, hM]
    exact read_header mhead rest mu
  change parseStage1 xs = _
  unfold parseStage1
  rw [hf1, hef, hfl_tab, hpr_tab, hmu]

theorem readStage1_tape {L T inputLen c : ℕ} {bank : List ℕ} {f : ℕ → ℕ} {st : NatState}
    (hbank : Bank.Rep L (16 + T + T) f bank) (y : Stage1Output)
    (hroom : 3 + 3 * (inputLen + (Code.encode (Value := ℕ) y).length) ≤ T)
    (hfit : ∀ v ∈ Code.encode (Value := ℕ) y, v < 2 ^ L)
    (htape : ∀ j < T, f (16 + j) = st.tape j)
    (hprefix : ∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
      st.tape (3 + 3 * inputLen + 3 * j + 1) = (Code.encode (Value := ℕ) y)[j])
    (hcap : ∀ v ∈ Code.encode (Value := ℕ) y, v ≤ c) :
    readStage1 (L, inputLen, c, bank) = y := by
  have hcnt : (Code.encode (Value := ℕ) y).length ≤ Read.count (L, inputLen, c, bank) := by
    by_cases hL : L = 0
    · subst L
      have hz (v : ℕ) (hv : v ∈ Code.encode (Value := ℕ) y) : v = 0 := by
        have ht := hfit v hv; simp at ht; exact ht
      have hfl : y.2.2.1.length = 0 := hz _ (by rw [code_stage1]; simp [s1Packet])
      have hpr : y.2.2.2.1.length = 0 := hz _ (by rw [code_stage1]; simp [s1Packet])
      rw [code_stage1_length, hfl, hpr]
      exact le_max_left 5 _
    · have hp : 0 < L := Nat.pos_of_ne_zero hL
      have hn : (Code.encode (Value := ℕ) y).length ≤ 16 + T + T := by omega
      have hd : (Code.encode (Value := ℕ) y).length ≤ bank.length / L := by
        apply (Nat.le_div_iff_mul_le hp).2
        rw [hbank.1]
        exact Nat.mul_le_mul_right _ hn
      change _ ≤ max 5 (bank.length / max 1 L)
      rw [max_eq_right (by omega : 1 ≤ L)]
      exact hd.trans (le_max_right _ _)
  have hpf : ∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
      f (16 + (3 + 3 * inputLen + 3 * j + 1)) = (Code.encode (Value := ℕ) y)[j] := by
    intro j hj
    rw [htape _ (by omega), hprefix j hj]
  have hscan := scan_take_prefix (c := c) hbank hroom hfit hcnt hpf
  have hmap : (Code.encode (Value := ℕ) y).map (min c) = Code.encode (Value := ℕ) y := by
    calc
      _ = (Code.encode (Value := ℕ) y).map id :=
        List.map_congr_left (fun v hv => min_eq_right (hcap v hv))
      _ = _ := List.map_id _
  unfold readStage1
  rw [hscan, hmap, parseStage1_code]

/-- Every flow and price entry produced by `readStage1` is unconditionally bounded by the cap `c`. -/
theorem readStage1_entries_le (x : Read.Input) :
    (∀ p ∈ (readStage1 x).2.2.1, p.1 ≤ x.2.2.1 ∧ p.2 ≤ x.2.2.1) ∧
    (∀ p ∈ (readStage1 x).2.2.2.1, p.1 ≤ x.2.2.1 ∧ p.2 ≤ x.2.2.1) := by
  have hread_le : ∀ k, Coordinates.read (Read.scan x) k ≤ x.2.2.1 := fun k => by
    unfold Read.scan
    by_cases hk : k < Read.count x
    · rw [Coordinates.read_tabulate _ hk]
      exact min_le_left _ _
    · rw [Coordinates.read, List.getElem?_eq_none (by simp [Coordinates.length_tabulate]; omega)]
      exact Nat.zero_le _
  unfold readStage1 parseStage1
  refine ⟨?_, ?_⟩
  · intro p hp
    unfold Coordinates.tabulate at hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨hread_le _, hread_le _⟩
  · intro p hp
    unfold Coordinates.tabulate at hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨hread_le _, hread_le _⟩

/-! ## 5. Stage 2 capped bank reader (`WordSpec.Output`) -/

def parseStage2 (xs : List ℕ) : Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  let fl := Coordinates.tabulate (s1FlowLen xs) (fun j =>
    (Coordinates.read xs (3 + 2 * j), Coordinates.read xs (3 + 2 * j + 1)))
  let pr := Coordinates.tabulate (s1PriceLen xs) (fun j =>
    (Coordinates.read xs (s1PriceHdr xs + 1 + 2 * j),
     Coordinates.read xs (s1PriceHdr xs + 1 + 2 * j + 1)))
  (Coordinates.read xs 0, Coordinates.read xs 1, fl, pr)

def parseStage2Plan : Algorithm parseStage2 :=
  ((((Algorithm.act s1FirstHdr).map s1SecondHdr).thenDo s1FlowPlan).thenDo s1PricePlan).map
    (fun z =>
      let xs := z.1.1.2.2
      (Coordinates.read xs 0, Coordinates.read xs 1, z.1.2, z.2))

theorem parseStage2_cost (xs : List ℕ) : parseStage2Plan.cost xs ≤ parseStage1Work xs := by
  change 1 + 1 + (s1FlowLen xs + 1 + (2 * s1FlowLen xs + 3)) +
    (s1PriceLen xs + 1 + (2 * s1PriceLen xs + 3)) + 1 ≤ _
  have hf : s1FlowLen xs ≤ xs.length := (min_le_right _ _).trans (Nat.sub_le _ _)
  have hp : s1PriceLen xs ≤ xs.length := (min_le_right _ _).trans (Nat.sub_le _ _)
  unfold parseStage1Work; omega

set_option maxHeartbeats 4000000 in
noncomputable def parseStage2Region : VerifiedRegion parseStage2 :=
  verified_bounded(parseStage2Plan, parseStage1Work, parseStage2_cost)

def readStage2 (x : Read.Input) : Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  parseStage2 (Read.scan x)

noncomputable def readStage2Region : VerifiedRegion readStage2 :=
  Read.scanRegion.thenDo parseStage2Region

theorem readStage2_cost_le (x : Read.Input) :
    readStage2Region.plan.cost x ≤ 200 * (x.1 + 1) * (x.2.2.2.length + 1) := by
  change Read.scanRegion.plan.cost x + parseStage2Region.plan.cost (Read.scan x) ≤ _
  rw [Read.scan_region_work]
  change Read.scanWork x + parseStage1Work (Read.scan x) ≤ _
  rw [Read.scanWork, parseStage1Work, Read.scan_length]
  have hc := Read.count_le x
  have h1 : (5 * Read.width x + 26) * Read.count x + 17 ≤
      (5 * Read.width x + 26) * ((Read.bank x).length + 5) + 17 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) 17
  have h2 : (5 * Read.width x + 26) * ((Read.bank x).length + 5) + 17 ≤
      200 * (Read.width x + 1) * ((Read.bank x).length + 1) := by nlinarith only
  have h3 : (5 * Read.width x + 20) * Read.count x + 5 + (6 * Read.count x + 12) =
      (5 * Read.width x + 26) * Read.count x + 17 := by ring
  rw [h3]; exact h1.trans h2

def s2Packet (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output) : List ℕ :=
  [y.1, y.2.1, y.2.2.1.length] ++ flatParts y.2.2.1 ++
    [y.2.2.2.length] ++ flatParts y.2.2.2

theorem code_stage2 (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output) :
    Code.encode (Value := ℕ) y = s2Packet y := by
  rcases y with ⟨fl, den, fs, ps⟩
  change [fl] ++ ([den] ++ (Code.encode (Value := ℕ) fs ++ Code.encode (Value := ℕ) ps)) = _
  rw [code_list_parts, code_list_parts]
  simp [s2Packet, List.append_assoc]

theorem code_stage2_length (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output) :
    (Code.encode (Value := ℕ) y).length = 4 + 2 * y.2.2.1.length + 2 * y.2.2.2.length := by
  rw [code_stage2]
  simp only [s2Packet, List.length_append, List.length_cons, List.length_nil, flatParts_length]
  omega

def clippedStage2 (c : ℕ) (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output) :
    Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  (min c y.1, min c y.2.1,
   y.2.2.1.map fun p => (min c p.1, min c p.2),
   y.2.2.2.map fun p => (min c p.1, min c p.2))

theorem code_clippedStage2 (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output) (c : ℕ)
    (hf : y.2.2.1.length ≤ c) (hp : y.2.2.2.length ≤ c) :
    Code.encode (Value := ℕ) (clippedStage2 c y) = (Code.encode (Value := ℕ) y).map (min c) := by
  rw [code_stage2, code_stage2]
  simp [clippedStage2, s2Packet, flatParts_map_min, min_eq_right hf, min_eq_right hp,
    List.map_append]

theorem parseStage2_code (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output) (rest : List ℕ) :
    parseStage2 (Code.encode (Value := ℕ) y ++ rest) = y := by
  rw [code_stage2]
  rcases y with ⟨fl, den, fs, ps⟩
  let fpre := [fl, den, fs.length]
  let phead := fpre ++ flatParts fs
  let ppre := phead ++ [ps.length]
  let xs := s2Packet (fl, den, fs, ps) ++ rest
  have hxs : xs.length = 4 + 2 * fs.length + 2 * ps.length + rest.length := by
    unfold xs s2Packet; simp [flatParts_length]; omega
  have hF : xs = fpre ++ (flatParts fs ++ (ps.length :: (flatParts ps ++ rest))) := by
    simp [xs, s2Packet, fpre, List.append_assoc]
  have hPh : xs = phead ++ ps.length :: (flatParts ps ++ rest) := by
    rw [hF]; simp [phead, List.append_assoc]
  have hP : xs = ppre ++ (flatParts ps ++ rest) := by
    rw [hPh]; simp [ppre, List.append_assoc]
  have hfpre : fpre.length = 3 := rfl
  have hphead : phead.length = 3 + 2 * fs.length := by
    simp [phead, fpre, flatParts_length]; omega
  have hppre : ppre.length = 3 + 2 * fs.length + 1 := by simp [ppre, hphead]
  have hfl : Coordinates.read xs 0 = fl := by rw [hF]; rfl
  have hden : Coordinates.read xs 1 = den := by rw [hF]; rfl
  have hflen : s1FlowLen xs = fs.length := by
    unfold s1FlowLen pLenAt
    have hr : Coordinates.read xs 2 = fs.length := by rw [hF]; rfl
    rw [hr, hxs]; exact min_eq_left (by omega)
  have hphdr : s1PriceHdr xs = phead.length := by unfold s1PriceHdr; rw [hflen, hphead]
  have hplen : s1PriceLen xs = ps.length := by
    unfold s1PriceLen pLenAt
    rw [hphdr, hPh, read_header, hphead]
    have hlen : (phead ++ ps.length :: (flatParts ps ++ rest)).length = xs.length :=
      congrArg List.length hPh.symm
    rw [hlen, hxs]
    exact min_eq_left (by omega)
  have hfl_tab : Coordinates.tabulate (s1FlowLen xs) (fun j =>
      (Coordinates.read xs (3 + 2 * j), Coordinates.read xs (3 + 2 * j + 1))) = fs := by
    rw [hflen, hF, ← hfpre]
    exact gather_parts_segment fpre fs _
  have hpr_tab : Coordinates.tabulate (s1PriceLen xs) (fun j =>
      (Coordinates.read xs (s1PriceHdr xs + 1 + 2 * j),
       Coordinates.read xs (s1PriceHdr xs + 1 + 2 * j + 1))) = ps := by
    rw [hplen, hphdr, hphead, ← hppre, hP]
    exact gather_parts_segment ppre ps rest
  change parseStage2 xs = _
  unfold parseStage2
  rw [hfl, hden, hfl_tab, hpr_tab]

theorem readStage2_tape {L T inputLen c : ℕ} {bank : List ℕ} {f : ℕ → ℕ} {st : NatState}
    (hbank : Bank.Rep L (16 + T + T) f bank) (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output)
    (hroom : 3 + 3 * (inputLen + (Code.encode (Value := ℕ) y).length) ≤ T)
    (hfit : ∀ v ∈ Code.encode (Value := ℕ) y, v < 2 ^ L)
    (htape : ∀ j < T, f (16 + j) = st.tape j)
    (hprefix : ∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
      st.tape (3 + 3 * inputLen + 3 * j + 1) = (Code.encode (Value := ℕ) y)[j])
    (hf : y.2.2.1.length ≤ c) (hp : y.2.2.2.length ≤ c) :
    readStage2 (L, inputLen, c, bank) = clippedStage2 c y := by
  have hcnt : (Code.encode (Value := ℕ) y).length ≤ Read.count (L, inputLen, c, bank) := by
    by_cases hL : L = 0
    · subst L
      have hz (v : ℕ) (hv : v ∈ Code.encode (Value := ℕ) y) : v = 0 := by
        have ht := hfit v hv; simp at ht; exact ht
      have hfl : y.2.2.1.length = 0 := hz _ (by rw [code_stage2]; simp [s2Packet])
      have hpr : y.2.2.2.length = 0 := hz _ (by rw [code_stage2]; simp [s2Packet])
      rw [code_stage2_length, hfl, hpr]
      exact le_trans (by decide : 4 ≤ 5) (le_max_left 5 _)
    · have hp0 : 0 < L := Nat.pos_of_ne_zero hL
      have hn : (Code.encode (Value := ℕ) y).length ≤ 16 + T + T := by omega
      have hd : (Code.encode (Value := ℕ) y).length ≤ bank.length / L := by
        apply (Nat.le_div_iff_mul_le hp0).2
        rw [hbank.1]
        exact Nat.mul_le_mul_right _ hn
      change _ ≤ max 5 (bank.length / max 1 L)
      rw [max_eq_right (by omega : 1 ≤ L)]
      exact hd.trans (le_max_right _ _)
  have hpf : ∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
      f (16 + (3 + 3 * inputLen + 3 * j + 1)) = (Code.encode (Value := ℕ) y)[j] := by
    intro j hj
    rw [htape _ (by omega), hprefix j hj]
  have hscan := scan_take_prefix (c := c) hbank hroom hfit hcnt hpf
  unfold readStage2
  rw [hscan, ← code_clippedStage2 y c hf hp, parseStage2_code]

theorem clippedStage2_eq (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output) (c : ℕ)
    (h : ∀ v ∈ Code.encode (Value := ℕ) y, v ≤ c) :
    clippedStage2 c y = y := by
  have hf : y.2.2.1.length ≤ c := h _ (by rw [code_stage2]; simp [s2Packet])
  have hp : y.2.2.2.length ≤ c := h _ (by rw [code_stage2]; simp [s2Packet])
  have hmap : (Code.encode (Value := ℕ) y).map (min c) = Code.encode (Value := ℕ) y := by
    calc
      _ = (Code.encode (Value := ℕ) y).map id :=
        List.map_congr_left (fun v hv => min_eq_right (h v hv))
      _ = _ := List.map_id _
  have hc := code_clippedStage2 y c hf hp
  rw [hmap] at hc
  have ht := parseStage2_code (clippedStage2 c y) []
  rw [hc, parseStage2_code y []] at ht
  exact ht.symm

/-- Unconditional Stage 2 output flag recovery (does not require list length bounds on `y`). -/
theorem readStage2_flag_tape {L T inputLen c : ℕ} {bank : List ℕ} {f : ℕ → ℕ} {st : NatState}
    (hbank : Bank.Rep L (16 + T + T) f bank) (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output)
    (hroom : 3 + 3 * (inputLen + (Code.encode (Value := ℕ) y).length) ≤ T)
    (hfit : ∀ v ∈ Code.encode (Value := ℕ) y, v < 2 ^ L)
    (htape : ∀ j < T, f (16 + j) = st.tape j)
    (hprefix : ∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
      st.tape (3 + 3 * inputLen + 3 * j + 1) = (Code.encode (Value := ℕ) y)[j]) :
    (readStage2 (L, inputLen, c, bank)).1 = min c y.1 := by
  have h0_lt : 0 < (Code.encode (Value := ℕ) y).length := by
    rw [code_stage2_length]; omega
  have h0_cnt : 0 < Read.count (L, inputLen, c, bank) :=
    lt_of_lt_of_le (by decide : 0 < 5) (le_max_left 5 _)
  have hpf : ∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
      f (16 + (3 + 3 * inputLen + 3 * j + 1)) = (Code.encode (Value := ℕ) y)[j] := fun j hj => by
    rw [htape _ (by omega), hprefix j hj]
  change Coordinates.read (Read.scan (L, inputLen, c, bank)) 0 = min c y.1
  unfold Read.scan
  rw [Coordinates.read_tabulate _ h0_cnt, scan_cell_rep hbank hroom hfit hpf 0 h0_lt]
  have h0_eq : (Code.encode (Value := ℕ) y)[0]'h0_lt = y.1 := by
    simp [code_stage2, s2Packet]
  rw [h0_eq]

end BlockFlow.Word.Program.CoreWideBank
