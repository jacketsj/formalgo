import BlockFlow.Word.Applications.High.ScheduleValid

/-!
# WP7b: Full compiled small-word solver pipeline for `THigh` (`Pipeline.lean`)

Packages:
1. `HighBundle (a : ℕ)`: extracts the clipped evaluator `E_clip`, `ClipStore` ops,
   inner Stage 1 / Stage 2 regions (`highStage1Region`, `highStage2Region`), their
   portable natural-machine extraction constants (`MachineKit.Wide.extract`), and the
   corresponding `ScheduleParams` with `a_hier = a + 3`.
2. `highCoreRegion (B : HighBundle a)`: compiled small-word `VerifiedRegion` taking
   `((h, bs), xs) : (ParsedHigh × CircuitStore) × List ℕ` and returning `Word.Output`:
   - `h.m = 0` shortcut returning `(1, 1, [], [])`,
   - Stage 0: `encodeBaseRegion`, `copyNatListRegion`, `highScheduleRegion B.P` (with
     `xsLen = 0`), `sliceTapeRegion` truncating `xs` to `totalTape`,
   - Stage 1: `seedStage1BankRegion` + `Write.tableRegion` + `MachineKit.Wide.machine` +
     `readStage1MetaRegion`,
   - Stage 2 (if `okFlag = 1`): `seedStage2BankRegion` + `Write.tableRegion` +
     `MachineKit.Wide.machine` + `readStage2OutputRegion`.
3. Four reusable theorems (for `High.lean` and downstream applications):
   - `highCore_sound`: UNCONDITIONAL soundness & output word/shape bounds for EVERY `xs`,
   - `highCore_complete_and_rare`: acceptance with rejection probability `≤ 1 / R^a` on
     any tape length `N ≥ tapeNeed`,
   - `highCore_cost_le`: UNCONDITIONAL near-linear cost `O((size x + 1) * (logScale x)^d)`
     for EVERY `xs : List ℕ` (independent of `xs.length`!),
   - `highCore_output_metric`: polynomial output `inputMetric` bound.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.High

open Engine Engine.Library Engine.FixedGrid Engine.Wide
open MachineKit.Control MachineKit.Portable MachineKit.Wide
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Applications.Circuit BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program
open BlockFlow.MaxFlow.Public

/-! ## 1. Small-word helper regions (`copyNatList`, `buildSeedWords1`, `buildSeedWords2`) -/

/-- Exact list copy via `sliceTapeRegion` (`cost ≤ 5 * xs.length + 11`). -/
noncomputable def copyNatListRegion : VerifiedRegion (fun xs : List ℕ => (xs, xs)) :=
  ((verified_action(fun xs : List ℕ => ((0, xs.length), xs))).thenDo sliceTapeRegion).congr
    (fun xs => by
      dsimp only [sliceTape]
      refine Prod.ext rfl ?_
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [List.getD_eq_getElem _ _ (by simpa using hi)])

theorem copyNatListRegion_cost_le (xs : List ℕ) :
    copyNatListRegion.plan.cost xs ≤ 5 * xs.length + 12 := by
  simp only [copyNatListRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]
  have h := sliceTapeRegion_cost_le ((0, xs.length), xs)
  dsimp only at h
  omega

/-- Output of Stage 0 preparation: `(((n, m), baseLen, out), (baseCode_1, baseCode_2, xs1))`. -/
abbrev HighPrepOut := ((ℕ × ℕ) × ℕ × SchedOut) × (List ℕ × List ℕ × List ℕ)

/-- Output of Stage 1 wide VM + metadata readout:
`((((n, m), baseLen, out), meta1), (baseCode_2, bank1))`. -/
abbrev HighStage1RunOut := (((ℕ × ℕ) × ℕ × SchedOut) × Stage1Meta) × (List ℕ × List ℕ)

/-- Compiled `O(1)` region producing `(1, 1, [], [])` from `BasePair × List ℕ`. -/
noncomputable def constAcceptBaseRegion :
    VerifiedRegion (fun _ : BasePair × List ℕ => ((1, 1, [], []) : Formalgo.Algorithms.BlockConvexFlow.Word.Output)) :=
  ((verified_moving_action(fun _ : BasePair × List ℕ => (0 : ℕ))).thenDo
    BlockFlow.Word.Program.StartupImpl.EmptyEdge.region).congr (fun _ => rfl)

theorem constAcceptBaseRegion_cost_le (a : BasePair × List ℕ) :
    constAcceptBaseRegion.plan.cost a ≤ 20 := by
  simp only [constAcceptBaseRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]
  have h := BlockFlow.Word.Program.StartupImpl.EmptyEdge.region_cost 0
  omega

/-- Compiled `O(1)` region producing `(0, 1, [], [])` from `HighStage1RunOut`. -/
noncomputable def constRejectStage1Region :
    VerifiedRegion (fun _ : HighStage1RunOut => ((0, 1, [], []) : Formalgo.Algorithms.BlockConvexFlow.Word.Output)) :=
  (((verified_moving_action(fun _ : HighStage1RunOut => (0 : ℕ))).thenDo
    BlockFlow.Word.Program.StartupImpl.EmptyEdge.region).thenDo
    (verified_moving_action(fun y : Formalgo.Algorithms.BlockConvexFlow.Word.Output =>
      ((0, y.2.1, y.2.2.1, y.2.2.2) : Formalgo.Algorithms.BlockConvexFlow.Word.Output)))).congr
    (fun _ => rfl)

theorem constRejectStage1Region_cost_le (a : HighStage1RunOut) :
    constRejectStage1Region.plan.cost a ≤ 25 := by
  simp only [constRejectStage1Region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]
  have h := BlockFlow.Word.Program.StartupImpl.EmptyEdge.region_cost 0
  omega

/-! ## 2. Compiled small-word core pipeline (`highCoreRegion`) -/

def highCorePrepFn (P : ScheduleParams) (p : BasePair × List ℕ) : HighPrepOut :=
  let h := p.1.1
  let bs := p.1.2
  let baseLen := baseCodeLen p.1
  let baseCode := Code.encode (Value := ℕ) p.1
  let out := highScheduleFn P (schedInOf h bs baseLen 0)
  let xs1 := (sliceTape ((0, out.2.2.2.2.2), p.2)).2
  (((h.1.1.1, h.1.1.2.1), baseLen, out), (baseCode, baseCode, xs1))

noncomputable def highCorePrepRegion (P : ScheduleParams) : VerifiedRegion (highCorePrepFn P) :=
  let s0 := verified_action(fun p : BasePair × List ℕ =>
    let baseLen := baseCodeLen p.1
    (p.1, (((p.1.1.1.1.1, p.1.1.1.1.2.1), baseLen, schedInOf p.1.1 p.1.2 baseLen 0), p.2)))
  let s1 := s0.thenDo (encodeBaseRegion.first (((ℕ × ℕ) × ℕ × SchedIn) × List ℕ))
  let s2 := s1.thenDo (copyNatListRegion.first (((ℕ × ℕ) × ℕ × SchedIn) × List ℕ))
  let s3 := (s2.thenDo (verified_action(fun z : (List ℕ × List ℕ) × (((ℕ × ℕ) × ℕ × SchedIn) × List ℕ) =>
    (z.2.1.2.2, ((z.2.1.1, z.2.1.2.1), z.1.1, z.1.2, z.2.2))))).thenDo
    ((highScheduleRegion P).first (((ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ))
  let s4 := (s3.thenDo (verified_action(fun z : SchedOut × (((ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ) =>
    (((0, z.1.2.2.2.2.2), z.2.2.2.2), ((z.2.1.1, z.2.1.2, z.1), z.2.2.1, z.2.2.2.1))))).thenDo
    (sliceTapeRegion.first (((ℕ × ℕ) × ℕ × SchedOut) × List ℕ × List ℕ))
  (s4.thenDo (verified_moving_action(fun z : (List ℕ × List ℕ) × (((ℕ × ℕ) × ℕ × SchedOut) × List ℕ × List ℕ) =>
    (z.2.1, (z.2.2.1, z.2.2.2, z.1.2))))).congr (fun _ => rfl)

theorem highCorePrepRegion_cost_le (P : ScheduleParams) (p : BasePair × List ℕ) :
    let baseLen := baseCodeLen p.1
    let inp := schedInOf p.1.1 p.1.2 baseLen 0
    let out := highScheduleFn P inp
    (highCorePrepRegion P).plan.cost p ≤
      13 * baseLen + (highScheduleRegion P).plan.cost inp + 5 * out.2.2.2.2.2 + 50 := by
  intro baseLen inp out
  simp only [highCorePrepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  have h1 := encodeBaseRegion_cost_le p.1
  rw [← baseCodeLen_eq p.1] at h1
  have h2 := copyNatListRegion_cost_le (Code.encode (Value := ℕ) p.1)
  rw [← baseCodeLen_eq p.1] at h2
  have h3 := sliceTapeRegion_cost_le ((0, out.2.2.2.2.2), p.2)
  dsimp only [baseLen, inp, out] at h1 h2 h3 ⊢
  omega

noncomputable def highCoreStage1Fn (prog1 : Prog) (z : HighPrepOut) : HighStage1RunOut :=
  let n := z.1.1.1
  let m := z.1.1.2
  let baseLen := z.1.2.1
  let out := z.1.2.2
  let L1 := out.2.2.1.1
  let T1 := out.2.2.1.2
  let exps7 := out.2.1
  let sw1 := schedSeedWords1 out
  let bank1_init := seed1Bank ((L1, T1), (baseLen, exps7), z.2.1, sw1, z.2.2.2)
  let tbl1 := VM.table (MachineKit.Portable.flat prog1)
  let bank1 := MachineKit.Wide.simulate ((T1, 0, 0, L1, T1, tbl1), bank1_init)
  let inLen1 := baseLen + 23 + out.2.2.2.2.2
  let capAB := out.1.2.2.2.2.2.2
  let meta1 := (readStage1Meta ((L1, inLen1, capAB, m, n), bank1)).1
  ((z.1, meta1), (z.2.2.1, bank1))

noncomputable def highCoreStage1Region (prog1 : Prog) : VerifiedRegion (highCoreStage1Fn prog1) :=
  let s1 := (verified_action(fun z : HighPrepOut => (z.1.2.2, z))).thenDo
    (buildSeedWords1Region.first HighPrepOut)
  let s2 := (s1.thenDo (verified_action(fun z : List ℕ × HighPrepOut =>
    let out := z.2.1.2.2
    let s1in : Seed1In := ((out.2.2.1.1, out.2.2.1.2), (z.2.1.2.1, out.2.1), z.2.2.1, z.1, z.2.2.2.2)
    (s1in, (z.2.1, z.2.2.2.1))))).thenDo
    (seedStage1BankRegion.first (((ℕ × ℕ) × ℕ × SchedOut) × List ℕ))
  let s3 := (s2.thenDo (verified_action(fun z : List ℕ × (((ℕ × ℕ) × ℕ × SchedOut) × List ℕ) =>
    (0, z)))).thenDo
    ((Write.tableRegion (VM.table (MachineKit.Portable.flat prog1))).first
      (List ℕ × (((ℕ × ℕ) × ℕ × SchedOut) × List ℕ)))
  let s4 := (s3.thenDo (verified_moving_action(fun z : List ℕ × (List ℕ × (((ℕ × ℕ) × ℕ × SchedOut) × List ℕ)) =>
    let out := z.2.2.1.2.2
    let L1 := out.2.2.1.1
    let T1 := out.2.2.1.2
    let vm : VM.State := ((T1, 0, 0, L1, T1, z.1), z.2.1)
    (vm, z.2.2)))).thenDo
    (MachineKit.Wide.machine.first (((ℕ × ℕ) × ℕ × SchedOut) × List ℕ))
  let s5 := (s4.thenDo (verified_action(fun z : List ℕ × (((ℕ × ℕ) × ℕ × SchedOut) × List ℕ) =>
    let n := z.2.1.1.1
    let m := z.2.1.1.2
    let baseLen := z.2.1.2.1
    let out := z.2.1.2.2
    let L1 := out.2.2.1.1
    let inLen1 := baseLen + 23 + out.2.2.2.2.2
    let capAB := out.1.2.2.2.2.2.2
    let minp : ReadMetaIn := ((L1, inLen1, capAB, m, n), z.1)
    (minp, z.2)))).thenDo
    (readStage1MetaRegion.first (((ℕ × ℕ) × ℕ × SchedOut) × List ℕ))
  (s5.thenDo (verified_moving_action(fun z : (Stage1Meta × List ℕ) × (((ℕ × ℕ) × ℕ × SchedOut) × List ℕ) =>
    ((z.2.1, z.1.1), (z.2.2, z.1.2))))).congr (fun _ => rfl)

theorem highCoreStage1Region_cost_le (prog1 : Prog) (z : HighPrepOut) :
    let out := z.1.2.2
    let L1 := out.2.2.1.1
    let T1 := out.2.2.1.2
    (highCoreStage1Region prog1).plan.cost z ≤
      300 * (L1 + 1) ^ 2 * (T1 + 1) +
      T1 * (300 * (L1 + 1) ^ 2 + 10 * L1 + 30) +
      35 * L1 + 2 * (VM.table (MachineKit.Portable.flat prog1)).length + 400 := by
  intro out L1 T1
  simp only [highCoreStage1Region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  have hsw := buildSeedWords1Region_cost out
  have hsd := seedStage1Bank_cost_le ((L1, T1), (z.1.2.1, out.2.1), z.2.1, schedSeedWords1 out, z.2.2.2)
  have htbl := Write.table_cost (VM.table (MachineKit.Portable.flat prog1)) 0
  set vm1 : VM.State :=
    ((T1, 0, 0, L1, T1, VM.table (MachineKit.Portable.flat prog1)),
     seed1Bank ((L1, T1), (z.1.2.1, out.2.1), z.2.1, schedSeedWords1 out, z.2.2.2))
  have hvm : MachineKit.Wide.machine.plan.cost vm1 ≤
      T1 * (300 * (L1 + 1) ^ 2 + 10 * L1 + 30) + 2 := by
    change (VM.region VM.binaryArithmetic).plan.cost vm1 + 1 ≤ _
    have h := wideVM_unconditional_cost vm1
    have h1 : VM.fuel vm1 = T1 := rfl
    have h2 : VM.width vm1.1 = L1 := rfl
    rw [h1, h2] at h
    omega
  have hrm := readStage1MetaRegion_cost_le
    ((L1, z.1.2.1 + 23 + out.2.2.2.2.2, out.1.2.2.2.2.2.2, z.1.1.2, z.1.1.1),
      MachineKit.Wide.simulate vm1)
  dsimp only [out, L1, T1] at hsw hsd htbl hvm hrm ⊢
  omega

noncomputable def highCoreStage2Fn (prog2 : Prog) (z : HighStage1RunOut) :
    Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  let m := z.1.1.1.2
  let baseLen := z.1.1.2.1
  let out := z.1.1.2.2
  let meta1 := z.1.2
  let a_num := meta1.2.1
  let b_num := meta1.2.2.1
  let ls := meta1.2.2.2
  let L1 := out.2.2.1.1
  let L2 := out.2.2.2.1.1
  let T2 := out.2.2.2.1.2
  let exps7 := out.2.1
  let inLen1 := baseLen + 23 + out.2.2.2.2.2
  let sw2 := schedSeedWords2 out a_num b_num
  let bank2_init := seed2Bank ((L2, T2), (L1, inLen1), (baseLen, exps7), ls, z.2.1, sw2, z.2.2)
  let tbl2 := VM.table (MachineKit.Portable.flat prog2)
  let bank2 := MachineKit.Wide.simulate ((T2, 0, 0, L2, T2, tbl2), bank2_init)
  let inLen2 := baseLen + 26 + 2 * (ls.1 + ls.2.1 + ls.2.2.1 + ls.2.2.2)
  let capOut := out.2.2.2.2.1
  readStage2Output (m, (L2, inLen2, capOut, bank2))

private lemma highCoreStage2Fn_eq_read (prog2 : Prog)
    (n m baseLen : ℕ) (out : SchedOut) (meta1 : Stage1Meta) (baseCode bank1 : List ℕ) :
    highCoreStage2Fn prog2 ((((n, m), baseLen, out), meta1), (baseCode, bank1)) =
      readStage2Output (m, (out.2.2.2.1.1,
        baseLen + 26 + 2 * (meta1.2.2.2.1 + meta1.2.2.2.2.1 + meta1.2.2.2.2.2.1 + meta1.2.2.2.2.2.2),
        out.2.2.2.2.1,
        MachineKit.Wide.simulate
          ((out.2.2.2.1.2, 0, 0, out.2.2.2.1.1, out.2.2.2.1.2,
            VM.table (MachineKit.Portable.flat prog2)),
           seed2Bank ((out.2.2.2.1.1, out.2.2.2.1.2),
             (out.2.2.1.1, baseLen + 23 + out.2.2.2.2.2),
             (baseLen, out.2.1), meta1.2.2.2, baseCode,
             schedSeedWords2 out meta1.2.1 meta1.2.2.1, bank1)))) := rfl

noncomputable def highCoreStage2Region (prog2 : Prog) : VerifiedRegion (highCoreStage2Fn prog2) :=
  let s1 := (verified_action(fun z : HighStage1RunOut =>
    ((z.1.1.2.2, (z.1.2.2.1, z.1.2.2.2.1)), z))).thenDo
    (buildSeedWords2Region.first HighStage1RunOut)
  let s2 := (s1.thenDo (verified_action(fun z : List ℕ × HighStage1RunOut =>
    let m := z.2.1.1.1.2
    let baseLen := z.2.1.1.2.1
    let out := z.2.1.1.2.2
    let ls := z.2.1.2.2.2.2
    let L1 := out.2.2.1.1
    let L2 := out.2.2.2.1.1
    let T2 := out.2.2.2.1.2
    let inLen1 := baseLen + 23 + out.2.2.2.2.2
    let inLen2 := baseLen + 26 + 2 * (ls.1 + ls.2.1 + ls.2.2.1 + ls.2.2.2)
    let capOut := out.2.2.2.2.1
    let s2in : Seed2In := ((L2, T2), (L1, inLen1), (baseLen, out.2.1), ls, z.2.2.1, z.1, z.2.2.2)
    (s2in, (m, L2, T2, inLen2, capOut))))).thenDo
    (seedStage2BankRegion.first (ℕ × ℕ × ℕ × ℕ × ℕ))
  let s3 := (s2.thenDo (verified_action(fun z : List ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) => (0, z)))).thenDo
    ((Write.tableRegion (VM.table (MachineKit.Portable.flat prog2))).first (List ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)))
  let s4 := (s3.thenDo (verified_moving_action(fun z : List ℕ × (List ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) =>
    let m := z.2.2.1
    let L2 := z.2.2.2.1
    let T2 := z.2.2.2.2.1
    let inLen2 := z.2.2.2.2.2.1
    let capOut := z.2.2.2.2.2.2
    let vm : VM.State := ((T2, 0, 0, L2, T2, z.1), z.2.1)
    (vm, (m, L2, inLen2, capOut))))).thenDo
    (MachineKit.Wide.machine.first (ℕ × ℕ × ℕ × ℕ))
  (s4.thenDo (verified_moving_action(fun z : List ℕ × (ℕ × ℕ × ℕ × ℕ) =>
    ((z.2.1, (z.2.2.1, z.2.2.2.1, z.2.2.2.2, z.1)) : ReadOut2In)))).thenDo
    readStage2OutputRegion |>.congr (fun _ => rfl)

theorem highCoreStage2Region_cost_le (prog2 : Prog) (z : HighStage1RunOut)
    (hbank2 :
      let baseLen := z.1.1.2.1
      let out := z.1.1.2.2
      let ls := z.1.2.2.2.2
      let L1 := out.2.2.1.1
      let L2 := out.2.2.2.1.1
      let T2 := out.2.2.2.1.2
      let inLen1 := baseLen + 23 + out.2.2.2.2.2
      let sw2 := schedSeedWords2 out z.1.2.2.1 z.1.2.2.2.1
      let b2i := seed2Bank ((L2, T2), (L1, inLen1), (baseLen, out.2.1), ls, z.2.1, sw2, z.2.2)
      (MachineKit.Wide.simulate ((T2, 0, 0, L2, T2, VM.table (MachineKit.Portable.flat prog2)), b2i)).length =
        (16 + T2 + T2) * L2)
    (hL2 : 1 ≤ z.1.1.2.2.2.2.2.1.1) :
    let m := z.1.1.1.2
    let out := z.1.1.2.2
    let L2 := out.2.2.2.1.1
    let T2 := out.2.2.2.1.2
    (highCoreStage2Region prog2).plan.cost z ≤
      300 * (L2 + 1) ^ 2 * (T2 + 1) +
      T2 * (300 * (L2 + 1) ^ 2 + 10 * L2 + 30) +
      (5 * L2 + 20) * (16 + 2 * T2) + 5 * m +
      2 * (VM.table (MachineKit.Portable.flat prog2)).length + 300 := by
  intro m out L2 T2
  simp only [highCoreStage2Region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  set baseLen := z.1.1.2.1
  set ls := z.1.2.2.2.2
  set L1 := out.2.2.1.1
  set inLen1 := baseLen + 23 + out.2.2.2.2.2
  set inLen2 := baseLen + 26 + 2 * (ls.1 + ls.2.1 + ls.2.2.1 + ls.2.2.2)
  set capOut := out.2.2.2.2.1
  set sw2 := schedSeedWords2 out z.1.2.2.1 z.1.2.2.2.1
  have hsw := buildSeedWords2Region_cost (out, (z.1.2.2.1, z.1.2.2.2.1))
  have hsd := seedStage2Bank_cost_le ((L2, T2), (L1, inLen1), (baseLen, out.2.1), ls, z.2.1, sw2, z.2.2)
  have htbl := Write.table_cost (VM.table (MachineKit.Portable.flat prog2)) 0
  set vm2 : VM.State :=
    ((T2, 0, 0, L2, T2, VM.table (MachineKit.Portable.flat prog2)),
     seed2Bank ((L2, T2), (L1, inLen1), (baseLen, out.2.1), ls, z.2.1, sw2, z.2.2))
  have hvm : MachineKit.Wide.machine.plan.cost vm2 ≤
      T2 * (300 * (L2 + 1) ^ 2 + 10 * L2 + 30) + 2 := by
    change (VM.region VM.binaryArithmetic).plan.cost vm2 + 1 ≤ _
    have h := wideVM_unconditional_cost vm2
    have h1 : VM.fuel vm2 = T2 := rfl
    have h2 : VM.width vm2.1 = L2 := rfl
    rw [h1, h2] at h
    omega
  have hro := readStage2OutputRegion_cost_le (m, (L2, inLen2, capOut, MachineKit.Wide.simulate vm2))
  have hcnt : Read.count (L2, inLen2, capOut, MachineKit.Wide.simulate vm2) ≤ 16 + 2 * T2 := by
    change max 5 ((MachineKit.Wide.simulate vm2).length / max 1 L2) ≤ 16 + 2 * T2
    rw [hbank2, max_eq_right hL2, Nat.mul_div_cancel _ (by omega)]
    have h2t : 16 + T2 + T2 = 16 + 2 * T2 := by omega
    rw [h2t]
    exact max_le (by omega) le_rfl
  have hro' : (5 * L2 + 20) * Read.count (L2, inLen2, capOut, MachineKit.Wide.simulate vm2) ≤
      (5 * L2 + 20) * (16 + 2 * T2) := Nat.mul_le_mul_left _ hcnt
  dsimp only [m, out, L2, T2, baseLen, ls, L1, inLen1, inLen2, capOut, sw2] at hsw hsd htbl hvm hro hro' ⊢
  omega

noncomputable def highCorePost1Fn (prog2 : Prog) (z : HighStage1RunOut) :
    Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  if z.1.2.1 = 1 then highCoreStage2Fn prog2 z else (0, 1, [], [])

noncomputable def highCorePost1Region (prog2 : Prog) : VerifiedRegion (highCorePost1Fn prog2) :=
  (VerifiedRegion.branch (fun z : HighStage1RunOut => z.1.2.1 = 1)
    (compile_checked_probe(fun z : HighStage1RunOut => z.1.2.1 = 1))
    (highCoreStage2Region prog2)
    constRejectStage1Region).congr (fun z => by
      by_cases h : z.1.2.1 = 1 <;> simp [highCorePost1Fn, h])

noncomputable def highCoreNonEmptyFn (P : ScheduleParams) (prog1 prog2 : Prog) (p : BasePair × List ℕ) :
    Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  highCorePost1Fn prog2 (highCoreStage1Fn prog1 (highCorePrepFn P p))

noncomputable def highCoreNonEmptyRegion (P : ScheduleParams) (prog1 prog2 : Prog) :
    VerifiedRegion (highCoreNonEmptyFn P prog1 prog2) :=
  ((highCorePrepRegion P).thenDo
    ((highCoreStage1Region prog1).thenDo (highCorePost1Region prog2))).congr (fun _ => rfl)

noncomputable def highCoreRunFn (P : ScheduleParams) (prog1 prog2 : Prog) (p : BasePair × List ℕ) :
    Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  if p.1.1.1.1.2.1 = 0 then (1, 1, [], []) else highCoreNonEmptyFn P prog1 prog2 p

noncomputable def highCoreRegionOf (P : ScheduleParams) (prog1 prog2 : Prog) :
    VerifiedRegion (highCoreRunFn P prog1 prog2) :=
  (VerifiedRegion.branch (fun p : BasePair × List ℕ => p.1.1.1.1.2.1 = 0)
    (compile_checked_probe(fun p : BasePair × List ℕ => p.1.1.1.1.2.1 = 0))
    constAcceptBaseRegion
    (highCoreNonEmptyRegion P prog1 prog2)).congr (fun p => by
      by_cases h : p.1.1.1.1.2.1 = 0 <;> simp [highCoreRunFn, h])

/-! ## 3. Complete `HighBundle (a : ℕ)` instantiating all wide regions & `ScheduleParams` -/

/-- Standalone extraction predicate (synthesizes `Code I ℕ` / `Code O ℕ` once). -/
def ExtractedSpec {I O : Type} [Code I ℕ] [Code O ℕ] (prog : Prog) (f : I → O)
    (budget : I → ℕ) (K C d : ℕ) : Prop :=
  ∀ x : I,
    let encX := Code.encode (Value := ℕ) x
    ∃ (y : O) (stf : NatState) (k W maxMem maxTape : ℕ),
      y = f x ∧
      NatRun (MachineKit.Portable.flat prog) W maxMem maxTape (initial encX) stf k ∧
      k + maxMem + maxTape + (Code.encode (Value := ℕ) y).length ≤ K * (budget x + 1) ∧
      W ≤ C * (inputMetric x + 2) ^ d ∧
      1 < W ∧ maxMem ≤ W ∧ maxTape ≤ W ∧
      (∀ i, (initial encX).tape i < W) ∧
      3 + 3 * (encX.length + (Code.encode (Value := ℕ) y).length) ≤ maxTape ∧
      (∀ i < 3 + 3 * encX.length, stf.tape i = (initial encX).tape i) ∧
      (∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
        let base := 3 + 3 * encX.length
        stf.tape (base + 3 * j) = 1 ∧
          stf.tape (base + 3 * j + 1) = (Code.encode (Value := ℕ) y)[j] ∧
          stf.tape (base + 3 * j + 2) = 0)

/-- Standalone clipped-evaluator spec. -/
def ClipEvalSpec (E_clip : Evaluator ClipStore) (A_clip_raw : ℕ) : Prop :=
  ∀ (P : CircuitBlocks) (s : CircuitStore) (W₀ k sMax : ℕ), s.Encodes P W₀ →
    (∀ B, P.width B ≤ k) → (∀ B, (P.circuit B).size ≤ sMax) →
    ∀ (p r_num r_den W_ext : ℕ),
      1 ≤ p → 0 < r_num → 0 < r_den →
      SignedRatio.Fits ((r_num, 0), r_den) W_ext →
      SignedRatio.Fits ((p * p, 0), 2) W_ext →
      Implements E_clip (clippedFamily P p ((r_num : ℝ) / r_den)) (s, (p, r_num, r_den))
        (65536 * (P.Q : ℝ) ^ 5 * (p : ℝ) ^ 2) (max W₀ W_ext)
        (clipWork A_clip_raw sMax k P.Q p) (clipExponent P.Q p)

/-- Standalone Stage 1 region spec. -/
def Stage1RegSpec (E_clip : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (R1 : VerifiedRegion (stage1Fn E_clip setupBuild))
    (copyCS : VerifiedRegion (fun s : ClipStore => (s, s)))
    (measureCS : VerifiedRegion (fun s : ClipStore => (s, RawMetricPlan.measure s)))
    (A_setup C_w C1_raw e1_raw : ℕ) : Prop :=
  ∀ (a_sub : ℕ) (ci : CoreInstance ClipStore) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (hE : Implements E_clip ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (w : WideSeeds) (hw : SeedsValid a_sub A_setup C_w Rpub ci.κ ci.W₀ w),
    let g : ArcRowsWords.Input :=
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))
    ∀ (num : ci.inst.G.Hub ≃ Fin (collapseGraph g).1),
      (∀ u : Fin ci.net.n,
        (collapseGraph g).2.getD u.val 0 = (ci.inst.G.collapseWith num u).val) →
      let I := ci.inst.joinWith ci.net.startFlow num
      ∃ (tapeNeed : ℕ) (goodTape : List (Fin 2) → Prop),
        tapeNeed ≤ C1_raw * (w.reps + 1) *
          (I.n + I.m * ci.arity + I.K + 1) *
          ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
          (Nat.sqrt (ci.net.U / ci.net.eps) + 1) *
          (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e1_raw ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ENNReal.ofReal (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N
            (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
            ENNReal.ofReal (1 / (Rpub : ℝ) ^ a_sub)) ∧
        (∀ (bits : List (Fin 2)), tapeNeed ≤ bits.length → goodTape bits →
          ∀ (T_q : ℕ),
            (∀ W b, W ≤ C1_raw * w.smallSum → b ≤ C1_raw * w.smallSum →
              ci.queryWork W b ≤ T_q) →
            let xs := bits.map Fin.val
            let inp : Stage1Input ClipStore := (ci.toParsed Rpub, w, ci.store, xs)
            C1_raw * (inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale) ^ e1_raw ≤
              w.metricCap →
            let out := stage1Fn E_clip setupBuild inp
            out.1 = 1 ∧
            Exit.flag out.2 = 1 ∧
            (∃ x1 : Exit.Call,
              out.2 = (Exit.exitRun E_clip (ci.store, x1)).2 ∧
              ExitStaticMatch x1.1 (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1 ∧
              x1.2.1 = (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.2.1 ∧
              Exit.collapse x1 = List.range x1.1.1.1) ∧
            R1.plan.cost inp ≤
              C1_raw * (w.reps + 1) *
                (copyCS.plan.cost ci.store + measureCS.plan.cost ci.store +
                  (ci.net.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1) *
                    ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
                    (Nat.sqrt (ci.net.U / ci.net.eps) + 1) + 1) *
                w.smallSum ^ e1_raw +
              C1_raw * w.fuel * (xs.length + 1))

/-- Standalone Stage 2 region spec. -/
def Stage2RegSpec (E_clip : Evaluator ClipStore)
    (R2 : VerifiedRegion (stage2Fn E_clip)) (C2_raw e2_raw : ℕ) : Prop :=
  ∀ (ci : CoreInstance ClipStore) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (hE : Implements E_clip ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (a_sub A_s C_w_s : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_sub A_s C_w_s Rpub ci.κ ci.W₀ w)
    (flowOut priceW : List FixedGrid.Parts)
    (T_q : ℕ),
    (∀ W b, W ≤ C2_raw * w.smallSum → b ≤ C2_raw * w.smallSum →
      ci.queryWork W b ≤ T_q) →
    R2.plan.cost (ci.toParsed Rpub, w, ci.store, flowOut, priceW) ≤
      C2_raw * (ci.net.n + ci.net.m + ci.J + ci.K * (1 + T_q) +
        flowOut.length + priceW.length + 1) *
        w.smallSum ^ e2_raw

/-- Bundled validity proposition for `(P, prog1, prog2)` (lives in `Prop`, avoiding
`structure` dependent-field `noConfusion` blowup). -/
def HighBundleValid (a : ℕ) (P : ScheduleParams) (prog1 prog2 : Prog) : Prop :=
  ∃ (E_clip : Evaluator ClipStore) (A_clip_raw : ℕ)
    (copyCirc : VerifiedRegion (fun s : CircuitStore => (s, s))) (C_circ : ℕ)
    (copyCS : VerifiedRegion (fun s : ClipStore => (s, s)))
    (measureCS : VerifiedRegion (fun s : ClipStore => (s, RawMetricPlan.measure s))) (C_cl : ℕ)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (R1 : VerifiedRegion (stage1Fn E_clip setupBuild)) (A_setup C_w C1_raw e1_raw : ℕ)
    (R2 : VerifiedRegion (stage2Fn E_clip)) (C2_raw e2_raw : ℕ)
    (K1_raw C1_ex_raw d1_ex_raw K2_raw C2_ex_raw d2_ex_raw : ℕ),
    let reg1 := highStage1Region E_clip setupBuild R1 R2 copyCirc
    let reg2 := highStage2Region E_clip R2 copyCirc
    prog1 = reg1.code.program ∧
    prog2 = reg2.code.program ∧
    P = {
      a_hier := a + 3
      A_setup := A_setup
      C_w := C_w
      C1 := max 100 (8 * C1_raw)
      e1 := max 1 e1_raw
      C2 := max 200 (4 * C2_raw)
      e2 := max 1 e2_raw
      A_clip := max 1 A_clip_raw
      C_sc := max C_circ C_cl
      C_sm := C_cl
      K1 := max 40 (8 * K1_raw)
      C1_ex := max 1 C1_ex_raw
      d1_ex := max 1 d1_ex_raw
      K2 := max 40 (8 * K2_raw)
      C2_ex := max 1 C2_ex_raw
      d2_ex := max 1 d2_ex_raw
    } ∧
    ClipEvalSpec E_clip A_clip_raw ∧
    (∀ s : CircuitStore, copyCirc.plan.cost s ≤ C_circ * (s.2.1.length + s.2.2.length + 1)) ∧
    (∀ s : ClipStore, copyCS.plan.cost s ≤ C_cl * (s.1.2.1.length + s.1.2.2.length + 1)) ∧
    (∀ s : ClipStore, measureCS.plan.cost s ≤ C_cl * (s.1.2.1.length + s.1.2.2.length + 1)) ∧
    Stage1RegSpec E_clip setupBuild R1 copyCS measureCS A_setup C_w C1_raw e1_raw ∧
    Stage2RegSpec E_clip R2 C2_raw e2_raw ∧
    ExtractedSpec prog1 (highStage1Fn E_clip setupBuild) (total reg1.plan.cost) K1_raw C1_ex_raw d1_ex_raw ∧
    ExtractedSpec prog2 (highStage2Fn E_clip) (total reg2.plan.cost) K2_raw C2_ex_raw d2_ex_raw

structure HighBundle (a : ℕ) where
  P : ScheduleParams
  prog1 : Prog
  prog2 : Prog
  valid : HighBundleValid a P prog1 prog2

namespace HighBundle

variable {a : ℕ} (B : HighBundle a)

noncomputable def run : BasePair × List ℕ → Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  highCoreRunFn B.P B.prog1 B.prog2

noncomputable def region : VerifiedRegion B.run :=
  highCoreRegionOf B.P B.prog1 B.prog2

end HighBundle

theorem mkHighBundle (a : ℕ) : Nonempty (HighBundle a) := by
  obtain ⟨E_clip, A_clip_raw, hclip, _⟩ := clip_implements
  obtain ⟨copyCirc, _, C_circ, hcopyCirc, _⟩ := BlockFlow.Word.Program.circuitStore_ops
  obtain ⟨copyCS, measureCS, C_cl, hcopyCS, hmeasCS⟩ := clipStore_ops
  obtain ⟨setupBuild, R1, A_setup, C_w, C1_raw, e1_raw, hstage1⟩ :=
    stage1_region E_clip copyCS measureCS
  obtain ⟨R2, C2_raw, e2_raw, hstage2⟩ := stage2_region E_clip
  let reg1 := highStage1Region E_clip setupBuild R1 R2 copyCirc
  let reg2 := highStage2Region E_clip R2 copyCirc
  letI := reg1.growth
  obtain ⟨K1_raw, C1_ex_raw, d1_ex_raw, hex1⟩ :=
    MachineKit.Wide.extract (reg1.code.certificate reg1.plan.correct)
  letI := reg2.growth
  obtain ⟨K2_raw, C2_ex_raw, d2_ex_raw, hex2⟩ :=
    MachineKit.Wide.extract (reg2.code.certificate reg2.plan.correct)
  let P : ScheduleParams := {
    a_hier := a + 3
    A_setup := A_setup
    C_w := C_w
    C1 := max 100 (8 * C1_raw)
    e1 := max 1 e1_raw
    C2 := max 200 (4 * C2_raw)
    e2 := max 1 e2_raw
    A_clip := max 1 A_clip_raw
    C_sc := max C_circ C_cl
    C_sm := C_cl
    K1 := max 40 (8 * K1_raw)
    C1_ex := max 1 C1_ex_raw
    d1_ex := max 1 d1_ex_raw
    K2 := max 40 (8 * K2_raw)
    C2_ex := max 1 C2_ex_raw
    d2_ex := max 1 d2_ex_raw
  }
  exact ⟨{
    P := P
    prog1 := reg1.code.program
    prog2 := reg2.code.program
    valid := ⟨E_clip, A_clip_raw, copyCirc, C_circ, copyCS, measureCS, C_cl,
      setupBuild, R1, A_setup, C_w, C1_raw, e1_raw, R2, C2_raw, e2_raw,
      K1_raw, C1_ex_raw, d1_ex_raw, K2_raw, C2_ex_raw, d2_ex_raw,
      rfl, rfl, rfl, hclip, hcopyCirc, hcopyCS, hmeasCS, hstage1, hstage2, hex1, hex2⟩
  }⟩

/-! ## 4. Helper lemmas: `m = 0` soundness, `capOut` word bound, clock domination, `tapeFraction` prefix -/

private theorem implements_mono_work {S : Type} [Layout S] [Code S ℕ] {E : Evaluator S}
    {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ} {T₁ T₂ H : ℕ → ℕ → ℕ}
    (h : Implements E F s κ W₀ T₁ H) (hm : ∀ W b, T₁ W b ≤ T₂ W b) :
    Implements E F s κ W₀ T₂ H :=
  ⟨h.one_le, fun B b W z xs hb hW hz hr =>
    let he := h.eval B b W z xs hb hW hz hr
    ⟨he.1.trans (hm W b), he.2⟩⟩

private theorem highInput_accepts_m0 (x : HighInput) (hm0 : x.1.m = 0) :
    HighInput.accepts x (1, 1, [], []) := by
  refine ⟨by decide, by simp [hm0], ⟨fun e => Fin.elim0 (hm0 ▸ e), fun v => ?_⟩, fun g _ => ?_⟩
  · have hbal := x.2.shape.net.balance v
    have h0 : x.1.graph.inflow
        (Formalgo.Algorithms.BlockConvexFlow.Word.Output.flow (m := x.1.m) (1, 1, [], [])) v = 0 := by
      unfold Digraph.inflow
      have he : IsEmpty (Fin x.1.m) := by rw [hm0]; infer_instance
      simp [Finset.univ_eq_empty]
    have h0s : x.1.graph.inflow x.1.start v = 0 := by
      unfold Digraph.inflow
      have he : IsEmpty (Fin x.1.m) := by rw [hm0]; infer_instance
      simp [Finset.univ_eq_empty]
    rw [h0s] at hbal
    rw [h0, ← hbal]; unfold NetData.val; simp
  · have heq : Formalgo.Algorithms.BlockConvexFlow.Word.Output.flow (m := x.1.m) (1, 1, [], []) = g :=
      funext fun e => Fin.elim0 (hm0 ▸ e)
    rw [heq, add_zero]
    have hnn : 0 ≤ ∑ B, x.1.values g B ^ x.1.p :=
      Finset.sum_nonneg fun B _ => pow_nonneg ((x.1.cost B).nonneg (fun j => by
        unfold CircData.load
        have he : IsEmpty (Fin x.1.m) := by rw [hm0]; infer_instance
        simp [Finset.univ_eq_empty])) _
    have hε : 0 ≤ x.1.ε := by unfold NetData.ε; positivity
    nlinarith only [hnn, hε]

private theorem stage2_accept_words_le_capOut (x : HighInput) (_hm : 1 ≤ x.1.m)
    {w : WideSeeds} (hB : w.B = 2 ^ Nat.clog 2 (ParsedHigh.ofHighData x.1).subR)
    {y : Formalgo.Algorithms.BlockConvexFlow.Word.Output}
    (h1 : y.1 = 1)
    (hden : y.2.1 = interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U)
    (hlen : y.2.2.1.length = x.1.m) (hpr : y.2.2.2 = [])
    (hmag : ∀ q ∈ y.2.2.1, q.1 ≤ x.1.U * y.2.1 ∧ q.2 ≤ x.1.U * y.2.1) :
    ∀ v ∈ Code.encode (Value := ℕ) y,
      v ≤ powNatSq256 ((ParsedHigh.ofHighData x.1).subR + 2) := by
  set h := ParsedHigh.ofHighData x.1
  set S := h.subR + 2
  have hR4 : 4 ≤ h.subR := highData_subR_ge_four x
  have hS6 : 6 ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  have hsubU_le : highSubU x.1 ≤ h.subR := by
    change highSubU x.1 ≤ 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU +
      2 * x.1.p * x.1.degree + 2 * x.1.size
    rw [ParsedHigh.subU_ofHighData]; omega
  have hU_le : x.1.U ≤ h.subR := by
    have : x.1.U ≤ highSubU x.1 := by
      unfold highSubU
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (highScaleMult_pos x.1))
    omega
  have hm_le : x.1.m ≤ h.subR := by
    change x.1.m ≤ 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU +
      2 * x.1.p * x.1.degree + 2 * x.1.size
    omega
  have hB_le : w.B ≤ S ^ 2 := by
    rw [hB]
    have h2 : 2 ^ Nat.clog 2 h.subR ≤ 2 * h.subR := two_pow_clog_le_two_mul h.subR (by omega)
    calc 2 ^ Nat.clog 2 h.subR ≤ 2 * h.subR := h2
      _ ≤ 6 * S := by omega
      _ ≤ S * S := Nat.mul_le_mul_right S hS6
      _ = S ^ 2 := (pow_two S).symm
  have hB120 : w.B ^ 120 ≤ S ^ 240 := by
    calc w.B ^ 120 ≤ (S ^ 2) ^ 120 := Nat.pow_le_pow_left hB_le 120
      _ = S ^ 240 := by rw [← pow_mul]
  have h64 : 64 ≤ S ^ 3 := by
    have : (64 : ℕ) ≤ 6 ^ 3 := by decide
    exact this.trans (Nat.pow_le_pow_left hS6 3)
  have hint : interiorDenom x.1 ≤ S ^ 5 := by
    unfold interiorDenom
    calc 64 * highSubU x.1 * x.1.U ≤ S ^ 3 * S * S :=
          Nat.mul_le_mul (Nat.mul_le_mul h64 (by omega)) (by omega)
      _ = S ^ 5 := by simp only [← pow_succ]
  have hUy : x.1.U * y.2.1 ≤ S ^ 256 := by
    rw [hden]
    have hmid : highSubU x.1 * w.B ^ 120 ≤ S ^ 241 := by
      calc highSubU x.1 * w.B ^ 120 ≤ S * S ^ 240 := Nat.mul_le_mul (by omega) hB120
        _ = S ^ 241 := (pow_succ' S 240).symm
    have hmid2 : interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) ≤ S ^ 246 := by
      calc interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) ≤ S ^ 5 * S ^ 241 :=
            Nat.mul_le_mul hint hmid
        _ = S ^ 246 := (pow_add S 5 241).symm
    have hmid3 : interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U ≤ S ^ 247 := by
      calc interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U ≤ S ^ 246 * S :=
            Nat.mul_le_mul hmid2 (by omega)
        _ = S ^ 247 := (pow_succ S 246).symm
    calc x.1.U * (interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U)
        ≤ S * S ^ 247 := Nat.mul_le_mul (by omega) hmid3
      _ = S ^ 248 := (pow_succ' S 247).symm
      _ ≤ S ^ 256 := Nat.pow_le_pow_right hS1 (by decide)
  have hy_le : y.2.1 ≤ S ^ 256 :=
    (Nat.le_mul_of_pos_left y.2.1 (highData_U_pos x)).trans hUy
  have h1_le : y.1 ≤ S ^ 256 := by rw [h1]; exact Nat.one_le_pow _ _ hS1
  have hlen_le : y.2.2.1.length ≤ S ^ 256 := by
    rw [hlen]; exact (by omega : x.1.m ≤ S).trans (Nat.le_self_pow (Nat.succ_ne_zero 255) S)
  rw [powNatSq256_eq]
  intro v hv
  rcases y with ⟨fl, den, fs, ps⟩
  dsimp only at h1_le hy_le hlen_le hpr hUy hmag hv
  subst hpr
  change v ∈ [fl] ++ ([den] ++ ((fs.length :: fs.flatMap (Code.encode (Value := ℕ))) ++ [0])) at hv
  simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | (rfl | ⟨q, hq, hvq⟩) | rfl
  · exact h1_le
  · exact hy_le
  · exact hlen_le
  · rcases q with ⟨q1, q2⟩
    change v ∈ [q1] ++ [q2] at hvq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvq
    have hmq := hmag (q1, q2) hq
    rcases hvq with rfl | rfl
    · exact hmq.1.trans hUy
    · exact hmq.2.trans hUy
  · exact Nat.zero_le _

private lemma le_add5 (a b c d e : ℕ) : b + c + d + e ≤ a + b + c + d + e := by omega
private lemma le_add6 (a b c d e f : ℕ) : b + c + d + e + f ≤ a + b + c + d + e + f := by omega

/-- Elementary base-length clock lower bounds directly from `highScheduleFn` on abstract `inp`. -/
private theorem highScheduleFn_inLen_le_clocks (P : ScheduleParams) (inp : SchedIn) :
    let n := inp.1.1.1
    let m := inp.1.1.2.1
    let baseLen := inp.2.2.1
    let xsLen := inp.2.2.2
    let out := highScheduleFn P inp
    P.K1 * (baseLen + 23 + xsLen + 20) + 50 ≤ out.2.2.1.2 ∧
    P.K2 * (baseLen + 26 + 4 * m + 4 * n + 20) + 50 ≤ out.2.2.2.1.2 := by
  unfold highScheduleFn
  dsimp only
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_add5 _ _ _ _ _)) 50,
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_add6 _ _ _ _ _ _)) 50⟩

/-- Elementary base-length clock lower bounds directly from `highScheduleFn`. -/
private theorem highSchedule_inLen_le_clocks (P : ScheduleParams) (x : HighInput) :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen 0)
    P.K1 * (baseLen + 43) + 50 ≤ out.2.2.1.2 ∧
    P.K2 * (baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20) + 50 ≤ out.2.2.2.1.2 := by
  intro h bs baseLen out
  have hcl := highScheduleFn_inLen_le_clocks P (schedInOf h bs baseLen 0)
  dsimp only [schedInOf] at hcl
  refine ⟨?_, hcl.2⟩
  have h43 : baseLen + 43 = baseLen + 23 + 0 + 20 := by omega
  rw [h43]; exact hcl.1

/-- Prefix projection preserves `tapeFraction` identically for any `tot ≤ N`. -/
theorem tapeFraction_take_eq (tot N : ℕ) (h : tot ≤ N) (bad : List Bool → Prop) :
    Formalgo.Algorithms.BlockConvexFlow.tapeFraction N (fun bs => bad (bs.take tot)) =
      Formalgo.Algorithms.BlockConvexFlow.tapeFraction tot bad := by
  classical
  unfold Formalgo.Algorithms.BlockConvexFlow.tapeFraction
  let d := N - tot
  have hN : N = tot + d := by omega
  let e : (Fin N → Fin 2) ≃ (Fin tot → Fin 2) × (Fin d → Fin 2) :=
    { toFun := fun b =>
        (fun i => b ⟨i.val, lt_of_lt_of_le i.isLt h⟩,
         fun j => b ⟨tot + j.val, by omega⟩)
      invFun := fun p i =>
        if hi : i.val < tot then p.1 ⟨i.val, hi⟩
        else p.2 ⟨i.val - tot, by omega⟩
      left_inv := fun b => by
        funext i; dsimp only; split_ifs with hi
        · rfl
        · congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨p1, p2⟩ => by
        ext i
        · simp [i.isLt]
        · have : ¬ (tot + i.val < tot) := by omega
          simp [this] }
  have htake : ∀ b : Fin N → Fin 2,
      ((List.ofFn b).map finTwoEquiv).take tot =
        (List.ofFn (e b).1).map finTwoEquiv := by
    intro b
    apply List.ext_getElem (by simp [h])
    intro i hi _
    simp [e, List.getElem_take]
  let SN := Finset.univ.filter (fun b : Fin N → Fin 2 =>
    bad (((List.ofFn b).map finTwoEquiv).take tot))
  let St := Finset.univ.filter (fun b : Fin tot → Fin 2 =>
    bad ((List.ofFn b).map finTwoEquiv))
  have hcard : SN.card = St.card * 2 ^ d := by
    have hbij : SN.card = (St ×ˢ (Finset.univ : Finset (Fin d → Fin 2))).card := by
      refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
      · intro b hb
        simp only [SN, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [htake b] at hb
        simpa [St] using hb
      · intro b1 _ b2 _ hEq; exact e.injective hEq
      · intro p hp
        simp only [Finset.mem_product, St, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [SN, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [htake (e.symm p), e.apply_symm_apply]
        exact hp
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  have heq_SN : (Finset.univ.filter (fun bits : Fin N → Fin 2 =>
      (fun bs => bad (bs.take tot)) ((List.ofFn bits).map finTwoEquiv))).card = SN.card := by
    rfl
  have heq_St : (Finset.univ.filter (fun bits : Fin tot → Fin 2 =>
      bad ((List.ofFn bits).map finTwoEquiv))).card = St.card := by
    rfl
  rw [heq_SN, heq_St, hcard, hN, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℚ) ^ d ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ hpow]

/-! ## 5. Stage 2 unconditional replay (holds on EVERY tape whenever `okFlag = 1`!) -/

private lemma decodeBankParts_mem_lt (L1 inLen1 : ℕ) (bank1 : List ℕ) (off len : ℕ) :
    ∀ q ∈ decodeBankParts L1 inLen1 bank1 off len, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1 := by
  intro q hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  exact ⟨bankWordVal_lt L1 inLen1 bank1 _, bankWordVal_lt L1 inLen1 bank1 _⟩

private lemma highScheduleFn_b_eval_eq (P : ScheduleParams) (inp : SchedIn) :
    (highScheduleFn P inp).1.2.2.1.2.2.1 = (highScheduleFn P inp).2.1.2.2.2.2.2.2 := by
  unfold highScheduleFn; rfl

private lemma scale_b_eval_eq (P : ScheduleParams) (inp : SchedIn) :
    Precision.scale (highScheduleFn P inp).1.2.2.1.2.2.1 =
      2 ^ (highScheduleFn P inp).2.1.2.2.2.2.2.2 := by
  rw [← highScheduleFn_b_eval_eq P inp]; rfl

private lemma add2_mono_first8 (a a' b b' c d e f g h : ℕ) (ha : a ≤ a') (hb : b ≤ b') :
    a + b + c + d + e + f + g + h ≤ a' + b' + c + d + e + f + g + h := by omega

private theorem seed_image_eq (T : ℕ) (xs : List ℕ) :
    seedValue T xs = VM.image T (initial xs) := by
  funext i
  unfold seedValue VM.image initial
  split_ifs <;> rfl

private lemma highCoreStage1Fn_eq_tuple_of (prog1 : Prog) (prep : HighPrepOut) :
    let st1 := highCoreStage1Fn prog1 prep
    st1 = ((prep.1, st1.1.2), (prep.2.2.1, st1.2.2)) ∧
    st1.1.2.2.1 ≤ prep.1.2.2.1.2.2.2.2.2.2 ∧
    st1.1.2.2.2.1 ≤ prep.1.2.2.1.2.2.2.2.2.2 ∧
    st1.1.2.2.2.2.1 ≤ prep.1.1.2 ∧
    st1.1.2.2.2.2.2.1 ≤ prep.1.1.1 ∧
    st1.1.2.2.2.2.2.2.1 ≤ prep.1.1.2 ∧
    st1.1.2.2.2.2.2.2.2 ≤ prep.1.1.1 :=
  ⟨rfl, min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_left _ _,
    min_le_left _ _⟩

private lemma highCoreStage1Fn_eq_tuple (P : ScheduleParams) (prog1 : Prog) (x : HighInput)
    (xs : List ℕ) :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen 0)
    let st1 := highCoreStage1Fn prog1 (highCorePrepFn P ((h, bs), xs))
    st1 = ((((x.1.n, x.1.m), baseLen, out), st1.1.2), (Code.encode (Value := ℕ) (h, bs), st1.2.2)) ∧
    st1.1.2.2.1 ≤ out.1.2.2.2.2.2.2 ∧
    st1.1.2.2.2.1 ≤ out.1.2.2.2.2.2.2 ∧
    st1.1.2.2.2.2.1 ≤ x.1.m ∧
    st1.1.2.2.2.2.2.1 ≤ x.1.n ∧
    st1.1.2.2.2.2.2.2.1 ≤ x.1.m ∧
    st1.1.2.2.2.2.2.2.2 ≤ x.1.n := by
  intro h bs baseLen out st1
  have hbl : baseCodeLen (h, bs) = baseLen := baseCodeLen_eq (h, bs)
  have hout : (highCorePrepFn P ((h, bs), xs)).1.2.2 = out := by
    change highScheduleFn P (schedInOf h bs (baseCodeLen (h, bs)) 0) = _
    rw [hbl]
  have hhdr : (highCorePrepFn P ((h, bs), xs)).1 = ((x.1.n, x.1.m), baseLen, out) := by
    change ((h.1.1.1, h.1.1.2.1), baseCodeLen (h, bs), (highCorePrepFn P ((h, bs), xs)).1.2.2) = _
    rw [hbl, hout]; rfl
  have hbase : (highCorePrepFn P ((h, bs), xs)).2.2.1 = Code.encode (Value := ℕ) (h, bs) := rfl
  have h0 := highCoreStage1Fn_eq_tuple_of prog1 (highCorePrepFn P ((h, bs), xs))
  refine ⟨?_, ?_, ?_, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2⟩
  · have heq := h0.1
    rw [hhdr, hbase] at heq
    exact heq
  · have h1 := h0.2.1; rw [hout] at h1; exact h1
  · have h2 := h0.2.2.1; rw [hout] at h2; exact h2

private lemma highStage1In_encode_length (h : ParsedHigh) (bs : CircuitStore)
    (w : WideSeeds) (ep : ℕ × ℕ × ℕ) (s1 s2 s3 : ℕ) (xs : List ℕ) :
    (Code.encode (Value := ℕ) ((h, bs, (w, ep, (s1, s2, s3)), xs) : HighStage1In)).length =
      (Code.encode (Value := ℕ) (h, bs)).length + 23 + xs.length := by
  have hlen_c : (Code.encode (Value := ℕ) ((h, bs, (w, ep, (s1, s2, s3)), xs) : HighStage1In)).length =
      (Code.encode (Value := ℕ) h).length + ((Code.encode (Value := ℕ) bs).length +
      (22 + (Code.encode (Value := ℕ) xs).length)) := by
    rcases w with ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩⟩
    rcases ep with ⟨ep1, ep2, ep3⟩
    simp only [Code.encode, List.length_append, List.length_cons, List.length_nil]
  have hxs_len : (Code.encode (Value := ℕ) xs).length = 1 + xs.length := by
    change (xs.length :: xs.flatMap (fun u : ℕ => [u])).length = 1 + xs.length
    simp; omega
  have hbl : (Code.encode (Value := ℕ) (h, bs)).length =
      (Code.encode (Value := ℕ) h).length + (Code.encode (Value := ℕ) bs).length := by
    change (Code.encode (Value := ℕ) h ++ Code.encode (Value := ℕ) bs).length = _
    exact List.length_append
  rw [hlen_c, hxs_len, hbl]
  omega

private lemma highStage2In_encode_length (h : ParsedHigh) (bs : CircuitStore)
    (w : WideSeeds) (ep : ℕ × ℕ × ℕ) (tps a b : ℕ)
    (cA cB : List FixedGrid.Parts × List FixedGrid.Parts) :
    (Code.encode (Value := ℕ) ((h, bs, (w, ep, tps), (a, b), cA, cB) : HighStage2In)).length =
      (Code.encode (Value := ℕ) (h, bs)).length + 26 +
        2 * (cA.1.length + cA.2.length + cB.1.length + cB.2.length) := by
  have hlen_c : (Code.encode (Value := ℕ) ((h, bs, (w, ep, tps), (a, b), cA, cB) : HighStage2In)).length =
      (Code.encode (Value := ℕ) h).length + ((Code.encode (Value := ℕ) bs).length +
      (20 + (2 + ((Code.encode (Value := ℕ) cA.1).length + (Code.encode (Value := ℕ) cA.2).length +
        ((Code.encode (Value := ℕ) cB.1).length + (Code.encode (Value := ℕ) cB.2).length))))) := by
    rcases w with ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩⟩
    rcases ep with ⟨ep1, ep2, ep3⟩
    simp only [Code.encode, List.length_append, List.length_cons, List.length_nil]
  have hpl : ∀ ps : List FixedGrid.Parts, (Code.encode (Value := ℕ) ps).length = 1 + 2 * ps.length := by
    intro ps
    change (ps.length :: ps.flatMap (Code.encode (Value := ℕ))).length = 1 + 2 * ps.length
    rw [List.length_cons]
    have : (ps.flatMap (Code.encode (Value := ℕ))).length = 2 * ps.length := by
      induction ps with
      | nil => simp
      | cons q tl ih =>
        rcases q with ⟨q1, q2⟩
        simp only [List.flatMap_cons, List.length_append]
        have hq : (Code.encode (Value := ℕ) (q1, q2)).length = 2 := by
          change ([q1] ++ [q2]).length = 2; rfl
        rw [hq, ih]; simp; omega
    omega
  have hbl : (Code.encode (Value := ℕ) (h, bs)).length =
      (Code.encode (Value := ℕ) h).length + (Code.encode (Value := ℕ) bs).length := by
    change (Code.encode (Value := ℕ) h ++ Code.encode (Value := ℕ) bs).length = _
    exact List.length_append
  rw [hlen_c, hpl, hpl, hpl, hpl, hbl]
  omega

private lemma highStage2Fn_eq_reject_of_ne_one (E : Evaluator ClipStore) (inp : HighStage2In)
    (h : (highStage2Fn E inp).1 ≠ 1) :
    highStage2Fn E inp = (0, 1, [], []) := by
  unfold highStage2Fn at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  · exfalso; exact h rfl
  · rfl
  · rfl
  · rfl

private lemma schedWideSeeds_pow_eq (o : SchedOut) :
    (schedWideSeeds o).B = 2 ^ o.2.1.1 ∧
    (schedWideSeeds o).Z = 2 ^ o.2.1.2.1 ∧
    (schedWideSeeds o).kappaPow = 2 ^ o.2.1.2.2.1 ∧
    (schedWideSeeds o).metricCap = 2 ^ o.2.1.2.2.2.1 ∧
    (schedWideSeeds o).hierWidthPow = 2 ^ o.2.1.2.2.2.2.1 ∧
    (schedWideSeeds o).floorScale = 2 ^ o.2.1.2.2.2.2.2.1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
private theorem highCore_stage2_replay_aux {a : ℕ} (P : ScheduleParams) (prog2 : Prog)
    (E_clip : Evaluator ClipStore) (A_clip_raw : ℕ)
    (copyCirc : VerifiedRegion (fun s : CircuitStore => (s, s))) (C_circ C_cl : ℕ)
    (A_setup C_w C1_raw e1_raw : ℕ)
    (R2 : VerifiedRegion (stage2Fn E_clip)) (C2_raw e2_raw : ℕ)
    (K1_raw C1_ex_raw d1_ex_raw K2_raw C2_ex_raw d2_ex_raw : ℕ)
    (hP : P = {
      a_hier := a + 3, A_setup := A_setup, C_w := C_w,
      C1 := max 100 (8 * C1_raw), e1 := max 1 e1_raw,
      C2 := max 200 (4 * C2_raw), e2 := max 1 e2_raw,
      A_clip := max 1 A_clip_raw, C_sc := max C_circ C_cl, C_sm := C_cl,
      K1 := max 40 (8 * K1_raw), C1_ex := max 1 C1_ex_raw, d1_ex := max 1 d1_ex_raw,
      K2 := max 40 (8 * K2_raw), C2_ex := max 1 C2_ex_raw, d2_ex := max 1 d2_ex_raw
    })
    (hclip : ClipEvalSpec E_clip A_clip_raw)
    (hcopyCirc : ∀ s : CircuitStore, copyCirc.plan.cost s ≤ C_circ * (s.2.1.length + s.2.2.length + 1))
    (hstage2 : Stage2RegSpec E_clip R2 C2_raw e2_raw)
    (hex2 : ExtractedSpec prog2 (highStage2Fn E_clip)
      (total (highStage2Region E_clip R2 copyCirc).plan.cost) K2_raw C2_ex_raw d2_ex_raw)
    (x : HighInput) (hm : 1 ≤ x.1.m)
    (meta1 : Stage1Meta) (bank1 : List ℕ) (out : SchedOut)
    (ha_le : meta1.2.1 ≤ out.1.2.2.2.2.2.2)
    (hb_le : meta1.2.2.1 ≤ out.1.2.2.2.2.2.2)
    (hls1 : meta1.2.2.2.1 ≤ x.1.m) (hls2 : meta1.2.2.2.2.1 ≤ x.1.n)
    (hls3 : meta1.2.2.2.2.2.1 ≤ x.1.m) (hls4 : meta1.2.2.2.2.2.2 ≤ x.1.n)
    (hL1_le_L2 : out.2.2.1.1 ≤ out.2.2.2.1.1)
    (hL2_met :
      let h := ParsedHigh.ofHighData x.1
      let bs := highCircuitStore x.1.toCircData
      let w := schedWideSeeds out
      let ep := (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2)
      let L1 := out.2.2.1.1
      ∀ a_num b_num, a_num ≤ out.1.2.2.2.2.2.2 → b_num ≤ out.1.2.2.2.2.2.2 →
        ∀ candA candB : List FixedGrid.Parts × List FixedGrid.Parts,
          candA.1.length ≤ x.1.m → candA.2.length ≤ x.1.n →
          candB.1.length ≤ x.1.m → candB.2.length ≤ x.1.n →
          (∀ q ∈ candA.1, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1) →
          (∀ q ∈ candA.2, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1) →
          (∀ q ∈ candB.1, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1) →
          (∀ q ∈ candB.2, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1) →
          P.C2_ex * (inputMetric ((h, bs, (w, ep, out.1.2.2.2.2.1), (a_num, b_num), candA, candB) : HighStage2In) + 2) ^ P.d2_ex ≤
            2 ^ out.2.2.2.1.1)
    (hWext_ex :
      ∃ W_ext : ℕ,
        (schedWideSeeds out).widthBase = max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext ∧
        x.1.p ≤ 2 ^ W_ext ∧
        x.1.p * x.1.p + 2 ≤ 2 ^ W_ext ∧
        max (8 * x.1.hi) (2 * x.1.U) * 2 ^ highBisectSteps x.1 ≤ 2 ^ W_ext)
    (hsv : SeedsValid P.a_hier P.A_setup P.C_w (ParsedHigh.ofHighData x.1).subR
      (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
      (schedWideSeeds out).widthBase (schedWideSeeds out))
    (htps_eq : out.1.2.2.2.2.1 = 2 ^ highBisectSteps x.1)
    (hb_eval_pos : 1 ≤ out.1.2.2.1.2.2.1)
    (hW_eval_ge : (schedWideSeeds out).widthBase ≤ out.1.2.2.1.2.2.2)
    (hW_eval_load : 2 * (x.1.m + 1) * x.1.U ^ 2 *
      (interiorDenom x.1 * (highSubU x.1 * (schedWideSeeds out).B ^ 120) * x.1.U ^ 2) ≤
      2 ^ out.1.2.2.1.2.2.2)
    (hb_eval_κ : 32 * (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2) ≤
      (Precision.scale out.1.2.2.1.2.2.1 : ℝ))
    (hb_eval_K : 64 * x.1.K ≤ Precision.scale out.1.2.2.1.2.2.1)
    (hcapOut_eq : out.2.2.2.2.1 = powNatSq256 ((ParsedHigh.ofHighData x.1).subR + 2))
    (hcapOut_lt_L2 : out.2.2.2.2.1 < 2 ^ out.2.2.2.1.1)
    (hexps_lt_L1 : out.2.1.1 < out.2.2.1.1)
    (hscale_b : Precision.scale out.1.2.2.1.2.2.1 = 2 ^ out.2.1.2.2.2.2.2.2)
    (hT_q2 : ∀ W b, W ≤ C2_raw * (schedWideSeeds out).smallSum → b ≤ C2_raw * (schedWideSeeds out).smallSum →
      clipWork P.A_clip x.1.size (blockArity x.1.block) (highCircuitStore x.1.toCircData).1 x.1.p W b ≤
        P.A_clip * (x.1.size + blockArity x.1.block + Nat.clog 2 (x.1.p + 1) + 1) *
          (2 * P.C2 * (schedWideSeeds out).smallSum + Nat.clog 2 ((highCircuitStore x.1.toCircData).1 + 1) + 1))
    (hT_ev : clipWork P.A_clip x.1.size (blockArity x.1.block) (highCircuitStore x.1.toCircData).1 x.1.p
        out.1.2.2.1.2.2.2 out.1.2.2.1.2.2.1 ≤
      P.A_clip * (x.1.size + blockArity x.1.block + Nat.clog 2 (x.1.p + 1) + 1) *
        (out.1.2.2.1.2.2.1 + out.1.2.2.1.2.2.2 + Nat.clog 2 ((highCircuitStore x.1.toCircData).1 + 1) + 1))
    (hT2_cost :
      let bs := highCircuitStore x.1.toCircData
      let w := schedWideSeeds out
      let tBase := x.1.size + blockArity x.1.block + Nat.clog 2 (x.1.p + 1) + 1
      let T_q2 := P.A_clip * tBase * (2 * P.C2 * w.smallSum + Nat.clog 2 (bs.1 + 1) + 1)
      let T_eval := P.A_clip * tBase * (out.1.2.2.1.2.2.1 + out.1.2.2.1.2.2.2 + Nat.clog 2 (bs.1 + 1) + 1)
      (4 * K2_raw) *
        (2 * C2_raw * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) +
          x.1.m + x.1.n + x.1.m + x.1.n + 1) * w.smallSum ^ P.e2 +
         2 * (P.C_sc * (bs.2.1.length + bs.2.2.length + 1)) +
         40 * x.1.m + 20 * x.1.n + 70 * x.1.J +
         2 * x.1.K * (T_eval + 10 * out.1.2.2.1.2.2.1 + 70) + 2 * (x.1.p + 1).log2 + 500 + 1) ≤
        out.2.2.2.1.2)
    (hT2_inLen : P.K2 * ((Code.encode (Value := ℕ) (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData)).length +
        26 + 4 * x.1.m + 4 * x.1.n + 20) + 50 ≤ out.2.2.2.1.2) :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let st1 : HighStage1RunOut := ((((x.1.n, x.1.m), baseLen, out), meta1), (Code.encode (Value := ℕ) (h, bs), bank1))
    let w := schedWideSeeds out
    let ep := (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2)
    let tps := out.1.2.2.2.2.1
    let L1 := out.2.2.1.1
    let L2 := out.2.2.2.1.1
    let T2 := out.2.2.2.1.2
    let inLen1 := baseLen + 23 + out.2.2.2.2.2
    let a_num := meta1.2.1
    let b_num := meta1.2.2.1
    let ls := meta1.2.2.2
    let candA := (decodeBankParts L1 inLen1 bank1 0 ls.1,
                  decodeBankParts L1 inLen1 bank1 (1 + 2 * ls.1) ls.2.1)
    let candB := (decodeBankParts L1 inLen1 bank1 ((1 + 2 * ls.1) + 1 + 2 * ls.2.1) ls.2.2.1,
                  decodeBankParts L1 inLen1 bank1 (((1 + 2 * ls.1) + 1 + 2 * ls.2.1) + 1 + 2 * ls.2.2.1) ls.2.2.2)
    let inp2 : HighStage2In := (h, bs, (w, ep, tps), (a_num, b_num), candA, candB)
    let y2 := highStage2Fn E_clip inp2
    let b2i := seed2Bank ((L2, T2), (L1, inLen1), (baseLen, out.2.1), ls, Code.encode (Value := ℕ) (h, bs),
        schedSeedWords2 out a_num b_num, bank1)
    let bank2 := MachineKit.Wide.simulate ((T2, 0, 0, L2, T2, VM.table (MachineKit.Portable.flat prog2)), b2i)
    bank2.length = (16 + T2 + T2) * L2 ∧
    highCoreStage2Fn prog2 st1 = (if y2.1 = 1 ∧ 0 < y2.2.1 then y2 else (0, 1, [], [])) ∧
    (y2.1 = 1 → HighInput.accepts x y2) ∧
    (∀ v ∈ Code.encode (Value := ℕ) (highCoreStage2Fn prog2 st1),
      v ≤ out.2.2.2.2.1) ∧
    (highCoreStage2Fn prog2 st1).2.2.1.length ≤ x.1.m ∧
    (highCoreStage2Fn prog2 st1).2.2.2 = [] := by
  intro h bs baseLen st1 w ep tps L1 L2 T2 inLen1 a_num b_num ls candA candB inp2 y2 b2i bank2
  have hA1_len : candA.1.length = ls.1 := decodeBankParts_length ..
  have hA2_len : candA.2.length = ls.2.1 := decodeBankParts_length ..
  have hB1_len : candB.1.length = ls.2.2.1 := decodeBankParts_length ..
  have hB2_len : candB.2.length = ls.2.2.2 := decodeBankParts_length ..
  have hA1_lt : ∀ q ∈ candA.1, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1 := decodeBankParts_mem_lt _ _ _ _ _
  have hA2_lt : ∀ q ∈ candA.2, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1 := decodeBankParts_mem_lt _ _ _ _ _
  have hB1_lt : ∀ q ∈ candB.1, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1 := decodeBankParts_mem_lt _ _ _ _ _
  have hB2_lt : ∀ q ∈ candB.2, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1 := decodeBankParts_mem_lt _ _ _ _ _
  -- Step 1: `b2i = MachineKit.Wide.seed L2 T2 (Code.encode inp2)`
  have hpow_w := schedWideSeeds_pow_eq out
  have hb2i_eq : b2i = MachineKit.Wide.seed L2 T2 (Code.encode (Value := ℕ) inp2) := by
    exact seed2Bank_exact L2 T2 L1 inLen1 h bs w out.1.2.2.1.2.2.1 out.1.2.2.1.2.2.2 tps
      a_num b_num ls.1 ls.2.1 ls.2.2.1 ls.2.2.2 bank1 out.2.1
      hpow_w.1 hpow_w.2.1 hpow_w.2.2.1 hpow_w.2.2.2.1 hpow_w.2.2.2.2.1 hpow_w.2.2.2.2.2 hscale_b
  -- Step 2: `L2` covers `W_2` and `T2` covers `k_2 + maxMem_2 + maxTape_2 + outLen_2`
  obtain ⟨y2', stf2, k2, W2, maxMem2, maxTape2, hy2', hrun2, hcost2, hW2, hW2_gt, hmem2, htape2,
    hinit2, hroom2, _, hout2⟩ := hex2 inp2
  have hW2_le : W2 ≤ 2 ^ L2 := by
    have hL2m := hL2_met a_num b_num ha_le hb_le candA candB
      (hA1_len ▸ hls1) (hA2_len ▸ hls2) (hB1_len ▸ hls3) (hB2_len ▸ hls4)
      hA1_lt hA2_lt hB1_lt hB2_lt
    have hC2 : C2_ex_raw ≤ P.C2_ex := by rw [hP]; exact le_max_right 1 _
    have hd2 : d2_ex_raw ≤ P.d2_ex := by rw [hP]; exact le_max_right 1 _
    have h1 : C2_ex_raw * (inputMetric inp2 + 2) ^ d2_ex_raw ≤
        P.C2_ex * (inputMetric inp2 + 2) ^ P.d2_ex :=
      Nat.mul_le_mul hC2 (Nat.pow_le_pow_right (by omega) hd2)
    exact hW2.trans (h1.trans hL2m)
  -- Uniform `Implements` + `highStage2_cost_le`
  obtain ⟨W_ext, hW0_eq, hWext_p, hWext_pp, hWext_r⟩ := hWext_ex
  have hE_unif : ∀ r_num r_den : ℕ, 0 < r_num → 0 < r_den → r_num ≤ 2 ^ W_ext → r_den ≤ 2 ^ W_ext →
      Implements E_clip
        (clippedFamily (highCircuitBlocks x.1.toCircData x.2.shape) x.1.p ((r_num : ℝ) / r_den))
        (bs, (x.1.p, r_num, r_den))
        (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
        (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext)
        (clipWork P.A_clip x.1.size (blockArity x.1.block)
          (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p)
        (clipExponent (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p) := by
    intro r_num r_den hrn hrd hrnW hrdW
    have h0 := hclip (highCircuitBlocks x.1.toCircData x.2.shape) bs
      (2 * Nat.clog 2 (x.1.U + 1) + 1) (blockArity x.1.block) x.1.size
      (highCircuitStore_encodes x.1.toCircData x.2.shape)
      (fun B' => le_trans (Finset.le_sup (f := fun B => (members x.1.block B).card) (Finset.mem_univ B'))
        (le_max_right 1 _))
      (fun B' => Finset.le_sup (f := fun B => (x.1.cost B).circuit.size) (Finset.mem_univ B'))
      x.1.p r_num r_den W_ext x.2.exponent hrn hrd
      ⟨by change r_num + 0 ≤ 2 ^ W_ext; omega, hrdW⟩
      ⟨by change x.1.p * x.1.p + 0 ≤ 2 ^ W_ext; omega, by omega⟩
    refine implements_mono_work h0 (fun W b => ?_)
    unfold clipWork
    have hAc : A_clip_raw ≤ P.A_clip := by rw [hP]; exact le_max_right 1 _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hAc)
  have hw_seeds : SeedsValid P.a_hier P.A_setup P.C_w h.subR
      (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
      (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext) w := by
    rw [← hW0_eq]; exact hsv
  have hStage2_cost : (highStage2Region E_clip R2 copyCirc).plan.cost inp2 ≤
      2 * C2_raw * (x.1.n + x.1.m + x.1.J + x.1.K * (1 +
        P.A_clip * (x.1.size + blockArity x.1.block + Nat.clog 2 (x.1.p + 1) + 1) *
          (2 * P.C2 * w.smallSum + Nat.clog 2 (bs.1 + 1) + 1)) +
        x.1.m + x.1.n + x.1.m + x.1.n + 1) * w.smallSum ^ P.e2 +
      2 * (P.C_sc * (bs.2.1.length + bs.2.2.length + 1)) +
      40 * x.1.m + 20 * x.1.n + 70 * x.1.J +
      2 * x.1.K * (P.A_clip * (x.1.size + blockArity x.1.block + Nat.clog 2 (x.1.p + 1) + 1) *
        (out.1.2.2.1.2.2.1 + out.1.2.2.1.2.2.2 + Nat.clog 2 (bs.1 + 1) + 1) +
        10 * out.1.2.2.1.2.2.1 + 70) +
      2 * (x.1.p + 1).log2 + 500 := by
    have hc2 := highStage2_cost_le E_clip R2 C2_raw P.e2 copyCirc
      (fun ci hm' Rpub hR2 hRdims hRcurv hE' a_s A_s C_w_s w' hw' fl pr Tq hTq => by
        have hR2' := hstage2 ci hm' Rpub hR2 hRdims hRcurv hE' a_s A_s C_w_s w' hw' fl pr Tq hTq
        have hss1 : 1 ≤ w'.smallSum := by unfold WideSeeds.smallSum; omega
        have he2 : e2_raw ≤ P.e2 := by rw [hP]; exact le_max_right 1 _
        exact hR2'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hss1 he2)))
      x hm P.a_hier P.A_setup P.C_w W_ext P.A_clip w
      out.1.2.2.1.2.2.1 out.1.2.2.1.2.2.2 tps a_num b_num candA candB
      (by dsimp only [tps]; rw [htps_eq]; exact hWext_r) hE_unif hw_seeds
      hb_eval_pos (by rw [← hW0_eq]; exact hW_eval_ge)
      hW_eval_load hb_eval_κ hb_eval_K _ hT_q2 _ hT_ev
    have hcopy_le : copyCirc.plan.cost bs ≤
        P.C_sc * (bs.2.1.length + bs.2.2.length + 1) := by
      have hsc : C_circ ≤ P.C_sc := by rw [hP]; exact le_max_left _ _
      exact (hcopyCirc bs).trans (Nat.mul_le_mul_right _ hsc)
    have hmul2 : 2 * C2_raw * (x.1.n + x.1.m + x.1.J + x.1.K * (1 +
        P.A_clip * (x.1.size + blockArity x.1.block + Nat.clog 2 (x.1.p + 1) + 1) *
          (2 * P.C2 * w.smallSum + Nat.clog 2 (bs.1 + 1) + 1)) +
        candA.1.length + candA.2.length + candB.1.length + candB.2.length + 1) * w.smallSum ^ P.e2 ≤
        2 * C2_raw * (x.1.n + x.1.m + x.1.J + x.1.K * (1 +
        P.A_clip * (x.1.size + blockArity x.1.block + Nat.clog 2 (x.1.p + 1) + 1) *
          (2 * P.C2 * w.smallSum + Nat.clog 2 (bs.1 + 1) + 1)) +
        x.1.m + x.1.n + x.1.m + x.1.n + 1) * w.smallSum ^ P.e2 := by
      have hlen_le : ∀ (base a b c d a' b' c' d' : ℕ), a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' →
          base + a + b + c + d + 1 ≤ base + a' + b' + c' + d' + 1 := by
        intro base a b c d a' b' c' d' ha hb hc hd; omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (hlen_le _ _ _ _ _ _ _ _ _ (hA1_len ▸ hls1) (hA2_len ▸ hls2) (hB1_len ▸ hls3) (hB2_len ▸ hls4)))
    have h2copy := Nat.mul_le_mul_left 2 hcopy_le
    exact hc2.trans (add2_mono_first8 _ _ _ _ (40 * x.1.m) (20 * x.1.n) (70 * x.1.J)
      (2 * x.1.K * (P.A_clip * (x.1.size + blockArity x.1.block + Nat.clog 2 (x.1.p + 1) + 1) *
        (out.1.2.2.1.2.2.1 + out.1.2.2.1.2.2.2 + Nat.clog 2 (bs.1 + 1) + 1) +
        10 * out.1.2.2.1.2.2.1 + 70))
      (2 * (x.1.p + 1).log2) 500 hmul2 h2copy)
  have hinLen2_eq : (Code.encode (Value := ℕ) inp2).length =
      baseLen + 26 + 2 * (ls.1 + ls.2.1 + ls.2.2.1 + ls.2.2.2) := by
    have hlen := highStage2In_encode_length h bs w ep tps a_num b_num candA candB
    rw [hA1_len, hA2_len, hB1_len, hB2_len] at hlen
    exact hlen
  have hbudget2_le : K2_raw * (total (highStage2Region E_clip R2 copyCirc).plan.cost inp2 + 1) ≤ T2 := by
    unfold total
    have h1 : 4 * K2_raw * ((highStage2Region E_clip R2 copyCirc).plan.cost inp2 + 1) ≤ T2 :=
      (Nat.mul_le_mul_left (4 * K2_raw) (Nat.add_le_add_right hStage2_cost 1)).trans hT2_cost
    have h2 : 8 * K2_raw * ((Code.encode (Value := ℕ) inp2).length + 1) ≤ T2 := by
      have hK2 : 8 * K2_raw ≤ P.K2 := by rw [hP]; exact le_max_right 40 _
      have hlen2 : (Code.encode (Value := ℕ) inp2).length + 1 ≤
          baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20 := by
        rw [hinLen2_eq]; dsimp only [ls]; omega
      exact (Nat.mul_le_mul hK2 hlen2).trans ((Nat.le_add_right _ 50).trans hT2_inLen)
    have hsplit : K2_raw * ((highStage2Region E_clip R2 copyCirc).plan.cost inp2 + (Code.encode (Value := ℕ) inp2).length + 1 + 1) =
        K2_raw * ((highStage2Region E_clip R2 copyCirc).plan.cost inp2 + 1) + K2_raw * ((Code.encode (Value := ℕ) inp2).length + 1) := by ring
    rw [hsplit]
    have h2le : ∀ (a b T : ℕ), 4 * a ≤ T → 8 * b ≤ T → a + b ≤ T := by
      intro a b T ha hb; omega
    exact h2le _ _ T2 (by simpa only [Nat.mul_assoc] using h1) (by simpa only [Nat.mul_assoc] using h2)
  have hsum2_le : k2 + maxMem2 + maxTape2 + (Code.encode (Value := ℕ) y2').length ≤ T2 :=
    hcost2.trans hbudget2_le
  -- Step 3: Replay Stage 2 VM via `VM.interpret` + `MachineKit.Wide.execute`
  obtain ⟨K_vm, d_vm, hpriced⟩ := VM.binaryArithmetic.priced
  have hf2 : VM.Fits L2 (VM.image T2 (initial (Code.encode (Value := ℕ) inp2))) := by
    rw [← seed_image_eq]
    intro i
    exact (seed_value_lt _ _ (by omega : 0 < W2) hinit2 i).trans_le hW2_le
  have hrp2 : Bank.Rep L2 (VM.slots T2)
      (VM.image T2 (initial (Code.encode (Value := ℕ) inp2)))
      (MachineKit.Wide.seed L2 T2 (Code.encode (Value := ℕ) inp2)) := by
    rw [← seed_image_eq]
    exact seed_rep _ _ _
  have htr2 := VM.interpret hrun2 hW2_le (by omega : maxMem2 ≤ T2) (by omega : maxTape2 ≤ T2) hf2
  obtain ⟨hrep2, _⟩ := MachineKit.Wide.execute hpriced htr2 hf2 hrp2 (by omega : k2 ≤ T2)
  have hbank2_rep : Bank.Rep L2 (16 + T2 + T2) (VM.image T2 stf2) bank2 := by
    dsimp only [bank2]; rw [hb2i_eq]; exact hrep2
  -- Step 4: Soundness + word cap for `y2`
  have hsound2 := highStage2_sound E_clip x hm P.a_hier P.A_setup P.C_w
    W_ext P.A_clip w out.1.2.2.1.2.2.1 out.1.2.2.1.2.2.2 tps a_num b_num candA candB
    hWext_p (by dsimp only [tps]; rw [htps_eq]; exact hWext_r) hE_unif hw_seeds
    hb_eval_pos (by rw [← hW0_eq]; exact hW_eval_ge)
    hW_eval_load hb_eval_κ hb_eval_K
  have hy2_eq : y2' = y2 := hy2'
  subst hy2_eq
  have hy2_shape : y2.2.2.1.length ≤ x.1.m ∧ y2.2.2.2 = [] ∧
      ∀ v ∈ Code.encode (Value := ℕ) y2, v ≤ out.2.2.2.2.1 := by
    by_cases hy1 : y2.1 = 1
    · obtain ⟨hden2, hlen2, hpr2, hmag2⟩ := hsound2.2 hy1
      refine ⟨hlen2.le, hpr2, ?_⟩
      rw [hcapOut_eq]
      exact stage2_accept_words_le_capOut x hm
        (by have hB := hsv.B_eq; rw [hsv.ell_eq, scaleBits_natCast] at hB; exact hB)
        hy1 hden2 hlen2 hpr2 hmag2
    · have hy0 : y2 = (0, 1, [], []) := highStage2Fn_eq_reject_of_ne_one E_clip inp2 hy1
      rw [hy0]
      refine ⟨Nat.zero_le _, rfl, fun v hv => ?_⟩
      rw [hcapOut_eq, powNatSq256_eq]
      have hS1 : 1 ≤ (h.subR + 2) ^ 256 := Nat.one_le_pow _ _ (Nat.le_add_left 1 _)
      change v ∈ [0, 1, 0, 0] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Nat.zero_le _
      · exact hS1
      · exact Nat.zero_le _
      · exact Nat.zero_le _
  have hfit2 : ∀ v ∈ Code.encode (Value := ℕ) y2, v < 2 ^ L2 := fun v hv =>
    (hy2_shape.2.2 v hv).trans_lt hcapOut_lt_L2
  have hL2_pos : 1 ≤ L2 := by
    omega
  have hread2 := readStage2Output_exact (m := x.1.m) (L2 := L2) (T2 := T2)
    (inLen2 := baseLen + 26 + 2 * (ls.1 + ls.2.1 + ls.2.2.1 + ls.2.2.2))
    (capOut := out.2.2.2.2.1) hbank2_rep y2 hL2_pos
    (by rw [← hinLen2_eq]; exact hroom2.trans (by omega))
    hfit2 hy2_shape.2.2
    (fun j hj => by
      have hidx : 3 + 3 * (baseLen + 26 + 2 * (ls.1 + ls.2.1 + ls.2.2.1 + ls.2.2.2)) + 3 * j + 1 < T2 := by
        rw [← hinLen2_eq]; exact lt_of_lt_of_le (by omega) (hroom2.trans (by omega))
      have hrt := VM.read_tape T2 stf2 hidx
      rw [hrt]
      have ho := (hout2 j hj).2.1
      rw [hinLen2_eq] at ho
      exact ho)
    hy2_shape.1 hy2_shape.2.1
  have hstage2_eq : highCoreStage2Fn prog2 st1 =
      if y2.1 = 1 ∧ 0 < y2.2.1 then y2 else (0, 1, [], []) :=
    (highCoreStage2Fn_eq_read prog2 x.1.n x.1.m baseLen out meta1
      (Code.encode (Value := ℕ) (h, bs)) bank1).trans hread2
  refine ⟨hbank2_rep.1, hstage2_eq, hsound2.1, ?_, ?_, ?_⟩
  · rw [hstage2_eq]; split_ifs
    · exact hy2_shape.2.2
    · intro v hv
      rw [hcapOut_eq, powNatSq256_eq]
      have hS1 : 1 ≤ (h.subR + 2) ^ 256 := Nat.one_le_pow _ _ (Nat.le_add_left 1 _)
      change v ∈ [0, 1, 0, 0] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Nat.zero_le _
      · exact hS1
      · exact Nat.zero_le _
      · exact Nat.zero_le _
  · rw [hstage2_eq]; split_ifs
    · exact hy2_shape.1
    · exact Nat.zero_le _
  · rw [hstage2_eq]; split_ifs
    · exact hy2_shape.2.1
    · rfl

private theorem highCore_stage2_replay {a : ℕ} (P : ScheduleParams) (prog2 : Prog)
    (E_clip : Evaluator ClipStore) (A_clip_raw : ℕ)
    (copyCirc : VerifiedRegion (fun s : CircuitStore => (s, s))) (C_circ C_cl : ℕ)
    (A_setup C_w C1_raw e1_raw : ℕ)
    (R2 : VerifiedRegion (stage2Fn E_clip)) (C2_raw e2_raw : ℕ)
    (K1_raw C1_ex_raw d1_ex_raw K2_raw C2_ex_raw d2_ex_raw : ℕ)
    (hP : P = {
      a_hier := a + 3, A_setup := A_setup, C_w := C_w,
      C1 := max 100 (8 * C1_raw), e1 := max 1 e1_raw,
      C2 := max 200 (4 * C2_raw), e2 := max 1 e2_raw,
      A_clip := max 1 A_clip_raw, C_sc := max C_circ C_cl, C_sm := C_cl,
      K1 := max 40 (8 * K1_raw), C1_ex := max 1 C1_ex_raw, d1_ex := max 1 d1_ex_raw,
      K2 := max 40 (8 * K2_raw), C2_ex := max 1 C2_ex_raw, d2_ex := max 1 d2_ex_raw
    })
    (hclip : ClipEvalSpec E_clip A_clip_raw)
    (hcopyCirc : ∀ s : CircuitStore, copyCirc.plan.cost s ≤ C_circ * (s.2.1.length + s.2.2.length + 1))
    (hstage2 : Stage2RegSpec E_clip R2 C2_raw e2_raw)
    (hex2 : ExtractedSpec prog2 (highStage2Fn E_clip)
      (total (highStage2Region E_clip R2 copyCirc).plan.cost) K2_raw C2_ex_raw d2_ex_raw)
    (x : HighInput) (hm : 1 ≤ x.1.m)
    (meta1 : Stage1Meta) (bank1 : List ℕ)
    (ha_le : meta1.2.1 ≤ (highScheduleFn P (schedInOf (ParsedHigh.ofHighData x.1)
      (highCircuitStore x.1.toCircData)
      (Code.encode (Value := ℕ) (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData)).length 0)).1.2.2.2.2.2.2)
    (hb_le : meta1.2.2.1 ≤ (highScheduleFn P (schedInOf (ParsedHigh.ofHighData x.1)
      (highCircuitStore x.1.toCircData)
      (Code.encode (Value := ℕ) (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData)).length 0)).1.2.2.2.2.2.2)
    (hls1 : meta1.2.2.2.1 ≤ x.1.m) (hls2 : meta1.2.2.2.2.1 ≤ x.1.n)
    (hls3 : meta1.2.2.2.2.2.1 ≤ x.1.m) (hls4 : meta1.2.2.2.2.2.2 ≤ x.1.n) :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen 0)
    let st1 : HighStage1RunOut := ((((x.1.n, x.1.m), baseLen, out), meta1), (Code.encode (Value := ℕ) (h, bs), bank1))
    let w := schedWideSeeds out
    let ep := (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2)
    let tps := out.1.2.2.2.2.1
    let L1 := out.2.2.1.1
    let L2 := out.2.2.2.1.1
    let T2 := out.2.2.2.1.2
    let inLen1 := baseLen + 23 + out.2.2.2.2.2
    let a_num := meta1.2.1
    let b_num := meta1.2.2.1
    let ls := meta1.2.2.2
    let candA := (decodeBankParts L1 inLen1 bank1 0 ls.1,
                  decodeBankParts L1 inLen1 bank1 (1 + 2 * ls.1) ls.2.1)
    let candB := (decodeBankParts L1 inLen1 bank1 ((1 + 2 * ls.1) + 1 + 2 * ls.2.1) ls.2.2.1,
                  decodeBankParts L1 inLen1 bank1 (((1 + 2 * ls.1) + 1 + 2 * ls.2.1) + 1 + 2 * ls.2.2.1) ls.2.2.2)
    let inp2 : HighStage2In := (h, bs, (w, ep, tps), (a_num, b_num), candA, candB)
    let y2 := highStage2Fn E_clip inp2
    let b2i := seed2Bank ((L2, T2), (L1, inLen1), (baseLen, out.2.1), ls, Code.encode (Value := ℕ) (h, bs),
        schedSeedWords2 out a_num b_num, bank1)
    let bank2 := MachineKit.Wide.simulate ((T2, 0, 0, L2, T2, VM.table (MachineKit.Portable.flat prog2)), b2i)
    bank2.length = (16 + T2 + T2) * L2 ∧
    highCoreStage2Fn prog2 st1 = (if y2.1 = 1 ∧ 0 < y2.2.1 then y2 else (0, 1, [], [])) ∧
    (y2.1 = 1 → HighInput.accepts x y2) ∧
    (∀ v ∈ Code.encode (Value := ℕ) (highCoreStage2Fn prog2 st1),
      v ≤ out.2.2.2.2.1) ∧
    (highCoreStage2Fn prog2 st1).2.2.1.length ≤ x.1.m ∧
    (highCoreStage2Fn prog2 st1).2.2.2 = [] := by
  have hval := highSchedule_valid P x hm 0
  have hclk := highSchedule_query_tape_clocks P C1_raw C2_raw (4 * K1_raw) (4 * K2_raw)
    (by rw [hP]; exact le_max_left 1 _) (by rw [hP]) (by rw [hP])
    (by rw [hP]; dsimp only; omega) (by rw [hP]; dsimp only; omega)
    (by rw [hP]; exact le_max_left 1 _) x hm 0
  have hinLen_clks := highSchedule_inLen_le_clocks P x
  exact highCore_stage2_replay_aux P prog2 E_clip A_clip_raw copyCirc C_circ C_cl
    A_setup C_w C1_raw e1_raw R2 C2_raw e2_raw K1_raw C1_ex_raw d1_ex_raw K2_raw C2_ex_raw d2_ex_raw
    hP hclip hcopyCirc hstage2 hex2 x hm meta1 bank1
    (highScheduleFn P (schedInOf (ParsedHigh.ofHighData x.1) (highCircuitStore x.1.toCircData)
      (Code.encode (Value := ℕ) (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData)).length 0))
    ha_le hb_le hls1 hls2 hls3 hls4
    hval.L1_le_L2 hval.L2_metric hval.W_ext_exists hval.seeds_valid hval.tps_eq
    hval.b_eval_pos hval.W_eval_ge hval.W_eval_load hval.b_eval_κ hval.b_eval_K
    hval.capOut_eq hval.capOut_lt_L2 hval.exps_lt_L1.1
    (scale_b_eval_eq P _) hclk.2.1 hclk.2.2.1 hclk.2.2.2.2.2.1 hinLen_clks.2

/-! ## 6. Main core pipeline theorems: soundness, completeness/rarity, and unconditional cost -/

/-- **Unconditional soundness & output bounds** of `B.run` for ANY `x : HighInput` and ANY `xs : List ℕ`. -/
theorem highCore_sound {a : ℕ} (B : HighBundle a) (x : HighInput) (xs : List ℕ) :
    let y := B.run ((ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData), xs)
    (y.1 = 1 → HighInput.accepts x y) ∧
    (y.1 = 0 ∨ y.1 = 1) ∧
    (∀ v ∈ Code.encode (Value := ℕ) y, v ≤ powNatSq256 ((ParsedHigh.ofHighData x.1).subR + 2)) ∧
    y.2.2.1.length ≤ x.1.m ∧
    y.2.2.2 = [] := by
  intro y
  have hR4 : 4 ≤ (ParsedHigh.ofHighData x.1).subR := highData_subR_ge_four x
  have hcap1 : 1 ≤ powNatSq256 ((ParsedHigh.ofHighData x.1).subR + 2) := by
    rw [powNatSq256_eq]; exact Nat.one_le_pow _ _ (by omega)
  by_cases hm0 : x.1.m = 0
  · have hy : y = (1, 1, [], []) := by
      change (if x.1.m = 0 then (1, 1, [], []) else _) = (1, 1, [], [])
      rw [if_pos hm0]
    rw [hy]
    refine ⟨fun _ => highInput_accepts_m0 x hm0, Or.inr rfl, fun v hv => ?_, Nat.zero_le _, rfl⟩
    change v ∈ [1, 1, 0, 0] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  · have hm : 1 ≤ x.1.m := Nat.pos_of_ne_zero hm0
    obtain ⟨E_clip, A_clip_raw, copyCirc, C_circ, copyCS, measureCS, C_cl,
      setupBuild, R1, A_setup, C_w, C1_raw, e1_raw, R2, C2_raw, e2_raw,
      K1_raw, C1_ex_raw, d1_ex_raw, K2_raw, C2_ex_raw, d2_ex_raw,
      _, _, hP, hclip, hcopyCirc, _, _, _, hstage2, _, hex2⟩ := B.valid
    set st1 := highCoreStage1Fn B.prog1
      (highCorePrepFn B.P ((ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData), xs))
    obtain ⟨hst1_eq, ha_le, hb_le, hls1, hls2, hls3, hls4⟩ :=
      highCoreStage1Fn_eq_tuple B.P B.prog1 x xs
    have hrep := highCore_stage2_replay B.P B.prog2 E_clip A_clip_raw copyCirc C_circ C_cl
      A_setup C_w C1_raw e1_raw R2 C2_raw e2_raw K1_raw C1_ex_raw d1_ex_raw K2_raw C2_ex_raw d2_ex_raw
      hP hclip hcopyCirc hstage2 hex2 x hm st1.1.2 st1.2.2
      ha_le hb_le hls1 hls2 hls3 hls4
    have hval := highSchedule_valid B.P x hm 0
    have hy_def : y = highCorePost1Fn B.prog2 st1 := by
      change (if x.1.m = 0 then (1, 1, [], []) else highCoreNonEmptyFn B.P B.prog1 B.prog2 _) = _
      rw [if_neg hm0]; rfl
    rw [hy_def]
    unfold highCorePost1Fn
    split_ifs with hok
    · obtain ⟨_, hst2_eq, hsound2, hcap2, hlen2, hpr2⟩ := hrep
      rw [← hst1_eq] at hst2_eq hcap2 hlen2 hpr2
      rw [hval.capOut_eq] at hcap2
      refine ⟨fun hy1 => ?_, ?_, hcap2, hlen2, hpr2⟩
      · rw [hst2_eq] at hy1 ⊢
        split_ifs at hy1 ⊢ with hcond
        exact hsound2 hcond.1
      · rw [hst2_eq]; split_ifs with hcond
        · exact Or.inr hcond.1
        · exact Or.inl rfl
    · refine ⟨fun h => absurd h (by decide), Or.inl rfl, fun v hv => ?_, Nat.zero_le _, rfl⟩
      change v ∈ [0, 1, 0, 0] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> omega

set_option maxHeartbeats 1200000 in
/-- **Completeness & risk bound** of `B.run`: on any tape length `N` dominating the
scheduled `totalTape`, there is a bad-tape event of measure `≤ 1 / R^a` outside which
`B.run` accepts (`y.1 = 1`). -/
theorem highCore_complete_and_rare {a : ℕ} (B : HighBundle a) :
    ∃ (C_tape d_tape : ℕ),
      1 ≤ C_tape ∧
      ∀ (x : HighInput) (N : ℕ),
        C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
        ∃ bad : List Bool → Prop,
          (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤
            1 / (PublicInput.R x : ℝ) ^ a ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            (B.run ((ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData),
              bs.map fun b => if b then 1 else 0)).1 = 1 := by
  obtain ⟨E_clip, A_clip_raw, copyCirc, C_circ, copyCS, measureCS, C_cl,
    setupBuild, R1, A_setup, C_w, C1_raw, e1_raw, R2, C2_raw, e2_raw,
    K1_raw, C1_ex_raw, d1_ex_raw, K2_raw, C2_ex_raw, d2_ex_raw,
    hprog1, hprog2, hP, hclip, hcopyCirc, hcopyCS, hmeasCS, hstage1, hstage2, hex1, hex2⟩ := B.valid
  obtain ⟨C_tape0, d_tape, _, _, _, _, _, _, hasymp⟩ := highSchedule_asymp B.P
  refine ⟨max 1 C_tape0, d_tape, le_max_left 1 _, fun x N hN => ?_⟩
  by_cases hm0 : x.1.m = 0
  · refine ⟨fun _ => False, ?_, fun bs _ _ => ?_⟩
    · have h0 : (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N (fun _ => False) : ℝ) = 0 := by
        unfold Formalgo.Algorithms.BlockConvexFlow.tapeFraction; simp
      rw [h0]; positivity
    · change (if x.1.m = 0 then (1, 1, [], []) else _).1 = 1; rw [if_pos hm0]
  · have hm : 1 ≤ x.1.m := Nat.pos_of_ne_zero hm0
    set h := ParsedHigh.ofHighData x.1
    set bs_st := highCircuitStore x.1.toCircData
    set baseLen := (Code.encode (Value := ℕ) (h, bs_st)).length
    obtain ⟨out, hout_eq⟩ : ∃ o : SchedOut, o = highScheduleFn B.P (schedInOf h bs_st baseLen 0) :=
      ⟨_, rfl⟩
    set w := schedWideSeeds out
    set b_eval := out.1.2.2.1.2.2.1
    set W_eval := out.1.2.2.1.2.2.2
    set steps := highBisectSteps x.1
    set tps := out.1.2.2.2.2.1
    set tapeSlice := out.1.2.2.2.2.2.1
    set tot := out.2.2.2.2.2
    set L1 := out.2.2.1.1
    set T1 := out.2.2.1.2
    have hval := highSchedule_valid B.P x hm 0
    have hclk := highSchedule_query_tape_clocks B.P C1_raw C2_raw (4 * K1_raw) (4 * K2_raw)
      (by rw [hP]; exact le_max_left 1 _) (by rw [hP]) (by rw [hP])
      (by rw [hP]; dsimp only; omega) (by rw [hP]; dsimp only; omega)
      (by rw [hP]; exact le_max_left 1 _) x hm 0
    have hinLen_clks := highSchedule_inLen_le_clocks B.P x
    have hWext_ex := hval.W_ext_exists
    have hseeds_v := hval.seeds_valid
    have hmetric_cap := hval.metricCap_ge
    have hb_eval_pos := hval.b_eval_pos
    have hW_eval_ge := hval.W_eval_ge
    have hW_eval_load := hval.W_eval_load
    have hb_eval_κ := hval.b_eval_κ
    have hb_eval_K := hval.b_eval_K
    have htot_eq0 := hval.totalTape_eq
    have hsteps_eq := hval.steps_eq
    have htps_eq := hval.tps_eq
    have hL1_met := hval.L1_metric
    have hcapAB_eq := hval.capAB_eq
    have hT_q1 := hclk.1
    have hT_q2 := hclk.2.1
    have hT_ev := hclk.2.2.1
    have htape_dom := hclk.2.2.2.1
    have hT1_cost := hclk.2.2.2.2.1.1
    have hT1_inLen := hinLen_clks.1
    have hscale_b := scale_b_eval_eq B.P (schedInOf h bs_st baseLen 0)
    have htot_a0 := (hasymp x hm 0).1
    clear hval hclk hinLen_clks
    dsimp only at hWext_ex hseeds_v hmetric_cap hb_eval_pos hW_eval_ge hW_eval_load hb_eval_κ hb_eval_K
    dsimp only at htot_eq0 hsteps_eq htps_eq hL1_met hcapAB_eq hT_q1 hT_q2 hT_ev htape_dom hT1_cost hT1_inLen htot_a0
    rw [← hout_eq] at hWext_ex hseeds_v hmetric_cap hb_eval_pos hW_eval_ge hW_eval_load hb_eval_κ hb_eval_K
    rw [← hout_eq] at htot_eq0 hsteps_eq htps_eq hL1_met hcapAB_eq hT_q1 hT_q2 hT_ev htape_dom hT1_cost hT1_inLen hscale_b htot_a0
    have htot_le_N : tot ≤ N := by
      have h1 : C_tape0 * PublicInput.size x * logScale x ^ d_tape ≤
          max 1 C_tape0 * PublicInput.size x * logScale x ^ d_tape :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 1 _))
      exact htot_a0.trans (h1.trans hN)
    obtain ⟨W_ext, hW0_eq, hWext_p, hWext_pp, hWext_r⟩ := hWext_ex
    have hE_unif : ∀ r_num r_den : ℕ, 0 < r_num → 0 < r_den → r_num ≤ 2 ^ W_ext → r_den ≤ 2 ^ W_ext →
        Implements E_clip
          (clippedFamily (highCircuitBlocks x.1.toCircData x.2.shape) x.1.p ((r_num : ℝ) / r_den))
          (bs_st, (x.1.p, r_num, r_den))
          (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
          (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext)
          (clipWork B.P.A_clip x.1.size (blockArity x.1.block)
            (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p)
          (clipExponent (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p) := by
      intro r_num r_den hrn hrd hrnW hrdW
      have h0 := hclip (highCircuitBlocks x.1.toCircData x.2.shape) bs_st
        (2 * Nat.clog 2 (x.1.U + 1) + 1) (blockArity x.1.block) x.1.size
        (highCircuitStore_encodes x.1.toCircData x.2.shape)
        (fun B' => le_trans (Finset.le_sup (f := fun B => (members x.1.block B).card) (Finset.mem_univ B'))
          (le_max_right 1 _))
        (fun B' => Finset.le_sup (f := fun B => (x.1.cost B).circuit.size) (Finset.mem_univ B'))
        x.1.p r_num r_den W_ext x.2.exponent hrn hrd
        ⟨by change r_num + 0 ≤ 2 ^ W_ext; omega, hrdW⟩
        ⟨by change x.1.p * x.1.p + 0 ≤ 2 ^ W_ext; omega, by omega⟩
      refine implements_mono_work h0 (fun W b => ?_)
      unfold clipWork
      have hAc : A_clip_raw ≤ B.P.A_clip := by rw [hP]; exact le_max_right 1 _
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hAc)
    have hw_seeds : SeedsValid B.P.a_hier B.P.A_setup B.P.C_w h.subR
        (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
        (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext) w := by
      rw [← hW0_eq]; exact hseeds_v
    -- Construct the adaptive-bisection Stage 1 good-run event via `highStage1_good_run`
    set tBase := x.1.size + blockArity x.1.block + Nat.clog 2 (x.1.p + 1) + 1
    set T_q1 := B.P.A_clip * tBase * (2 * B.P.C1 * w.smallSum + Nat.clog 2 (bs_st.1 + 1) + 1)
    set T_q2 := B.P.A_clip * tBase * (2 * B.P.C2 * w.smallSum + Nat.clog 2 (bs_st.1 + 1) + 1)
    set T_eval := B.P.A_clip * tBase * (b_eval + W_eval + Nat.clog 2 (bs_st.1 + 1) + 1)
    set csOps := (B.P.C_sc + B.P.C_sm) * (bs_st.2.1.length + bs_st.2.2.length + 1)
    set k := blockArity x.1.block
    set B_R1 := C1_raw * (w.reps + 1) *
      (csOps + (x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T_q1) + x.1.K * (1 + T_q1) + 1) *
        (2 * x.1.p * x.1.degree) * (Nat.sqrt (highSubU x.1 / highSubEps x.1) + 1) + 1) *
      w.smallSum ^ B.P.e1 + C1_raw * w.fuel * (tapeSlice + 1)
    set B_R2 := C2_raw * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
      w.smallSum ^ B.P.e2
    have hR1_fam : ∀ r_num : ℕ, x.1.lo * 2 ^ steps ≤ r_num → r_num ≤ 8 * x.1.hi * 2 ^ steps →
        ∃ good : List (Fin 2) → Prop,
          (Formalgo.Algorithms.BlockConvexFlow.tapeFraction tapeSlice
            (fun bs => ¬ good (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
            1 / (h.subR : ℝ) ^ B.P.a_hier ∧
          ∀ bits : List (Fin 2), bits.length = tapeSlice → good bits →
            let slice := bits.map Fin.val
            let out1 := stage1Fn E_clip setupBuild
              (h.toSubCore, w, (bs_st, (x.1.p, r_num, 2 * x.1.U * 2 ^ steps)), slice)
            out1.1 = 1 ∧ Exit.flag out1.2 = 1 ∧
            (∃ x1 : Exit.Call,
              out1.2 = (Exit.exitRun E_clip ((bs_st, (x.1.p, r_num, 2 * x.1.U * 2 ^ steps)), x1)).2 ∧
              ExitStaticMatch x1.1
                (wideCheckPrep (h.toSubCore, w, (bs_st, (x.1.p, r_num, 2 * x.1.U * 2 ^ steps)), [], [])).2.1 ∧
              x1.2.1 = (wideCheckPrep (h.toSubCore, w, (bs_st, (x.1.p, r_num, 2 * x.1.U * 2 ^ steps)), [], [])).2.2.1 ∧
              Exit.collapse x1 = List.range x1.1.1.1) ∧
            R1.plan.cost (h.toSubCore, w, (bs_st, (x.1.p, r_num, 2 * x.1.U * 2 ^ steps)), slice) ≤ B_R1 := by
      intro r_num hlo_rn hhi_rn
      have hUpos : 0 < x.1.U := highData_U_pos x
      have hrn_pos : 0 < r_num :=
        lt_of_lt_of_le (Nat.mul_pos x.2.lo_pos (Nat.pow_pos (by decide))) hlo_rn
      have hrd_pos : 0 < 2 * x.1.U * 2 ^ steps :=
        Nat.mul_pos (Nat.mul_pos (by decide) hUpos) (Nat.pow_pos (by decide))
      have hra_lo : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / (2 * x.1.U * 2 ^ steps : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hrd_pos)]
        have h1 : (x.1.lo : ℝ) * (2 ^ steps : ℕ) ≤ r_num := by exact_mod_cast hlo_rn
        have h2 : ((2 * x.1.U * 2 ^ steps : ℕ) : ℝ) = 2 * (x.1.U : ℝ) * (2 ^ steps : ℕ) := by push_cast; rfl
        rw [h2]; nlinarith only [h1, (show (0 : ℝ) < x.1.U from x.2.shape.net.U_pos)]
      have hrnW : r_num ≤ 2 ^ W_ext :=
        hhi_rn.trans ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hWext_r)
      have hrdW : 2 * x.1.U * 2 ^ steps ≤ 2 ^ W_ext :=
        (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hWext_r
      set ci := highSubCore x r_num (2 * x.1.U * 2 ^ steps) hrn_pos hrd_pos hra_lo W_ext B.P.A_clip
      have hdims := highSubCore_dims x r_num (2 * x.1.U * 2 ^ steps) hrn_pos hrd_pos hra_lo W_ext B.P.A_clip
      have hE := hE_unif r_num (2 * x.1.U * 2 ^ steps) hrn_pos hrd_pos hrnW hrdW
      -- Collapse numbering for `ci`
      let g : ArcRowsWords.Input :=
        (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))
      obtain ⟨_, hkn, num, _, hnum, _⟩ := BlockFlow.Word.Program.collapse_spec ci.inst.G hm
      have hAs : B.P.A_setup = A_setup := by rw [hP]
      have hCw : B.P.C_w = C_w := by rw [hP]
      have hw_seeds' : SeedsValid B.P.a_hier A_setup C_w h.subR ci.κ ci.W₀ w := by
        rw [← hAs, ← hCw]; exact hw_seeds
      obtain ⟨tapeNeed, goodTape, htn_le, hfrac, hgood⟩ :=
        hstage1 B.P.a_hier ci hm h.subR hdims.1 hdims.2.1 hdims.2.2 hE w hw_seeds' num hnum
      have hncol : (ci.inst.joinWith ci.net.startFlow num).n ≤ x.1.n := hkn
      have htn_slice : tapeNeed ≤ tapeSlice := by
        have h1 := htape_dom (ci.inst.joinWith ci.net.startFlow num).n hncol
        have he1 : e1_raw ≤ B.P.e1 := by rw [hP]; exact le_max_right 1 _
        have hss1 : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
        have hL_eq : (ci.Lnum + ci.Lden - 1) / ci.Lden = 2 * x.1.p * x.1.degree := by
          change (2 * x.1.p * x.1.degree + 1 - 1) / 1 = _; omega
        have hstep : C1_raw * (w.reps + 1) *
            ((ci.inst.joinWith ci.net.startFlow num).n + x.1.m * k + x.1.K + 1) *
            (2 * x.1.p * x.1.degree) * (Nat.sqrt (highSubU x.1 / highSubEps x.1) + 1) *
            w.smallSum ^ e1_raw ≤ tapeSlice :=
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hss1 he1)).trans h1
        have hstep' : C1_raw * (w.reps + 1) *
            ((ci.inst.joinWith ci.net.startFlow num).n +
              (ci.inst.joinWith ci.net.startFlow num).m * ci.arity +
              (ci.inst.joinWith ci.net.startFlow num).K + 1) *
            ((ci.Lnum + ci.Lden - 1) / ci.Lden) * (Nat.sqrt (ci.net.U / ci.net.eps) + 1) *
            (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e1_raw ≤ tapeSlice := by
          rw [hL_eq]; exact hstep
        exact htn_le.trans hstep'
      refine ⟨goodTape, ?_, fun bits hbl hgb => ?_⟩
      · have hf := hfrac tapeSlice htn_slice
        have hnn : (0 : ℝ) ≤ 1 / (h.subR : ℝ) ^ B.P.a_hier := by positivity
        exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hf
      · have hmc : C1_raw * (inputMetric (ci.toParsed h.subR, ci.store, bits.map Fin.val) +
            w.baseScale) ^ e1_raw ≤ w.metricCap := by
          rw [highSubCore_toParsed]
          have hm1 := hmetric_cap r_num (2 * x.1.U * 2 ^ steps) hhi_rn le_rfl (bits.map Fin.val)
            (by rw [List.length_map, hbl]) (fun v hv => by
              obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv; exact Nat.lt_succ_iff.mp b.isLt)
          have hC1 : C1_raw ≤ B.P.C1 := by rw [hP]; dsimp only; omega
          have he1 : e1_raw ≤ B.P.e1 := by rw [hP]; exact le_max_right 1 _
          have hpos : 1 ≤ inputMetric (h.toSubCore, (bs_st, (x.1.p, r_num, 2 * x.1.U * 2 ^ steps)),
              bits.map Fin.val) + w.baseScale := by unfold WideSeeds.baseScale; omega
          exact (Nat.mul_le_mul hC1 (Nat.pow_le_pow_right hpos he1)).trans hm1
        have hgg := hgood bits (by rw [hbl]; exact htn_slice) hgb T_q1
          (fun W b hW hb => hT_q1 W b hW hb) hmc
        rw [highSubCore_toParsed] at hgg
        refine ⟨hgg.1, hgg.2.1, hgg.2.2.1, ?_⟩
        have hcost_r := hgg.2.2.2
        have hcs : copyCS.plan.cost ci.store + measureCS.plan.cost ci.store ≤ csOps := by
          have hc1 := hcopyCS ci.store
          have hc2 := hmeasCS ci.store
          have h1 : C_cl ≤ B.P.C_sc := by rw [hP]; exact le_max_right _ _
          have h2 : C_cl ≤ B.P.C_sm := by rw [hP]
          dsimp only [csOps, ci, highSubCore] at hc1 hc2 ⊢
          nlinarith only [hc1, hc2, h1, h2]
        have hL_eq : (ci.Lnum + ci.Lden - 1) / ci.Lden = 2 * x.1.p * x.1.degree := by
          change (2 * x.1.p * x.1.degree + 1 - 1) / 1 = _; omega
        have he1 : e1_raw ≤ B.P.e1 := by rw [hP]; exact le_max_right 1 _
        have hss1 : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
        have hxlen : (bits.map Fin.val).length = tapeSlice := by simp [hbl]
        rw [hL_eq, hxlen] at hcost_r
        refine hcost_r.trans (Nat.add_le_add ?_ le_rfl)
        refine Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) (Nat.pow_le_pow_right hss1 he1)
        refine Nat.add_le_add_right (Nat.add_le_add hcs ?_) 1
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
        exact le_rfl
    have hR2_unif : ∀ r_num : ℕ,
        x.1.lo * 2 ^ steps ≤ r_num → r_num ≤ 8 * x.1.hi * 2 ^ steps →
        ∀ flowOut priceW : List FixedGrid.Parts,
          flowOut.length ≤ x.1.m → priceW.length ≤ x.1.n →
          R2.plan.cost (h.toSubCore, w, (bs_st, (x.1.p, r_num, 2 * x.1.U * 2 ^ steps)),
            flowOut, priceW) ≤ B_R2 := by
      intro r_num hlo_rn hhi_rn fl pr hfl hpr
      have hUpos : 0 < x.1.U := highData_U_pos x
      have hrn_pos : 0 < r_num :=
        lt_of_lt_of_le (Nat.mul_pos x.2.lo_pos (Nat.pow_pos (by decide))) hlo_rn
      have hrd_pos : 0 < 2 * x.1.U * 2 ^ steps :=
        Nat.mul_pos (Nat.mul_pos (by decide) hUpos) (Nat.pow_pos (by decide))
      have hra_lo : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / (2 * x.1.U * 2 ^ steps : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hrd_pos)]
        have h1 : (x.1.lo : ℝ) * (2 ^ steps : ℕ) ≤ r_num := by exact_mod_cast hlo_rn
        have h2 : ((2 * x.1.U * 2 ^ steps : ℕ) : ℝ) = 2 * (x.1.U : ℝ) * (2 ^ steps : ℕ) := by push_cast; rfl
        rw [h2]; nlinarith only [h1, (show (0 : ℝ) < x.1.U from x.2.shape.net.U_pos)]
      have hrnW : r_num ≤ 2 ^ W_ext :=
        hhi_rn.trans ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hWext_r)
      have hrdW : 2 * x.1.U * 2 ^ steps ≤ 2 ^ W_ext :=
        (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hWext_r
      set ci := highSubCore x r_num (2 * x.1.U * 2 ^ steps) hrn_pos hrd_pos hra_lo W_ext B.P.A_clip
      have hdims := highSubCore_dims x r_num (2 * x.1.U * 2 ^ steps) hrn_pos hrd_pos hra_lo W_ext B.P.A_clip
      have hR2 := hstage2 ci hm h.subR hdims.1 hdims.2.1 hdims.2.2
        (hE_unif r_num (2 * x.1.U * 2 ^ steps) hrn_pos hrd_pos hrnW hrdW)
        B.P.a_hier B.P.A_setup B.P.C_w w hw_seeds fl pr T_q2
        (fun W b hW hb => hT_q2 W b hW hb)
      rw [highSubCore_toParsed] at hR2
      have he2 : e2_raw ≤ B.P.e2 := by rw [hP]; exact le_max_right 1 _
      have hss1 : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
      refine hR2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) (Nat.pow_le_pow_right hss1 he2))
      change x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + fl.length + pr.length + 1 ≤ _
      omega
    obtain ⟨bad0, hbad0_frac, hbad0_good⟩ :=
      highStage1_good_run E_clip setupBuild R1 R2 copyCirc x hm
        B.P.a_hier B.P.A_setup B.P.C_w W_ext B.P.A_clip w b_eval W_eval tapeSlice B_R1 B_R2 T_eval
        hWext_r hE_unif hw_seeds hb_eval_pos (by rw [← hW0_eq]; exact hW_eval_ge)
        hW_eval_load hb_eval_κ hb_eval_K hT_ev
        hR1_fam hR2_unif
    -- Lift `bad0` from length `tot = (steps + 2) * tapeSlice` to `N ≥ tot`!
    have htot_eq : tot = (steps + 2) * tapeSlice := htot_eq0
    refine ⟨fun raw => bad0 (raw.take tot), ?_, fun rawBits hraw_len hnot_bad => ?_⟩
    · -- Risk bound: `((steps + 2) : ℝ) / h.subR ^ (a + 3) ≤ 1 / x.1.R ^ a`
      rw [tapeFraction_take_eq tot N htot_le_N bad0, htot_eq]
      refine hbad0_frac.trans ?_
      have hR_le : x.1.R ≤ h.subR := highData_subR_ge_R x
      have hR4 : 4 ≤ x.1.R := by
        have : x.1.R = 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) (x.1.p * x.1.degree) := rfl
        omega
      have hsubR4 : 4 ≤ h.subR := hR4.trans hR_le
      have hsteps_cubed : steps + 2 ≤ h.subR ^ 3 := by
        have hdims := (highData_R_bounds x).2.1
        have hpR := (highData_R_bounds x).2.2.1
        have hhi : x.1.hi ≤ x.1.R ^ 2 := x.2.hi_le.trans (Nat.pow_le_pow_left (by omega) 2)
        have harg : 32 * x.1.hi * x.1.p + 1 ≤ 33 * x.1.R ^ 3 := by
          have h1 : 32 * x.1.hi * x.1.p ≤ 32 * x.1.R ^ 2 * x.1.R :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 32 hhi) (by omega)
          have h2 : 1 ≤ x.1.R ^ 3 := Nat.one_le_pow _ _ (by omega)
          have h3 : 32 * x.1.R ^ 2 * x.1.R = 32 * x.1.R ^ 3 := by ring
          omega
        have hcl := (Nat.clog_mono_right 2 harg).trans (clog_mul_le 33 (x.1.R ^ 3))
        have h33 : Nat.clog 2 33 ≤ 6 := by decide
        have hr3 := (clog_pow_le x.1.R 3).trans (Nat.mul_le_mul_left 3 (clog_le_self x.1.R))
        have hst : steps + 2 ≤ 3 * x.1.R + 9 := by unfold steps highBisectSteps; omega
        have hR3 : 3 * x.1.R + 9 ≤ x.1.R ^ 3 := by
          have hsq : 16 ≤ x.1.R * x.1.R := Nat.mul_le_mul hR4 hR4
          have hcb : 16 * x.1.R ≤ x.1.R ^ 3 := by
            calc 16 * x.1.R ≤ (x.1.R * x.1.R) * x.1.R := Nat.mul_le_mul_right _ hsq
              _ = x.1.R ^ 3 := by ring
          omega
        exact (hst.trans hR3).trans (Nat.pow_le_pow_left hR_le 3)
      have hsubR_pos : (0 : ℝ) < h.subR := by exact_mod_cast (by omega : 0 < h.subR)
      have hR_pos : (0 : ℝ) < x.1.R := by exact_mod_cast (by omega : 0 < x.1.R)
      have hst_r : ((steps + 2 : ℕ) : ℝ) ≤ (h.subR : ℝ) ^ 3 := by exact_mod_cast hsteps_cubed
      have ha_hier : B.P.a_hier = a + 3 := by rw [hP]
      rw [ha_hier, pow_add]
      calc ((steps + 2 : ℕ) : ℝ) / ((h.subR : ℝ) ^ a * (h.subR : ℝ) ^ 3)
          ≤ (h.subR : ℝ) ^ 3 / ((h.subR : ℝ) ^ a * (h.subR : ℝ) ^ 3) :=
            div_le_div_of_nonneg_right hst_r (by positivity)
        _ = 1 / (h.subR : ℝ) ^ a := by field_simp [hsubR_pos.ne']
        _ ≤ 1 / (x.1.R : ℝ) ^ a :=
            one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hR_le) a)
    · -- Completeness on good tape `rawBits`!
      set xs := rawBits.map (fun b => if b then (1 : ℕ) else 0)
      set xs1 := (sliceTape ((0, tot), xs)).2
      have hxs1_eq : xs1 = (rawBits.take tot).map (fun b => if b then (1 : ℕ) else 0) := by
        apply List.ext_getElem
        · simp [xs1, sliceTape, hraw_len, htot_le_N]
        · intro i hi _
          have hi_tot : i < tot := by simpa [xs1, sliceTape] using hi
          have hi_N : i < rawBits.length := lt_of_lt_of_le hi_tot (htot_le_N.trans_eq hraw_len.symm)
          simp only [xs1, sliceTape, List.getElem_map, List.getElem_range, Nat.zero_add,
            List.getElem_take]
          rw [List.getD_eq_getElem _ _ (by simp [xs, hi_N])]
          simp [xs]
      have htake_len : (rawBits.take tot).length = (steps + 2) * tapeSlice := by
        rw [List.length_take, hraw_len, min_eq_left htot_le_N, htot_eq]
      obtain ⟨hok1, hA1_len, hA2_len, hB1_len, hB2_len, hs2_acc, hcost1_le⟩ :=
        hbad0_good (rawBits.take tot) htake_len hnot_bad
      -- Replay Stage 1 VM on `inp1 = (h, bs_st, seeds1, xs1)`!
      set seeds1 : HighStage1Seeds := (w, (b_eval, Precision.scale b_eval, W_eval),
        (out.1.2.2.2.1, tps, tapeSlice))
      have hseeds1_eq : seeds1 = (w, (b_eval, Precision.scale b_eval, W_eval),
          (steps, 2 ^ steps, tapeSlice)) := by
        dsimp only [seeds1, tps]
        rw [hsteps_eq, htps_eq]
      set inp1 : HighStage1In := (h, bs_st, seeds1, xs1)
      set out1 := highStage1Fn E_clip setupBuild inp1
      have hout1_eq : out1 = highStage1Fn E_clip setupBuild
          (h, bs_st, (w, (b_eval, Precision.scale b_eval, W_eval), (steps, 2 ^ steps, tapeSlice)),
            (rawBits.take tot).map fun b => if b then 1 else 0) := by
        dsimp only [out1, inp1]; rw [hseeds1_eq, hxs1_eq]
      obtain ⟨y1', stf1, k1, W1, maxMem1, maxTape1, hy1', hrun1, hcost1, hW1, hW1_gt, hmem1, htape1,
        hinit1, hroom1, _, hout1_tape⟩ := hex1 inp1
      have hW1_le : W1 ≤ 2 ^ L1 := by
        have hL1m := hL1_met xs1 (by
          rw [hxs1_eq, List.length_map, htake_len, ← htot_eq]; exact le_max_right _ _)
          (fun v hv => by
            rw [hxs1_eq] at hv; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv; cases b <;> decide)
        have hC1 : C1_ex_raw ≤ B.P.C1_ex := by rw [hP]; exact le_max_right 1 _
        have hd1 : d1_ex_raw ≤ B.P.d1_ex := by rw [hP]; exact le_max_right 1 _
        exact hW1.trans ((Nat.mul_le_mul hC1 (Nat.pow_le_pow_right (Nat.le_add_left 1 _) hd1)).trans hL1m)
      have hinLen1_eq : (Code.encode (Value := ℕ) inp1).length = baseLen + 23 + tot := by
        have hlen := highStage1In_encode_length h bs_st w (b_eval, Precision.scale b_eval, W_eval)
          out.1.2.2.2.1 tps tapeSlice xs1
        have hxs1_l : xs1.length = tot := by
          rw [hxs1_eq, List.length_map, List.length_take, hraw_len, min_eq_left htot_le_N]
        rw [hxs1_l] at hlen
        exact hlen
      have hbudget1_le : K1_raw * (total (highStage1Region E_clip setupBuild R1 R2 copyCirc).plan.cost inp1 + 1) ≤ T1 := by
        unfold total
        have hcost1_r : (highStage1Region E_clip setupBuild R1 R2 copyCirc).plan.cost inp1 ≤
            (steps + 2) * (B_R1 + B_R2 + 2 * (B.P.C_sc * (bs_st.2.1.length + bs_st.2.2.length + 1)) +
              5 * tapeSlice + 25 * x.1.m + 15 * x.1.n + 35 * x.1.J +
              x.1.K * (T_eval + 10 * b_eval + 70) + 400) +
            20 * x.1.m + 20 * x.1.n + 20 * x.1.J + 2 * (x.1.p + 1).log2 + 200 := by
          have harg : inp1 = (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData,
              (w, (b_eval, Precision.scale b_eval, W_eval), (highBisectSteps x.1, 2 ^ highBisectSteps x.1, tapeSlice)),
              (rawBits.take tot).map (fun b => if b then (1 : ℕ) else 0)) := by
            dsimp only [inp1]; rw [hseeds1_eq, hxs1_eq]
          rw [harg]
          have hcopy_le : copyCirc.plan.cost (highCircuitStore x.1.toCircData) ≤
              B.P.C_sc * (bs_st.2.1.length + bs_st.2.2.length + 1) := by
            have hsc : C_circ ≤ B.P.C_sc := by rw [hP]; exact le_max_left _ _
            exact (hcopyCirc bs_st).trans (Nat.mul_le_mul_right _ hsc)
          have h2copy : 2 * copyCirc.plan.cost (highCircuitStore x.1.toCircData) ≤
              2 * (B.P.C_sc * (bs_st.2.1.length + bs_st.2.2.length + 1)) :=
            Nat.mul_le_mul_left 2 hcopy_le
          have hadd_mid9 : ∀ (a b c c' d e f g h i : ℕ), c ≤ c' →
              a + b + c + d + e + f + g + h + i ≤ a + b + c' + d + e + f + g + h + i := by
            intro a b c c' d e f g h i hc; omega
          have hadd_first6 : ∀ (a a' b c d e f : ℕ), a ≤ a' →
              a + b + c + d + e + f ≤ a' + b + c + d + e + f := by
            intro a a' b c d e f ha; omega
          have hinner := hadd_mid9 B_R1 B_R2 (2 * copyCirc.plan.cost (highCircuitStore x.1.toCircData))
            (2 * (B.P.C_sc * (bs_st.2.1.length + bs_st.2.2.length + 1)))
            (5 * tapeSlice) (25 * x.1.m) (15 * x.1.n) (35 * x.1.J)
            (x.1.K * (T_eval + 10 * b_eval + 70)) 400 h2copy
          have hstep := hadd_first6 _ _ (20 * x.1.m) (20 * x.1.n) (20 * x.1.J)
            (2 * (x.1.p + 1).log2) 200 (Nat.mul_le_mul_left (highBisectSteps x.1 + 2) hinner)
          exact Nat.le_trans hcost1_le hstep
        have h1 : 4 * K1_raw * ((highStage1Region E_clip setupBuild R1 R2 copyCirc).plan.cost inp1 + 1) ≤ T1 :=
          (Nat.mul_le_mul_left (4 * K1_raw) (Nat.add_le_add_right hcost1_r 1)).trans hT1_cost
        have htot_le_c1 : tot ≤ (steps + 2) * (B_R1 + B_R2 + 2 * (B.P.C_sc * (bs_st.2.1.length + bs_st.2.2.length + 1)) +
            5 * tapeSlice + 25 * x.1.m + 15 * x.1.n + 35 * x.1.J +
            x.1.K * (T_eval + 10 * b_eval + 70) + 400) +
          20 * x.1.m + 20 * x.1.n + 20 * x.1.J + 2 * (x.1.p + 1).log2 + 200 + 1 := by
          rw [htot_eq]
          have hts_in : ∀ a b c d e f g h i : ℕ, d ≤ a + b + c + 5 * d + e + f + g + h + i := by
            intro a b c d e f g h i; omega
          have htop : ∀ a b c d e f g : ℕ, a ≤ a + b + c + d + e + f + g := by
            intro a b c d e f g; omega
          have hin := hts_in B_R1 B_R2 (2 * (B.P.C_sc * (bs_st.2.1.length + bs_st.2.2.length + 1)))
            tapeSlice (25 * x.1.m) (15 * x.1.n) (35 * x.1.J)
            (x.1.K * (T_eval + 10 * b_eval + 70)) 400
          exact (Nat.mul_le_mul_left (steps + 2) hin).trans
            (htop _ (20 * x.1.m) (20 * x.1.n) (20 * x.1.J) (2 * (x.1.p + 1).log2) 200 1)
        have h2 : 4 * K1_raw * tot ≤ T1 :=
          (Nat.mul_le_mul_left (4 * K1_raw) htot_le_c1).trans hT1_cost
        have h3 : 8 * K1_raw * (baseLen + 24) ≤ T1 := by
          have hK1 : 8 * K1_raw ≤ B.P.K1 := by rw [hP]; exact le_max_right 40 _
          exact (Nat.mul_le_mul hK1 (by omega : baseLen + 24 ≤ baseLen + 43)).trans
            ((Nat.le_add_right _ 50).trans hT1_inLen)
        rw [hinLen1_eq]
        have hsplit : K1_raw * ((highStage1Region E_clip setupBuild R1 R2 copyCirc).plan.cost inp1 + (baseLen + 23 + tot) + 1 + 1) =
            K1_raw * ((highStage1Region E_clip setupBuild R1 R2 copyCirc).plan.cost inp1 + 1) + K1_raw * tot + K1_raw * (baseLen + 24) := by ring
        rw [hsplit]
        have hsum4 : 4 * (K1_raw * ((highStage1Region E_clip setupBuild R1 R2 copyCirc).plan.cost inp1 + 1) +
              K1_raw * tot + K1_raw * (baseLen + 24)) ≤ 4 * T1 := by
          have ha : 4 * (K1_raw * ((highStage1Region E_clip setupBuild R1 R2 copyCirc).plan.cost inp1 + 1)) ≤ T1 := by
            simpa only [Nat.mul_assoc] using h1
          have hb : 4 * (K1_raw * tot) ≤ T1 := by
            simpa only [Nat.mul_assoc] using h2
          have hc : 4 * (K1_raw * (baseLen + 24)) ≤ T1 := by
            have h48 : 4 * (K1_raw * (baseLen + 24)) ≤ 8 * K1_raw * (baseLen + 24) := by
              rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
            exact h48.trans h3
          have hadd := Nat.add_le_add (Nat.add_le_add ha hb) hc
          have h34 : T1 + T1 + T1 ≤ 4 * T1 := by
            have : T1 + T1 + T1 = 3 * T1 := by ring
            rw [this]; exact Nat.mul_le_mul_right T1 (by decide)
          have hdist : 4 * (K1_raw * ((highStage1Region E_clip setupBuild R1 R2 copyCirc).plan.cost inp1 + 1) +
              K1_raw * tot + K1_raw * (baseLen + 24)) =
              4 * (K1_raw * ((highStage1Region E_clip setupBuild R1 R2 copyCirc).plan.cost inp1 + 1)) +
              4 * (K1_raw * tot) + 4 * (K1_raw * (baseLen + 24)) := by ring
          rw [hdist]; exact hadd.trans h34
        exact Nat.le_of_mul_le_mul_left hsum4 (by decide : 0 < 4)
      have hsum1_le : k1 + maxMem1 + maxTape1 + (Code.encode (Value := ℕ) y1').length ≤ T1 :=
        hcost1.trans hbudget1_le
      obtain ⟨K_vm, d_vm, hpriced⟩ := VM.binaryArithmetic.priced
      have hf1 : VM.Fits L1 (VM.image T1 (initial (Code.encode (Value := ℕ) inp1))) := by
        rw [← seed_image_eq]
        intro i
        exact (seed_value_lt _ _ (by omega : 0 < W1) hinit1 i).trans_le hW1_le
      have hrp1 : Bank.Rep L1 (VM.slots T1)
          (VM.image T1 (initial (Code.encode (Value := ℕ) inp1)))
          (MachineKit.Wide.seed L1 T1 (Code.encode (Value := ℕ) inp1)) := by
        rw [← seed_image_eq]
        exact seed_rep _ _ _
      have htr1 := VM.interpret hrun1 hW1_le (by omega : maxMem1 ≤ T1) (by omega : maxTape1 ≤ T1) hf1
      obtain ⟨hrep1, _⟩ := MachineKit.Wide.execute hpriced htr1 hf1 hrp1 (by omega : k1 ≤ T1)
      -- Identify `seed1Bank` with `MachineKit.Wide.seed L1 T1 (Code.encode inp1)`
      have hprep_eq : (highCorePrepFn B.P ((h, bs_st), xs)) =
          (((x.1.n, x.1.m), baseLen, out), (Code.encode (Value := ℕ) (h, bs_st),
            Code.encode (Value := ℕ) (h, bs_st), xs1)) := by
        dsimp only [highCorePrepFn]
        rw [baseCodeLen_eq, ← hout_eq]
        rfl
      have hseed1_eq : seed1Bank ((L1, T1), (baseLen, out.2.1), Code.encode (Value := ℕ) (h, bs_st),
            schedSeedWords1 out, xs1) =
          MachineKit.Wide.seed L1 T1 (Code.encode (Value := ℕ) inp1) := by
        have hpow_w := schedWideSeeds_pow_eq out
        exact seed1Bank_exact L1 T1 h bs_st w b_eval W_eval out.1.2.2.2.1 tps tapeSlice xs1 out.2.1
          hpow_w.1 hpow_w.2.1 hpow_w.2.2.1 hpow_w.2.2.2.1 hpow_w.2.2.2.2.1 hpow_w.2.2.2.2.2
          hscale_b
      set bank1 := MachineKit.Wide.simulate ((T1, 0, 0, L1, T1, VM.table (MachineKit.Portable.flat B.prog1)),
        seed1Bank ((L1, T1), (baseLen, out.2.1), Code.encode (Value := ℕ) (h, bs_st),
          schedSeedWords1 out, xs1))
      have hbank1_rep : Bank.Rep L1 (16 + T1 + T1) (VM.image T1 stf1) bank1 := by
        dsimp only [bank1]; rw [hseed1_eq]; exact hrep1
      -- Recover Stage 1 metadata and exact candidate lists via `stage1_bank_recover`!
      have hy1_eq : y1' = out1 := hy1'
      subst hy1_eq
      have hfit1 : ∀ v ∈ Code.encode (Value := ℕ) out1, v < 2 ^ L1 := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        have hidx : 3 + 3 * (Code.encode (Value := ℕ) inp1).length + 3 * j + 1 < T1 :=
          lt_of_lt_of_le (by omega) (hroom1.trans (by omega))
        have hrt := VM.read_tape T1 stf1 hidx
        rw [← (hout1_tape j hj).2.1, ← hrt]
        exact htr1.final_fits hf1 _
      have hab_out1 : out1.2.1.1 ≤ out.1.2.2.2.2.2.2 ∧ out1.2.1.2 ≤ out.1.2.2.2.2.2.2 := by
        -- From `highStage1Fn` bisection invariant: `a_num ≤ b_num ≤ 8 * hi * 2^steps`
        have hcap_eq : out.1.2.2.2.2.2.2 = 8 * x.1.hi * 2 ^ steps := hcapAB_eq
        rw [hcap_eq]
        -- Since `hs2_acc : (highStage2Fn ...).1 = 1`, `bracketValid` MUST hold!
        have hbr : bracketValid h (2 ^ steps) out1.2.1.1 out1.2.1.2 := by
          rw [hout1_eq]
          by_contra hnot
          dsimp only [highStage2Fn] at hs2_acc
          rw [if_neg hnot] at hs2_acc
          exact absurd hs2_acc (by decide)
        exact ⟨hbr.2.2.2.1.trans hbr.2.2.2.2.2.2, hbr.2.2.2.2.2.2⟩
      have hrec := stage1_bank_recover (L1 := L1) (T1 := T1) (inLen1 := baseLen + 23 + tot)
        (capAB := out.1.2.2.2.2.2.2) (m := x.1.m) (n := x.1.n)
        hbank1_rep out1
        (by rw [← hinLen1_eq]; exact hroom1.trans (by omega))
        hfit1
        (fun j hj => by
          have hidx : 3 + 3 * (baseLen + 23 + tot) + 3 * j + 1 < T1 := by
            rw [← hinLen1_eq]; exact lt_of_lt_of_le (by omega) (hroom1.trans (by omega))
          have hrt := VM.read_tape T1 stf1 hidx
          rw [hrt]
          have ho := (hout1_tape j hj).2.1
          rw [hinLen1_eq] at ho
          exact ho)
        (by rw [hout1_eq, hok1]) hab_out1.1 hab_out1.2
        (by rw [hout1_eq, hA1_len]) (by rw [hout1_eq]; exact hA2_len)
        (by rw [hout1_eq, hB1_len]) (by rw [hout1_eq]; exact hB2_len)
      -- Now plug into `highCore_stage2_replay`!
      set st1_run := highCoreStage1Fn B.prog1 (highCorePrepFn B.P ((h, bs_st), xs))
      obtain ⟨hst1_eq, ha_le, hb_le, hls1, hls2, hls3, hls4⟩ :=
        highCoreStage1Fn_eq_tuple B.P B.prog1 x xs
      have hst2_rep := highCore_stage2_replay B.P B.prog2 E_clip A_clip_raw copyCirc C_circ C_cl
        A_setup C_w C1_raw e1_raw R2 C2_raw e2_raw K1_raw C1_ex_raw d1_ex_raw K2_raw C2_ex_raw d2_ex_raw
        hP hclip hcopyCirc hstage2 hex2 x hm st1_run.1.2 st1_run.2.2
        ha_le hb_le hls1 hls2 hls3 hls4
      change (highCoreRunFn B.P B.prog1 B.prog2 ((h, bs_st), xs)).1 = 1
      unfold highCoreRunFn
      have hcond_m : ((h, bs_st), xs).1.1.1.1.2.1 ≠ 0 := hm0
      rw [if_neg hcond_m]
      unfold highCoreNonEmptyFn highCorePost1Fn
      have hmeta_eq : st1_run.1.2 =
          (out1.1, out1.2.1.1, out1.2.1.2,
            out1.2.2.1.1.length, out1.2.2.1.2.length, out1.2.2.2.1.length, out1.2.2.2.2.length) := by
        dsimp only [st1_run]; rw [hprep_eq]; exact hrec.1
      have hok_run : st1_run.1.2.1 = 1 := by
        rw [hmeta_eq, hout1_eq]; exact hok1
      change (if st1_run.1.2.1 = 1 then highCoreStage2Fn B.prog2 st1_run else (0, 1, [], [])).1 = 1
      rw [if_pos hok_run]
      obtain ⟨_, hst2_eq, hsound2, _, _, _⟩ := hst2_rep
      rw [← hst1_eq] at hst2_eq
      rw [← hout_eq] at hst2_eq hsound2
      rw [hst2_eq]
      -- Identify `inp2` in `highCore_stage2_replay` with the exact Stage 2 input of `hs2_acc`!
      have hcand_eq :
          (decodeBankParts L1 (baseLen + 23 + tot) st1_run.2.2 0 st1_run.1.2.2.2.2.1,
            decodeBankParts L1 (baseLen + 23 + tot) st1_run.2.2
              (1 + 2 * st1_run.1.2.2.2.2.1) st1_run.1.2.2.2.2.2.1) = out1.2.2.1 ∧
          (decodeBankParts L1 (baseLen + 23 + tot) st1_run.2.2
              ((1 + 2 * st1_run.1.2.2.2.2.1) + 1 + 2 * st1_run.1.2.2.2.2.2.1)
              st1_run.1.2.2.2.2.2.2.1,
            decodeBankParts L1 (baseLen + 23 + tot) st1_run.2.2
              (((1 + 2 * st1_run.1.2.2.2.2.1) + 1 + 2 * st1_run.1.2.2.2.2.2.1) + 1 +
                2 * st1_run.1.2.2.2.2.2.2.1)
              st1_run.1.2.2.2.2.2.2.2) = out1.2.2.2 := by
        rw [hmeta_eq]
        dsimp only [st1_run]; rw [hprep_eq]
        exact ⟨Prod.ext hrec.2.1 hrec.2.2.1, Prod.ext hrec.2.2.2.1 hrec.2.2.2.2⟩
      set y2 := highStage2Fn E_clip (h, bs_st,
        (w, (b_eval, Precision.scale b_eval, W_eval), tps),
        (st1_run.1.2.2.1, st1_run.1.2.2.2.1),
        (decodeBankParts L1 (baseLen + 23 + tot) st1_run.2.2 0 st1_run.1.2.2.2.2.1,
          decodeBankParts L1 (baseLen + 23 + tot) st1_run.2.2
            (1 + 2 * st1_run.1.2.2.2.2.1) st1_run.1.2.2.2.2.2.1),
        (decodeBankParts L1 (baseLen + 23 + tot) st1_run.2.2
            ((1 + 2 * st1_run.1.2.2.2.2.1) + 1 + 2 * st1_run.1.2.2.2.2.2.1)
            st1_run.1.2.2.2.2.2.2.1,
          decodeBankParts L1 (baseLen + 23 + tot) st1_run.2.2
            (((1 + 2 * st1_run.1.2.2.2.2.1) + 1 + 2 * st1_run.1.2.2.2.2.2.1) + 1 +
              2 * st1_run.1.2.2.2.2.2.2.1)
            st1_run.1.2.2.2.2.2.2.2))
      have hy2_acc : y2.1 = 1 := by
        dsimp only [y2]
        rw [hcand_eq.1, hcand_eq.2, hmeta_eq]
        dsimp only [tps]
        rw [htps_eq, hout1_eq]
        exact hs2_acc
      have hy2_den : 0 < y2.2.1 := (hsound2 hy2_acc).1
      rw [if_pos ⟨hy2_acc, hy2_den⟩]; exact hy2_acc

private lemma highCorePrepFn_proj (P : ScheduleParams) (h : ParsedHigh) (bs : CircuitStore)
    (xs : List ℕ) :
    let prep := highCorePrepFn P ((h, bs), xs)
    let out := highScheduleFn P (schedInOf h bs (Code.encode (Value := ℕ) (h, bs)).length 0)
    prep.1.1 = (h.n, h.m) ∧
    prep.1.2.1 = (Code.encode (Value := ℕ) (h, bs)).length ∧
    prep.1.2.2 = out := by
  refine ⟨rfl, baseCodeLen_eq (h, bs), ?_⟩
  change highScheduleFn P (schedInOf h bs (baseCodeLen (h, bs)) 0) = _
  rw [baseCodeLen_eq (h, bs)]

private lemma highCoreStage1Fn_hdr (prog1 : Prog) (st : HighPrepOut) :
    (highCoreStage1Fn prog1 st).1.1 = st.1 := rfl

set_option maxHeartbeats 600000 in
/-- **Unconditional near-linear cost bound** of `B.region` for EVERY `x : HighInput` and
EVERY `xs : List ℕ` (independent of `xs.length`!). -/
theorem highCore_cost_le {a : ℕ} (B : HighBundle a) :
    ∃ (C d : ℕ), ∀ (x : HighInput) (xs : List ℕ),
      B.region.plan.cost ((ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData), xs) ≤
        C * (PublicInput.size x + 1) * (logScale x) ^ d := by
  obtain ⟨E_clip, A_clip_raw, copyCirc, C_circ, copyCS, measureCS, C_cl,
    setupBuild, R1, A_setup, C_w, C1_raw, e1_raw, R2, C2_raw, e2_raw,
    K1_raw, C1_ex_raw, d1_ex_raw, K2_raw, C2_ex_raw, d2_ex_raw,
    _, _, hP, hclip, hcopyCirc, _, _, _, hstage2, _, hex2⟩ := B.valid
  obtain ⟨C_tape, d_tape, C_L, d_L, C_T, d_T, C_s, d_s, hasymp⟩ := highSchedule_asymp B.P
  let tblConst := 2 * (VM.table (MachineKit.Portable.flat B.prog1)).length +
      2 * (VM.table (MachineKit.Portable.flat B.prog2)).length + 2000
  let d := max d_tape (max (2 * d_L + d_T) d_s) + 1
  let CL' := (C_L + 1) * 2 ^ d_L
  let C := 20000 * (CL' + 1) ^ 2 * (C_T + 1) + 10 * C_tape + C_s * 2 ^ d_s + tblConst + 2000
  refine ⟨C, d, fun x xs => ?_⟩
  have hls1 : 1 ≤ logScale x := by unfold logScale; omega
  have hsz1 : 1 ≤ PublicInput.size x := (highData_size_bounds x).1
  by_cases hm0 : x.1.m = 0
  · simp only [HighBundle.region, highCoreRegionOf, VerifiedRegion.congr_cost,
      VerifiedRegion.branch_cost]
    have hcond : (ParsedHigh.ofHighData x.1).1.1.2.1 = 0 := hm0
    rw [if_pos hcond]
    have hc_emp := constAcceptBaseRegion_cost_le
      ((ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData), xs)
    have h1 : 1 ≤ (PublicInput.size x + 1) * logScale x ^ d :=
      Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hls1)
    have hC : 30 ≤ C := by dsimp only [C]; omega
    calc 1 + constAcceptBaseRegion.plan.cost
          ((ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData), xs)
        ≤ 30 := by omega
      _ ≤ C := hC
      _ ≤ C * ((PublicInput.size x + 1) * logScale x ^ d) := Nat.le_mul_of_pos_right _ h1
      _ = C * (PublicInput.size x + 1) * logScale x ^ d := by ring
  · have hm : 1 ≤ x.1.m := Nat.pos_of_ne_zero hm0
    set h := ParsedHigh.ofHighData x.1
    set bs := highCircuitStore x.1.toCircData
    set baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    set inp := schedInOf h bs baseLen 0
    obtain ⟨out, hout_eq⟩ : ∃ o : SchedOut, o = highScheduleFn B.P inp := ⟨_, rfl⟩
    set L1 := out.2.2.1.1
    set T1 := out.2.2.1.2
    set L2 := out.2.2.2.1.1
    set T2 := out.2.2.2.1.2
    obtain ⟨htot_a, hL1_a, hL2_a, hT1_a, hT2_a, hs_a⟩ := hasymp x hm 0
    have hval := highSchedule_valid B.P x hm 0
    have hclk := highSchedule_query_tape_clocks B.P C1_raw C2_raw (4 * K1_raw) (4 * K2_raw)
      (by rw [hP]; exact le_max_left 1 _) (by rw [hP]) (by rw [hP])
      (by rw [hP]; dsimp only; omega) (by rw [hP]; dsimp only; omega)
      (by rw [hP]; exact le_max_left 1 _) x hm 0
    have hinLen_clks := highSchedule_inLen_le_clocks B.P x
    have hL1_le_L2 := hval.L1_le_L2
    have hL2_met := hval.L2_metric
    have hWext_ex := hval.W_ext_exists
    have hsv := hval.seeds_valid
    have htps_eq := hval.tps_eq
    have hb_eval_pos := hval.b_eval_pos
    have hW_eval_ge := hval.W_eval_ge
    have hW_eval_load := hval.W_eval_load
    have hb_eval_κ := hval.b_eval_κ
    have hb_eval_K := hval.b_eval_K
    have hcapOut_eq := hval.capOut_eq
    have hcapOut_lt_L2 := hval.capOut_lt_L2
    have hL1_exps := hval.exps_lt_L1.1
    have hscale_b := scale_b_eval_eq B.P (schedInOf h bs baseLen 0)
    have hT_q2 := hclk.2.1
    have hT_ev := hclk.2.2.1
    have hT2_cost := hclk.2.2.2.2.2.1
    have hT2_inLen := hinLen_clks.2
    clear hval hclk hinLen_clks
    obtain ⟨st1_c, hst1_def⟩ : ∃ s : HighStage1RunOut,
        s = highCoreStage1Fn B.prog1 (highCorePrepFn B.P ((h, bs), xs)) := ⟨_, rfl⟩
    obtain ⟨hst1_eq, ha_le, hb_le, hc_ls1, hc_ls2, hc_ls3, hc_ls4⟩ :=
      highCoreStage1Fn_eq_tuple B.P B.prog1 x xs
    dsimp only at htot_a hL1_a hL2_a hT1_a hT2_a hs_a hL1_le_L2 hL2_met hWext_ex hsv htps_eq
    dsimp only at hb_eval_pos hW_eval_ge hW_eval_load hb_eval_κ hb_eval_K hcapOut_eq hcapOut_lt_L2
    try dsimp only at hL1_exps hT_q2 hT_ev hT2_cost hT2_inLen hst1_eq ha_le hb_le hc_ls1 hc_ls2 hc_ls3 hc_ls4
    rw [← hout_eq] at htot_a hL1_a hL2_a hT1_a hT2_a hL1_le_L2 hL2_met hWext_ex hsv htps_eq
    rw [← hout_eq] at hb_eval_pos hW_eval_ge hW_eval_load hb_eval_κ hb_eval_K hcapOut_eq hcapOut_lt_L2
    rw [← hout_eq] at hL1_exps hscale_b hT_q2 hT_ev hT2_cost hT2_inLen hst1_eq ha_le hb_le
    rw [← hst1_def] at hst1_eq ha_le hb_le hc_ls1 hc_ls2 hc_ls3 hc_ls4
    have hrep2_len := (highCore_stage2_replay_aux B.P B.prog2 E_clip A_clip_raw copyCirc C_circ C_cl
      A_setup C_w C1_raw e1_raw R2 C2_raw e2_raw K1_raw C1_ex_raw d1_ex_raw K2_raw C2_ex_raw d2_ex_raw
      hP hclip hcopyCirc hstage2 hex2 x hm st1_c.1.2 st1_c.2.2 out
      ha_le hb_le hc_ls1 hc_ls2 hc_ls3 hc_ls4
      hL1_le_L2 hL2_met hWext_ex hsv htps_eq hb_eval_pos hW_eval_ge hW_eval_load
      hb_eval_κ hb_eval_K hcapOut_eq hcapOut_lt_L2 hL1_exps hscale_b hT_q2 hT_ev hT2_cost hT2_inLen).1
    have hbl_sz : baseLen ≤ 45 * PublicInput.size x := highBaseLen_le_size x
    have hm_sz : x.1.m ≤ PublicInput.size x := (highData_size_bounds x).2.2.1
    have hlx_le : logScale x + Nat.clog 2 (0 + 1) + 1 ≤ 2 * logScale x := by
      have h01 : Nat.clog 2 (0 + 1) = 0 := by decide
      rw [h01]; omega
    have hL1_le : L1 + 1 ≤ (CL' + 1) * logScale x ^ d_L := by
      have hpow : (logScale x + Nat.clog 2 (0 + 1) + 1) ^ d_L ≤ 2 ^ d_L * logScale x ^ d_L := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hlx_le d_L
      have h1 : L1 ≤ CL' * logScale x ^ d_L := by
        calc L1 ≤ C_L * (logScale x + Nat.clog 2 (0 + 1) + 1) ^ d_L := hL1_a
          _ ≤ (C_L + 1) * (2 ^ d_L * logScale x ^ d_L) := Nat.mul_le_mul (by omega) hpow
          _ = CL' * logScale x ^ d_L := by dsimp only [CL']; ring
      have h2 : 1 ≤ logScale x ^ d_L := Nat.one_le_pow _ _ hls1
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hL2_le : L2 + 1 ≤ (CL' + 1) * logScale x ^ d_L := by
      have hpow : (logScale x + Nat.clog 2 (0 + 1) + 1) ^ d_L ≤ 2 ^ d_L * logScale x ^ d_L := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hlx_le d_L
      have h1 : L2 ≤ CL' * logScale x ^ d_L := by
        calc L2 ≤ C_L * (logScale x + Nat.clog 2 (0 + 1) + 1) ^ d_L := hL2_a
          _ ≤ (C_L + 1) * (2 ^ d_L * logScale x ^ d_L) := Nat.mul_le_mul (by omega) hpow
          _ = CL' * logScale x ^ d_L := by dsimp only [CL']; ring
      have h2 : 1 ≤ logScale x ^ d_L := Nat.one_le_pow _ _ hls1
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hT1_le : T1 + 1 ≤ (C_T + 1) * (PublicInput.size x + 1) * logScale x ^ d_T := by
      have h1 : 1 ≤ (PublicInput.size x + 1) * logScale x ^ d_T :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hls1)
      have hT1' : T1 ≤ C_T * (PublicInput.size x + 1) * logScale x ^ d_T := by simpa using hT1_a
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have hT2_le : T2 + 1 ≤ (C_T + 1) * (PublicInput.size x + 1) * logScale x ^ d_T := by
      have h1 : 1 ≤ (PublicInput.size x + 1) * logScale x ^ d_T :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hls1)
      have hT2' : T2 ≤ C_T * (PublicInput.size x + 1) * logScale x ^ d_T := hT2_a
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have hL2T1 : (L1 + 1) ^ 2 * (T1 + 1) ≤ (CL' + 1) ^ 2 * (C_T + 1) * (PublicInput.size x + 1) * logScale x ^ d := by
      have hsq : (L1 + 1) ^ 2 ≤ (CL' + 1) ^ 2 * logScale x ^ (2 * d_L) := by
        calc (L1 + 1) ^ 2 ≤ ((CL' + 1) * logScale x ^ d_L) ^ 2 := Nat.pow_le_pow_left hL1_le 2
          _ = (CL' + 1) ^ 2 * (logScale x ^ d_L) ^ 2 := by rw [mul_pow]
          _ = (CL' + 1) ^ 2 * logScale x ^ (2 * d_L) := by rw [← pow_mul, mul_comm d_L 2]
      have hd_le : 2 * d_L + d_T ≤ d := by dsimp only [d]; omega
      calc (L1 + 1) ^ 2 * (T1 + 1)
          ≤ ((CL' + 1) ^ 2 * logScale x ^ (2 * d_L)) * ((C_T + 1) * (PublicInput.size x + 1) * logScale x ^ d_T) :=
            Nat.mul_le_mul hsq hT1_le
        _ = (CL' + 1) ^ 2 * (C_T + 1) * (PublicInput.size x + 1) * (logScale x ^ (2 * d_L) * logScale x ^ d_T) := by ring
        _ = (CL' + 1) ^ 2 * (C_T + 1) * (PublicInput.size x + 1) * logScale x ^ (2 * d_L + d_T) := by rw [← pow_add]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hls1 hd_le)
    have hL2T2 : (L2 + 1) ^ 2 * (T2 + 1) ≤ (CL' + 1) ^ 2 * (C_T + 1) * (PublicInput.size x + 1) * logScale x ^ d := by
      have hsq : (L2 + 1) ^ 2 ≤ (CL' + 1) ^ 2 * logScale x ^ (2 * d_L) := by
        calc (L2 + 1) ^ 2 ≤ ((CL' + 1) * logScale x ^ d_L) ^ 2 := Nat.pow_le_pow_left hL2_le 2
          _ = (CL' + 1) ^ 2 * (logScale x ^ d_L) ^ 2 := by rw [mul_pow]
          _ = (CL' + 1) ^ 2 * logScale x ^ (2 * d_L) := by rw [← pow_mul, mul_comm d_L 2]
      have hd_le : 2 * d_L + d_T ≤ d := by dsimp only [d]; omega
      calc (L2 + 1) ^ 2 * (T2 + 1)
          ≤ ((CL' + 1) ^ 2 * logScale x ^ (2 * d_L)) * ((C_T + 1) * (PublicInput.size x + 1) * logScale x ^ d_T) :=
            Nat.mul_le_mul hsq hT2_le
        _ = (CL' + 1) ^ 2 * (C_T + 1) * (PublicInput.size x + 1) * (logScale x ^ (2 * d_L) * logScale x ^ d_T) := by ring
        _ = (CL' + 1) ^ 2 * (C_T + 1) * (PublicInput.size x + 1) * logScale x ^ (2 * d_L + d_T) := by rw [← pow_add]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hls1 hd_le)
    -- Sum Stage 0 + Stage 1 + Stage 2 costs!
    simp only [HighBundle.region, highCoreRegionOf, highCoreNonEmptyRegion, highCorePost1Region,
      VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.thenDo_cost]
    have hcond : ¬ (h.1.1.2.1 = 0) := hm0
    rw [if_neg hcond]
    have hc_prep := highCorePrepRegion_cost_le B.P ((h, bs), xs)
    have hbl_eq : baseCodeLen (h, bs) = baseLen := baseCodeLen_eq (h, bs)
    dsimp only at hc_prep
    rw [hbl_eq] at hc_prep
    change (highCorePrepRegion B.P).plan.cost ((h, bs), xs) ≤
      13 * baseLen + (highScheduleRegion B.P).plan.cost inp + 5 * (highScheduleFn B.P inp).2.2.2.2.2 + 50 at hc_prep
    rw [← hout_eq] at hc_prep
    have hprep_p := highCorePrepFn_proj B.P h bs xs
    have hst1_hdr : (highCoreStage1Fn B.prog1 (highCorePrepFn B.P ((h, bs), xs))).1.1 =
        (highCorePrepFn B.P ((h, bs), xs)).1 := highCoreStage1Fn_hdr _ _
    have hc_st1 : (highCoreStage1Region B.prog1).plan.cost (highCorePrepFn B.P ((h, bs), xs)) ≤
        300 * (L1 + 1) ^ 2 * (T1 + 1) +
        T1 * (300 * (L1 + 1) ^ 2 + 10 * L1 + 30) +
        35 * L1 + 2 * (VM.table (MachineKit.Portable.flat B.prog1)).length + 400 := by
      have h0 := highCoreStage1Region_cost_le B.prog1 (highCorePrepFn B.P ((h, bs), xs))
      dsimp only at h0
      rw [hprep_p.2.2, ← hout_eq] at h0
      exact h0
    have hc_st2 : (highCoreStage2Region B.prog2).plan.cost st1_c ≤
        300 * (L2 + 1) ^ 2 * (T2 + 1) + T2 * (300 * (L2 + 1) ^ 2 + 10 * L2 + 30) +
        (5 * L2 + 20) * (16 + 2 * T2) + 5 * x.1.m +
        2 * (VM.table (MachineKit.Portable.flat B.prog2)).length + 300 := by
      have hL2_pos : 1 ≤ L2 := by omega
      rw [hst1_eq]
      exact highCoreStage2Region_cost_le B.prog2
        ((((x.1.n, x.1.m), baseLen, out), st1_c.1.2), (Code.encode (Value := ℕ) (h, bs), st1_c.2.2))
        hrep2_len hL2_pos
    have hpost_le :
        (if (highCoreStage1Fn B.prog1 (highCorePrepFn B.P ((h, bs), xs))).1.2.1 = 1 then
          (highCoreStage2Region B.prog2).plan.cost
            (highCoreStage1Fn B.prog1 (highCorePrepFn B.P ((h, bs), xs)))
        else constRejectStage1Region.plan.cost
            (highCoreStage1Fn B.prog1 (highCorePrepFn B.P ((h, bs), xs)))) ≤
        300 * (L2 + 1) ^ 2 * (T2 + 1) + T2 * (300 * (L2 + 1) ^ 2 + 10 * L2 + 30) +
        (5 * L2 + 20) * (16 + 2 * T2) + 5 * x.1.m +
        2 * (VM.table (MachineKit.Portable.flat B.prog2)).length + 300 := by
      split_ifs
      · rw [← hst1_def]; exact hc_st2
      · have hrj := constRejectStage1Region_cost_le
          (highCoreStage1Fn B.prog1 (highCorePrepFn B.P ((h, bs), xs)))
        omega
    -- Simplify every term into `U := (PublicInput.size x + 1) * logScale x ^ d`
    set U := (PublicInput.size x + 1) * logScale x ^ d
    have hU1 : 1 ≤ U := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hls1)
    have hszU : PublicInput.size x ≤ U := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hls1))
    have htotU : out.2.2.2.2.2 ≤ C_tape * U := by
      calc out.2.2.2.2.2 ≤ C_tape * PublicInput.size x * logScale x ^ d_tape := htot_a
        _ ≤ C_tape * (PublicInput.size x + 1) * logScale x ^ d :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _))
              (Nat.pow_le_pow_right hls1 (by dsimp only [d]; omega))
        _ = C_tape * U := by dsimp only [U]; ring
    have hsU : (highScheduleRegion B.P).plan.cost inp ≤ C_s * 2 ^ d_s * U := by
      have hpow : (logScale x + Nat.clog 2 (0 + 1) + 1) ^ d_s ≤ 2 ^ d_s * logScale x ^ d_s := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hlx_le d_s
      calc (highScheduleRegion B.P).plan.cost inp
          ≤ C_s * (logScale x + Nat.clog 2 (0 + 1) + 1) ^ d_s := hs_a
        _ ≤ C_s * (2 ^ d_s * logScale x ^ d_s) := Nat.mul_le_mul_left _ hpow
        _ = C_s * 2 ^ d_s * (1 * logScale x ^ d_s) := by ring
        _ ≤ C_s * 2 ^ d_s * ((PublicInput.size x + 1) * logScale x ^ d) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega)
              (Nat.pow_le_pow_right hls1 (by dsimp only [d]; omega)))
    have hterm1 : 300 * (L1 + 1) ^ 2 * (T1 + 1) + T1 * (300 * (L1 + 1) ^ 2 + 10 * L1 + 30) + 35 * L1 ≤
        1000 * (CL' + 1) ^ 2 * (C_T + 1) * U := by
      have h1 : T1 * (300 * (L1 + 1) ^ 2 + 10 * L1 + 30) ≤ 340 * ((L1 + 1) ^ 2 * (T1 + 1)) := by
        have hL1sq : L1 ≤ (L1 + 1) ^ 2 := by nlinarith only
        have h1sq : 1 ≤ (L1 + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
        have : 300 * (L1 + 1) ^ 2 + 10 * L1 + 30 ≤ 340 * (L1 + 1) ^ 2 := by omega
        calc T1 * (300 * (L1 + 1) ^ 2 + 10 * L1 + 30)
            ≤ (T1 + 1) * (340 * (L1 + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ _) this
          _ = 340 * ((L1 + 1) ^ 2 * (T1 + 1)) := by ring
      have h2 : 35 * L1 ≤ 35 * ((L1 + 1) ^ 2 * (T1 + 1)) := by
        have : L1 ≤ (L1 + 1) ^ 2 * (T1 + 1) := by nlinarith only
        omega
      have h3 : 300 * (L1 + 1) ^ 2 * (T1 + 1) = 300 * ((L1 + 1) ^ 2 * (T1 + 1)) := by ring
      have h4 : 1000 * ((L1 + 1) ^ 2 * (T1 + 1)) ≤ 1000 * (CL' + 1) ^ 2 * (C_T + 1) * U := by
        calc 1000 * ((L1 + 1) ^ 2 * (T1 + 1))
            ≤ 1000 * ((CL' + 1) ^ 2 * (C_T + 1) * (PublicInput.size x + 1) * logScale x ^ d) :=
              Nat.mul_le_mul_left 1000 hL2T1
          _ = 1000 * (CL' + 1) ^ 2 * (C_T + 1) * U := by dsimp only [U]; ring
      omega
    have hterm2 : 300 * (L2 + 1) ^ 2 * (T2 + 1) + T2 * (300 * (L2 + 1) ^ 2 + 10 * L2 + 30) +
        (5 * L2 + 20) * (16 + 2 * T2) ≤ 2000 * (CL' + 1) ^ 2 * (C_T + 1) * U := by
      have h1 : T2 * (300 * (L2 + 1) ^ 2 + 10 * L2 + 30) ≤ 340 * ((L2 + 1) ^ 2 * (T2 + 1)) := by
        have hL2sq : L2 ≤ (L2 + 1) ^ 2 := by nlinarith only
        have h1sq : 1 ≤ (L2 + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
        have : 300 * (L2 + 1) ^ 2 + 10 * L2 + 30 ≤ 340 * (L2 + 1) ^ 2 := by omega
        calc T2 * (300 * (L2 + 1) ^ 2 + 10 * L2 + 30)
            ≤ (T2 + 1) * (340 * (L2 + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ _) this
          _ = 340 * ((L2 + 1) ^ 2 * (T2 + 1)) := by ring
      have h2 : (5 * L2 + 20) * (16 + 2 * T2) ≤ 400 * ((L2 + 1) ^ 2 * (T2 + 1)) := by
        have : 5 * L2 + 20 ≤ 25 * (L2 + 1) ^ 2 := by nlinarith only
        have : 16 + 2 * T2 ≤ 16 * (T2 + 1) := by omega
        calc (5 * L2 + 20) * (16 + 2 * T2) ≤ (25 * (L2 + 1) ^ 2) * (16 * (T2 + 1)) :=
              Nat.mul_le_mul ‹_› ‹_›
          _ = 400 * ((L2 + 1) ^ 2 * (T2 + 1)) := by ring
      have h3 : 300 * (L2 + 1) ^ 2 * (T2 + 1) = 300 * ((L2 + 1) ^ 2 * (T2 + 1)) := by ring
      have h4 : 2000 * ((L2 + 1) ^ 2 * (T2 + 1)) ≤ 2000 * (CL' + 1) ^ 2 * (C_T + 1) * U := by
        calc 2000 * ((L2 + 1) ^ 2 * (T2 + 1))
            ≤ 2000 * ((CL' + 1) ^ 2 * (C_T + 1) * (PublicInput.size x + 1) * logScale x ^ d) :=
              Nat.mul_le_mul_left 2000 hL2T2
          _ = 2000 * (CL' + 1) ^ 2 * (C_T + 1) * U := by dsimp only [U]; ring
      omega
    have htblU : tblConst ≤ tblConst * U := Nat.le_mul_of_pos_right _ hU1
    have h12 : 1000 * (CL' + 1) ^ 2 * (C_T + 1) * U + 2000 * (CL' + 1) ^ 2 * (C_T + 1) * U ≤
        20000 * (CL' + 1) ^ 2 * (C_T + 1) * U := by
      set M := (CL' + 1) ^ 2 * (C_T + 1) * U
      have h1 : 1000 * (CL' + 1) ^ 2 * (C_T + 1) * U = 1000 * M := by dsimp only [M]; ring
      have h2 : 2000 * (CL' + 1) ^ 2 * (C_T + 1) * U = 2000 * M := by dsimp only [M]; ring
      have h3 : 20000 * (CL' + 1) ^ 2 * (C_T + 1) * U = 20000 * M := by dsimp only [M]; ring
      omega
    have hCU_eq : C * (PublicInput.size x + 1) * logScale x ^ d =
        20000 * (CL' + 1) ^ 2 * (C_T + 1) * U + 10 * (C_tape * U) +
        C_s * 2 ^ d_s * U + tblConst * U + 2000 * U := by
      dsimp only [C, U]; ring
    rw [hCU_eq]
    dsimp only [tblConst] at htblU ⊢
    omega

/-- **Polynomial output `inputMetric` bound** of `B.run`. -/
theorem highCore_output_metric {a : ℕ} (B : HighBundle a) (x : HighInput) (xs : List ℕ) :
    inputMetric (B.run ((ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData), xs)) ≤
      32 * (PublicInput.R x + 2) ^ 3200 := by
  set y := B.run ((ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData), xs)
  obtain ⟨_, _, hcap, hlen, hpr⟩ := highCore_sound B x xs
  have hsubR_le : (ParsedHigh.ofHighData x.1).subR ≤ (x.1.R + 2) ^ 12 := highSubR_le x
  have hR2 : 2 ≤ x.1.R := (highData_R_bounds x).1
  have hS : (ParsedHigh.ofHighData x.1).subR + 2 ≤ 2 * (x.1.R + 2) ^ 12 := by
    have : 2 ≤ (x.1.R + 2) ^ 12 := (by decide : 2 ≤ 4 ^ 12).trans (Nat.pow_le_pow_left (by omega) 12)
    omega
  have hcap_poly : powNatSq256 ((ParsedHigh.ofHighData x.1).subR + 2) ≤
      (x.1.R + 2) ^ 3200 := by
    rw [powNatSq256_eq]
    have h2 : 2 * (x.1.R + 2) ^ 12 ≤ (x.1.R + 2) ^ 12 + (x.1.R + 2) ^ 12 := by omega
    have h2le : 2 ≤ x.1.R + 2 := by omega
    have hbase : (ParsedHigh.ofHighData x.1).subR + 2 ≤ (x.1.R + 2) ^ 13 := by
      calc (ParsedHigh.ofHighData x.1).subR + 2 ≤ 2 * (x.1.R + 2) ^ 12 := hS
        _ ≤ (x.1.R + 2) * (x.1.R + 2) ^ 12 := Nat.mul_le_mul_right _ h2le
        _ = (x.1.R + 2) ^ 13 := (pow_succ' _ 12).symm
    have h13 : 13 * 256 = 3328 := by decide
    -- Wait: 12 * 256 = 3072, and 2^256 ≤ (x.1.R + 2)^128 since x.1.R + 2 ≥ 4 = 2^2!
    have h4 : 4 ≤ x.1.R + 2 := by omega
    have h2_256 : 2 ^ 256 ≤ (x.1.R + 2) ^ 128 := by
      calc 2 ^ 256 = (2 ^ 2) ^ 128 := by rw [← pow_mul]
        _ ≤ (x.1.R + 2) ^ 128 := Nat.pow_le_pow_left h4 128
    calc ((ParsedHigh.ofHighData x.1).subR + 2) ^ 256
        ≤ (2 * (x.1.R + 2) ^ 12) ^ 256 := Nat.pow_le_pow_left hS 256
      _ = 2 ^ 256 * ((x.1.R + 2) ^ 12) ^ 256 := by rw [mul_pow]
      _ = 2 ^ 256 * (x.1.R + 2) ^ 3072 := by rw [← pow_mul]
      _ ≤ (x.1.R + 2) ^ 128 * (x.1.R + 2) ^ 3072 := Nat.mul_le_mul_right _ h2_256
      _ = (x.1.R + 2) ^ 3200 := by rw [← pow_add]
  have hmet := inputMetric_le_of_bound y (fun v hv => (hcap v hv).trans hcap_poly)
  have helen : (Code.encode (Value := ℕ) y).length ≤ 4 + 2 * x.1.m := by
    have hlen' : y.2.2.1.length ≤ x.1.m := hlen
    have hpr' : y.2.2.2 = [] := hpr
    generalize y = y' at hlen' hpr'
    rcases y' with ⟨fl, den, fs, ps⟩
    dsimp only at hlen' hpr'
    subst hpr'
    change ([fl] ++ ([den] ++ ((fs.length :: fs.flatMap (Code.encode (Value := ℕ))) ++ [0]))).length ≤ _
    have hfm : ∀ fs : List (ℕ × ℕ),
        (fs.flatMap (Code.encode (Value := ℕ))).length = 2 * fs.length := by
      intro l
      induction l with
      | nil => simp
      | cons q tl ih =>
        rcases q with ⟨q1, q2⟩
        simp only [List.flatMap_cons, List.length_append]
        have hq : (Code.encode (Value := ℕ) (q1, q2)).length = 2 := by
          change ([q1] ++ [q2]).length = 2; rfl
        rw [hq, ih]; simp; omega
    simp only [List.length_append, List.length_cons, List.length_nil, hfm fs]
    omega
  have hm_R : x.1.m ≤ x.1.R := by have := (highData_R_bounds x).2.1; omega
  have h4m : 4 + 2 * x.1.m ≤ 4 * (x.1.R + 2) ^ 3200 := by
    have : x.1.R + 2 ≤ (x.1.R + 2) ^ 3200 := Nat.le_self_pow (Nat.succ_ne_zero 3199) _
    omega
  have hgoal : (Code.encode (Value := ℕ) y).length + (x.1.R + 2) ^ 3200 ≤ 32 * (x.1.R + 2) ^ 3200 := by
    omega
  exact hmet.trans (by omega)

end BlockFlow.Word.Applications.High
