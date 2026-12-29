import Formalgo.Lib.IR.NatRAM
import Formalgo.Lib.IR.Pass1Frame

/-!
# Pass 2 compiler and code layout

LLM-generated; not checked by a human.

Compiles a `BlockProg` (`Formalgo.Lib.IR.BlockMach`, satisfying `wfFrame`, `wfTargets`, and
`retTable` bounds from Pass 1) into a flat `NatProg` (`Formalgo.Lib.IR.NatRAM`) using a
multiplication-free **6-lane flat memory layout**:
- Lane 0 (`6*s + 0`): Call stack (uniform frames of size `F := bp.initFrame` plus 2 link words
  `(oldFP, retSite)` between consecutive frames).
- Lane 1 (`6*b + 1`): Block directory (`dir[b] = heapWords (heap.take b)`).
- Lane 2 (`6*h + 2`): Heap arena (`heap[off] = a.size`, `heap[off + 1 + i] = a[i]`).
- Lane 3 (`6*j + 3`): Output staging buffer (`outBuf[j] = outStream[j]`).
- Lane 4 (`6*m + 4`): Arena mark stack (`marks[2*i] = m`, `marks[2*i + 1] = heapWords (take m)`).
- Lane 5 (`6*i + 5`): Staged return values (`retBuf[0] = retVals.length`,
  `retBuf[i + 1] = retVals[i]`).

Main exports:
- `compileNat`, `compileNatStepFactor`, `compileNatMemSlope`, `compileNatMemConst`,
  `compileNatMaxMem`
- `compileNat_supported`
- The simulation proof in `Pass2Arena` supplies `compileNat_sound`.
-/

namespace Formalgo.Lib.IR

/-! ## Registers, Memory Lanes, and Compiler Definitions -/

/-- Fixed `NatRAM` register assignment (10 state registers + 6 scratch registers). -/
abbrev rSP : NReg := ⟨0, by decide⟩
abbrev rFP : NReg := ⟨1, by decide⟩
abbrev rNextBlk : NReg := ⟨2, by decide⟩
abbrev rHP : NReg := ⟨3, by decide⟩
abbrev rInPtr : NReg := ⟨4, by decide⟩
abbrev rOutCnt : NReg := ⟨5, by decide⟩
abbrev rMarkSP : NReg := ⟨6, by decide⟩
abbrev rRetSite : NReg := ⟨7, by decide⟩
abbrev rOne : NReg := ⟨8, by decide⟩
abbrev rZero : NReg := ⟨9, by decide⟩
abbrev rT0 : NReg := ⟨10, by decide⟩
abbrev rT1 : NReg := ⟨11, by decide⟩
abbrev rT2 : NReg := ⟨12, by decide⟩
abbrev rT3 : NReg := ⟨13, by decide⟩
abbrev rT4 : NReg := ⟨14, by decide⟩
abbrev rT5 : NReg := ⟨15, by decide⟩

/-- Replace `dstR` (`x`) with `6 * x + lane`, clobbering `tmpR`, using only `.add`/`.const`. -/
def emitLaneAddr (dstR tmpR : NReg) (lane : ℕ) : List NatInstr :=
  [ .bin .add dstR dstR dstR,
    .bin .add tmpR dstR dstR,
    .bin .add dstR dstR tmpR,
    .const tmpR lane,
    .bin .add dstR dstR tmpR ]

/-- Load local slot `slot` from the active call frame (Lane 0) into `dstR`.
Clobbers `dstR`, `rT4`, `rT5`. -/
def emitLoadLocal (dstR : NReg) (slot : ℕ) : List NatInstr :=
  [ .const rT4 slot,
    .bin .add rT4 rFP rT4 ] ++
  emitLaneAddr rT4 rT5 0 ++
  [ .loadMem dstR rT4 ]

/-- Store register `srcR` into local slot `slot` of the active call frame (Lane 0).
Clobbers `rT4`, `rT5`. -/
def emitStoreLocal (srcR : NReg) (slot : ℕ) : List NatInstr :=
  [ .const rT4 slot,
    .bin .add rT4 rFP rT4 ] ++
  emitLaneAddr rT4 rT5 0 ++
  [ .storeMem rT4 srcR ]

/-- Load `mem[6 * reg[idxR] + lane]` into `dstR`. Clobbers `dstR`, `rT4`, `rT5`. -/
def emitLoadLane (dstR idxR : NReg) (lane : ℕ) : List NatInstr :=
  [ .copy rT4 idxR ] ++
  emitLaneAddr rT4 rT5 lane ++
  [ .loadMem dstR rT4 ]

/-- Store `reg[srcR]` into `mem[6 * reg[idxR] + lane]`. Clobbers `rT4`, `rT5`. -/
def emitStoreLane (idxR srcR : NReg) (lane : ℕ) : List NatInstr :=
  [ .copy rT4 idxR ] ++
  emitLaneAddr rT4 rT5 lane ++
  [ .storeMem rT4 srcR ]

/-- Length of lowered binary-op sequence for `op`. -/
def binOpLen : BinOp → ℕ
  | .add | .sub | .mul | .div | .less => 1
  | .le => 2
  | .eq | .ne => 4
  | .and | .or => 5

/-- Lower a `BinOp` reading operands `(rT0, rT1)` and writing result to `rT2` at PC `p`. -/
def emitBinOp (op : BinOp) (p : ℕ) : List NatInstr :=
  match op with
  | .add => [.bin .add rT2 rT0 rT1]
  | .sub => [.bin .sub rT2 rT0 rT1]
  | .mul => [.bin .mul rT2 rT0 rT1]
  | .div => [.bin .div rT2 rT0 rT1]
  | .less => [.bin .less rT2 rT0 rT1]
  | .le =>
      [ .bin .less rT2 rT1 rT0,
        .bin .sub rT2 rOne rT2 ]
  | .eq =>
      [ .branchEq rT0 rT1 (p + 1) (p + 3),
        .copy rT2 rOne,
        .jump (p + 4),
        .copy rT2 rZero ]
  | .ne =>
      [ .branchEq rT0 rT1 (p + 1) (p + 3),
        .copy rT2 rZero,
        .jump (p + 4),
        .copy rT2 rOne ]
  | .and =>
      [ .branchEq rT0 rZero (p + 4) (p + 1),
        .branchEq rT1 rZero (p + 4) (p + 2),
        .copy rT2 rOne,
        .jump (p + 5),
        .copy rT2 rZero ]
  | .or =>
      [ .branchEq rT0 rZero (p + 1) (p + 2),
        .branchEq rT1 rZero (p + 4) (p + 2),
        .copy rT2 rOne,
        .jump (p + 5),
        .copy rT2 rZero ]

/-- Copy argument pairs `(src, dst)` from `rFP + src` into `rT0 + dst` on Lane 0. -/
def emitCopyArgs : List (ℕ × ℕ) → List NatInstr
  | [] => []
  | (src, dst) :: rest =>
      emitLoadLocal rT1 src ++
      [ .const rT2 dst,
        .bin .add rT2 rT0 rT2 ] ++
      emitStoreLane rT2 rT1 0 ++
      emitCopyArgs rest

/-- Save callee return slots `srcs` into Lane 5 starting at index `i + 1`. -/
def emitSaveRets (i : ℕ) : List ℕ → List NatInstr
  | [] => []
  | src :: rest =>
      emitLoadLocal rT0 src ++
      [ .const rT1 (i + 1) ] ++
      emitStoreLane rT1 rT0 5 ++
      emitSaveRets (i + 1) rest

/-- Receive staged return values from Lane 5 into caller locals `dsts`, stopping at `rT2`. -/
def emitRecvRetsAux (donePC p i : ℕ) : List ℕ → List NatInstr
  | [] => []
  | dst :: rest =>
      [ .const rT1 i,
        .branchEq rT1 rT2 donePC (p + 2),
        .const rT1 (i + 1) ] ++
      emitLoadLane rT0 rT1 5 ++
      emitStoreLocal rT0 dst ++
      emitRecvRetsAux donePC (p + 18) (i + 1) rest

/-- Exact number of `NatInstr`s emitted for a single `BlockInstr`. -/
def lowerInstrLen : BlockInstr → ℕ
  | .setConst _ _ => 9
  | .copy _ _ => 16
  | .bin op _ _ _ => 24 + binOpLen op
  | .alloc _ _ _ => 52
  | .load _ _ _ => 40
  | .store _ _ _ => 40
  | .lenOf _ _ => 30
  | .branchNZ _ _ _ => 9
  | .jump _ => 1
  | .callFrame argSrcs argDsts _ _ _ => 34 + 17 * min argSrcs.length argDsts.length
  | .retFrame retSrcs => 27 + 16 * retSrcs.length
  | .recvRets dsts => 14 + 18 * dsts.length
  | .enterArena => 16
  | .exitArena => 16
  | .readIn _ => 12
  | .writeOut _ => 16
  | .halt => 1

/-- Prologue emitted at PC `0..2`: `rOne := 1`, `rInPtr := 3`, `rSP := F`. -/
def emitPrologue (F : ℕ) : List NatInstr :=
  [ .const rOne 1,
    .const rInPtr 3,
    .const rSP F ]

/-- Starting `NatRAM` PC of `bp.code[i]` (with `blockPC bp 0 = 3`). -/
def blockPC (bp : BlockProg) (i : ℕ) : ℕ :=
  3 + ((bp.code.take i).map lowerInstrLen).sum

/-- Starting `NatRAM` PC of the static return-site dispatch chain. -/
def retDispatchPC (bp : BlockProg) : ℕ :=
  blockPC bp bp.code.length

/-- Starting `NatRAM` PC of the halt epilogue that flushes Lane 3 to the tape. -/
def haltEpiloguePC (bp : BlockProg) : ℕ :=
  retDispatchPC bp + 2 * bp.retTable.length

/-- Lower a single `BlockInstr` located at `NatRAM` PC `p`. -/
def lowerInstr (bp : BlockProg) (p : ℕ) : BlockInstr → List NatInstr
  | .setConst dst val =>
      [ .const rT0 val ] ++ emitStoreLocal rT0 dst
  | .copy dst src =>
      emitLoadLocal rT0 src ++ emitStoreLocal rT0 dst
  | .bin op dst l r =>
      emitLoadLocal rT0 l ++
      emitLoadLocal rT1 r ++
      emitBinOp op (p + 16) ++
      emitStoreLocal rT2 dst
  | .alloc dst lenS initS =>
      emitLoadLocal rT0 lenS ++
      emitLoadLocal rT1 initS ++
      emitStoreLane rNextBlk rHP 1 ++
      emitStoreLane rHP rT0 2 ++
      [ .bin .add rHP rHP rOne,
        .copy rT2 rZero,
        .branchEq rT2 rT0 (p + 43) (p + 33) ] ++
      emitStoreLane rHP rT1 2 ++
      [ .bin .add rHP rHP rOne,
        .bin .add rT2 rT2 rOne,
        .jump (p + 32) ] ++
      emitStoreLocal rNextBlk dst ++
      [ .bin .add rNextBlk rNextBlk rOne ]
  | .load dst blkS idxS =>
      emitLoadLocal rT0 blkS ++
      emitLoadLocal rT1 idxS ++
      emitLoadLane rT2 rT0 1 ++
      [ .bin .add rT2 rT2 rOne,
        .bin .add rT2 rT2 rT1 ] ++
      emitLoadLane rT3 rT2 2 ++
      emitStoreLocal rT3 dst
  | .store blkS idxS valS =>
      emitLoadLocal rT0 blkS ++
      emitLoadLocal rT1 idxS ++
      emitLoadLocal rT2 valS ++
      emitLoadLane rT3 rT0 1 ++
      [ .bin .add rT3 rT3 rOne,
        .bin .add rT3 rT3 rT1 ] ++
      emitStoreLane rT3 rT2 2
  | .lenOf dst blkS =>
      emitLoadLocal rT0 blkS ++
      emitLoadLane rT1 rT0 1 ++
      emitLoadLane rT2 rT1 2 ++
      emitStoreLocal rT2 dst
  | .branchNZ condS t f =>
      emitLoadLocal rT0 condS ++
      [ .branchEq rT0 rZero (blockPC bp f) (blockPC bp t) ]
  | .jump target =>
      [ .jump (blockPC bp target) ]
  | .callFrame argSrcs argDsts calleeFrame retSite calleePC =>
      emitStoreLane rSP rFP 0 ++
      [ .bin .add rT0 rSP rOne,
        .const rT1 retSite ] ++
      emitStoreLane rT0 rT1 0 ++
      [ .bin .add rT0 rT0 rOne,
        .copy rT1 rZero,
        .const rT2 calleeFrame,
        .copy rT3 rT0,
        .branchEq rT1 rT2 (p + 31) (p + 21) ] ++
      emitStoreLane rT3 rZero 0 ++
      [ .bin .add rT3 rT3 rOne,
        .bin .add rT1 rT1 rOne,
        .jump (p + 20) ] ++
      emitCopyArgs (List.zip argSrcs argDsts) ++
      [ .copy rFP rT0,
        .copy rSP rT3,
        .jump (blockPC bp calleePC) ]
  | .retFrame retSrcs =>
      [ .const rT0 retSrcs.length ] ++
      emitStoreLane rZero rT0 5 ++
      emitSaveRets 0 retSrcs ++
      [ .bin .sub rT0 rFP rOne ] ++
      emitLoadLane rRetSite rT0 0 ++
      [ .bin .sub rT0 rT0 rOne ] ++
      emitLoadLane rFP rT0 0 ++
      [ .const rT1 bp.initFrame,
        .bin .add rSP rFP rT1,
        .jump (retDispatchPC bp) ]
  | .recvRets dsts =>
      let donePC := p + 7 + 18 * dsts.length
      emitLoadLane rT2 rZero 5 ++
      emitRecvRetsAux donePC (p + 7) 0 dsts ++
      emitStoreLane rZero rZero 5
  | .enterArena =>
      emitStoreLane rMarkSP rNextBlk 4 ++
      [ .bin .add rMarkSP rMarkSP rOne ] ++
      emitStoreLane rMarkSP rHP 4 ++
      [ .bin .add rMarkSP rMarkSP rOne ]
  | .exitArena =>
      [ .bin .sub rMarkSP rMarkSP rOne ] ++
      emitLoadLane rHP rMarkSP 4 ++
      [ .bin .sub rMarkSP rMarkSP rOne ] ++
      emitLoadLane rNextBlk rMarkSP 4
  | .readIn dst =>
      [ .bin .add rT0 rInPtr rOne,
        .loadTape rT1 rT0 ] ++
      emitStoreLocal rT1 dst ++
      [ .const rT0 3,
        .bin .add rInPtr rInPtr rT0 ]
  | .writeOut src =>
      emitLoadLocal rT0 src ++
      emitStoreLane rOutCnt rT0 3 ++
      [ .bin .add rOutCnt rOutCnt rOne ]
  | .halt =>
      [ .jump (haltEpiloguePC bp) ]

/-- Lower a suffix of `bp.code` starting at `NatRAM` PC `p`. -/
def compileBodyAux (bp : BlockProg) (p : ℕ) : List BlockInstr → List NatInstr
  | [] => []
  | ins :: rest => lowerInstr bp p ins ++ compileBodyAux bp (p + lowerInstrLen ins) rest

/-- Static return-site dispatch chain starting at `retDispatchPC bp`. -/
def emitRetDispatchAux (bp : BlockProg) (basePC : ℕ) : ℕ → List ℕ → List NatInstr
  | _, [] => []
  | site, target :: rest =>
      [ .const rT0 site,
        .branchEq rRetSite rT0 (blockPC bp target) (basePC + 2 * site + 2) ] ++
      emitRetDispatchAux bp basePC (site + 1) rest

/-- Full static return-site dispatch chain for `bp.retTable`. -/
def emitRetDispatch (bp : BlockProg) : List NatInstr :=
  emitRetDispatchAux bp (retDispatchPC bp) 0 bp.retTable

/-- Halt epilogue: flush Lane 3 (`outBuf[0..rOutCnt-1]`) as `(1, v, 0)` triples onto the tape,
then halt. -/
def emitHaltEpilogue (bp : BlockProg) : List NatInstr :=
  let ep := haltEpiloguePC bp
  [ .copy rT0 rZero,
    .branchEq rT0 rOutCnt (ep + 17) (ep + 2) ] ++
  emitLoadLane rT1 rT0 3 ++
  [ .storeTape rInPtr rOne,
    .bin .add rInPtr rInPtr rOne,
    .storeTape rInPtr rT1,
    .bin .add rInPtr rInPtr rOne,
    .storeTape rInPtr rZero,
    .bin .add rInPtr rInPtr rOne,
    .bin .add rT0 rT0 rOne,
    .jump (ep + 1),
    .halt ]

/-- Pass 2 compiler: compiles a `BlockProg` into a flat `NatProg`. -/
def compileNat (bp : BlockProg) : NatProg :=
  emitPrologue bp.initFrame ++
  compileBodyAux bp 3 bp.code ++
  emitRetDispatch bp ++
  emitHaltEpilogue bp

/-! ## Static Resource & Step Bounds -/

/-- Maximum argument or return arity across all instructions in `bp.code`. -/
def maxCallRetArity (bp : BlockProg) : ℕ :=
  bp.code.foldl (fun acc ins => match ins with
    | .callFrame argSrcs argDsts _ _ _ => max acc (min argSrcs.length argDsts.length)
    | .retFrame retSrcs => max acc retSrcs.length
    | .recvRets dsts => max acc dsts.length
    | _ => acc) 0

/-- Static multiplicative step factor for `compileNat bp` (`≥ 50`). -/
def compileNatStepFactor (bp : BlockProg) : ℕ :=
  50 + 11 * bp.initFrame + 18 * maxCallRetArity bp + 2 * bp.retTable.length

/-- Static memory slope per `BlockRun` step for `compileNat bp`. -/
def compileNatMemSlope (bp : BlockProg) : ℕ :=
  6 * (bp.initFrame + 2)

/-- Static constant memory overhead for `compileNat bp`. -/
def compileNatMemConst (bp : BlockProg) : ℕ :=
  6 * (bp.initFrame + 2) + 6 * (maxCallRetArity bp + 1) + 6

/-- Static linear upper bound on `NatRAM` memory addresses accessed during a `k`-step `BlockRun`. -/
def compileNatMaxMem (bp : BlockProg) (k : ℕ) : ℕ :=
  compileNatMemSlope bp * k + compileNatMemConst bp

namespace Arena

/-! ## Length, Code-Embedding, and Operation-Support Lemmas -/

theorem foldl_max_arity_ge (f : BlockInstr → ℕ) (xs : List BlockInstr) (init : ℕ) :
    init ≤ xs.foldl (fun acc ins => max acc (f ins)) init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons a rest ih => exact le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_arity_mem (f : BlockInstr → ℕ) (xs : List BlockInstr) (init : ℕ)
    {a : BlockInstr} (ha : a ∈ xs) :
    f a ≤ xs.foldl (fun acc ins => max acc (f ins)) init := by
  induction xs generalizing init with
  | nil => cases ha
  | cons b rest ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_trans (Nat.le_max_right _ _) (foldl_max_arity_ge f rest _)
      · exact ih _ ha

def instrArity : BlockInstr → ℕ
  | .callFrame argSrcs argDsts _ _ _ => min argSrcs.length argDsts.length
  | .retFrame retSrcs => retSrcs.length
  | .recvRets dsts => dsts.length
  | _ => 0

theorem maxCallRetArity_eq (bp : BlockProg) :
    maxCallRetArity bp = bp.code.foldl (fun acc ins => max acc (instrArity ins)) 0 := by
  unfold maxCallRetArity
  suffices ∀ (xs : List BlockInstr) (init : ℕ),
      xs.foldl (fun acc ins => match ins with
        | .callFrame argSrcs argDsts _ _ _ => max acc (min argSrcs.length argDsts.length)
        | .retFrame retSrcs => max acc retSrcs.length
        | .recvRets dsts => max acc dsts.length
        | _ => acc) init =
      xs.foldl (fun acc ins => max acc (instrArity ins)) init from this bp.code 0
  intro xs init
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldl_cons]
      cases x <;> simp [instrArity, ih]

theorem arity_le_maxCallRetArity {bp : BlockProg} {ins : BlockInstr} (h : ins ∈ bp.code) :
    instrArity ins ≤ maxCallRetArity bp := by
  rw [maxCallRetArity_eq]
  exact foldl_max_arity_mem instrArity bp.code 0 h

theorem const_le_natProgMaxConst {prog : NatProg} {val : ℕ} {r : NReg}
    (h : NatInstr.const r val ∈ prog) :
    val ≤ natProgMaxConst prog := by
  unfold natProgMaxConst
  have hge : ∀ (xs : List NatInstr) (init : ℕ),
      init ≤ xs.foldl (fun acc ins => match ins with
        | .const _ v => max acc v | _ => acc) init := by
    intro xs init
    induction xs generalizing init with
    | nil => exact le_rfl
    | cons x rest ih =>
        simp only [List.foldl_cons]
        refine le_trans ?_ (ih _)
        cases x <;> simp
  have hmem : ∀ (xs : List NatInstr) (init : ℕ),
      NatInstr.const r val ∈ xs →
      val ≤ xs.foldl (fun acc ins => match ins with
        | .const _ v => max acc v | _ => acc) init := by
    intro xs init hx
    induction xs generalizing init with
    | nil => cases hx
    | cons x rest ih =>
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact le_trans (Nat.le_max_right _ _) (hge rest _)
        · exact ih _ hrest
  exact hmem prog 20 h

theorem twenty_le_natProgMaxConst (prog : NatProg) :
    20 ≤ natProgMaxConst prog := by
  unfold natProgMaxConst
  suffices ∀ (xs : List NatInstr) (init : ℕ),
      init ≤ xs.foldl (fun acc ins => match ins with | .const _ v => max acc v | _ => acc) init from
    this prog 20
  intro xs init
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x rest ih =>
      simp only [List.foldl_cons]
      refine le_trans ?_ (ih _)
      cases x <;> simp

theorem emitLaneAddr_length (dstR tmpR : NReg) (lane : ℕ) :
    (emitLaneAddr dstR tmpR lane).length = 5 := rfl

theorem emitLoadLocal_length (dstR : NReg) (slot : ℕ) :
    (emitLoadLocal dstR slot).length = 8 := rfl

theorem emitStoreLocal_length (srcR : NReg) (slot : ℕ) :
    (emitStoreLocal srcR slot).length = 8 := rfl

theorem emitLoadLane_length (dstR idxR : NReg) (lane : ℕ) :
    (emitLoadLane dstR idxR lane).length = 7 := rfl

theorem emitStoreLane_length (idxR srcR : NReg) (lane : ℕ) :
    (emitStoreLane idxR srcR lane).length = 7 := rfl

theorem emitBinOp_length (op : BinOp) (p : ℕ) :
    (emitBinOp op p).length = binOpLen op := by
  cases op <;> rfl

theorem emitCopyArgs_length (pairs : List (ℕ × ℕ)) :
    (emitCopyArgs pairs).length = 17 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨s, d⟩
      simp only [emitCopyArgs, List.length_append, emitLoadLocal_length, emitStoreLane_length,
        List.length_cons, List.length_nil, ih]
      omega

theorem emitSaveRets_length (i : ℕ) (srcs : List ℕ) :
    (emitSaveRets i srcs).length = 16 * srcs.length := by
  induction srcs generalizing i with
  | nil => rfl
  | cons s rest ih =>
      simp only [emitSaveRets, List.length_append, emitLoadLocal_length, emitStoreLane_length,
        List.length_cons, List.length_nil, ih]
      omega

theorem emitRecvRetsAux_length (donePC p i : ℕ) (dsts : List ℕ) :
    (emitRecvRetsAux donePC p i dsts).length = 18 * dsts.length := by
  induction dsts generalizing p i with
  | nil => rfl
  | cons d rest ih =>
      simp only [emitRecvRetsAux, List.length_append, emitLoadLane_length, emitStoreLocal_length,
        List.length_cons, List.length_nil, ih]
      omega

theorem lowerInstr_length (bp : BlockProg) (p : ℕ) (ins : BlockInstr) :
    (lowerInstr bp p ins).length = lowerInstrLen ins := by
  cases ins with
  | setConst _ _ => rfl
  | copy _ _ => rfl
  | bin op _ _ _ =>
      simp only [lowerInstr, lowerInstrLen, List.length_append, emitLoadLocal_length,
        emitBinOp_length, emitStoreLocal_length]
      omega
  | alloc _ _ _ => rfl
  | load _ _ _ => rfl
  | store _ _ _ => rfl
  | lenOf _ _ => rfl
  | branchNZ _ _ _ => rfl
  | jump _ => rfl
  | callFrame argSrcs argDsts _ _ _ =>
      simp only [lowerInstr, lowerInstrLen, List.length_append, emitStoreLane_length,
        emitCopyArgs_length, List.length_zip, List.length_cons, List.length_nil]
      omega
  | retFrame retSrcs =>
      simp only [lowerInstr, lowerInstrLen, List.length_append, emitStoreLane_length,
        emitSaveRets_length, emitLoadLane_length, List.length_cons, List.length_nil]
      omega
  | recvRets dsts =>
      simp only [lowerInstr, lowerInstrLen, List.length_append, emitLoadLane_length,
        emitRecvRetsAux_length, emitStoreLane_length]
      omega
  | enterArena => rfl
  | exitArena => rfl
  | readIn _ => rfl
  | writeOut _ => rfl
  | halt => rfl

theorem compileBodyAux_length (bp : BlockProg) (p : ℕ) (xs : List BlockInstr) :
    (compileBodyAux bp p xs).length = (xs.map lowerInstrLen).sum := by
  induction xs generalizing p with
  | nil => rfl
  | cons ins rest ih =>
      simp [compileBodyAux, lowerInstr_length, ih]

theorem emitRetDispatchAux_length (bp : BlockProg) (basePC site : ℕ) (rt : List ℕ) :
    (emitRetDispatchAux bp basePC site rt).length = 2 * rt.length := by
  induction rt generalizing site with
  | nil => rfl
  | cons t rest ih =>
      simp only [emitRetDispatchAux, List.length_append, List.length_cons, List.length_nil, ih]
      omega

theorem blockPC_succ (bp : BlockProg) {i : ℕ} (hi : i < bp.code.length) :
    blockPC bp (i + 1) = blockPC bp i + lowerInstrLen bp.code[i] := by
  simp only [blockPC, List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]
  omega

/-- `NatCodeAt prog pc seg` holds when `seg` appears verbatim in `prog` starting at `pc`. -/
def NatCodeAt (prog : NatProg) (pc : ℕ) (seg : List NatInstr) : Prop :=
  ∀ i (hi : i < seg.length), prog[pc + i]? = some seg[i]

theorem NatCodeAt.refl (seg : List NatInstr) : NatCodeAt seg 0 seg := by
  intro i hi; simp [hi]

theorem NatCodeAt.head {prog : NatProg} {pc : ℕ} {ins : NatInstr} {seg : List NatInstr}
    (h : NatCodeAt prog pc (ins :: seg)) :
    prog[pc]? = some ins := by
  have h0 := h 0 (by simp)
  simpa using h0

theorem NatCodeAt.tail {prog : NatProg} {pc : ℕ} {ins : NatInstr} {seg : List NatInstr}
    (h : NatCodeAt prog pc (ins :: seg)) :
    NatCodeAt prog (pc + 1) seg := by
  intro i hi
  have h' := h (i + 1) (by simp; omega)
  have hadd : pc + (i + 1) = pc + 1 + i := by omega
  simpa [hadd] using h'

theorem NatCodeAt.singleton {prog : NatProg} {pc : ℕ} {ins : NatInstr}
    (h : NatCodeAt prog pc [ins]) :
    prog[pc]? = some ins :=
  h.head

theorem NatCodeAt.append_left {prog : NatProg} {pc : ℕ} {seg₁ seg₂ : List NatInstr}
    (h : NatCodeAt prog pc (seg₁ ++ seg₂)) :
    NatCodeAt prog pc seg₁ := by
  intro i hi
  have hi' := h i (by simp; omega)
  rw [List.getElem_append_left hi] at hi'
  exact hi'

theorem NatCodeAt.append_right {prog : NatProg} {pc : ℕ} {seg₁ seg₂ : List NatInstr}
    (h : NatCodeAt prog pc (seg₁ ++ seg₂)) :
    NatCodeAt prog (pc + seg₁.length) seg₂ := by
  intro i hi
  have hi' := h (seg₁.length + i) (by simp; omega)
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at hi'
  have hsub : seg₁.length + i - seg₁.length = i := by omega
  have hadd : pc + (seg₁.length + i) = pc + seg₁.length + i := by omega
  simpa [hsub, hadd] using hi'

theorem NatCodeAt.const_lt {prog : NatProg} {pc : ℕ} {r : NReg} {val W' : ℕ}
    (h : prog[pc]? = some (.const r val))
    (hConst : natProgMaxConst prog < W') :
    val < W' := by
  have hmem : NatInstr.const r val ∈ prog := List.mem_of_getElem? h
  exact lt_of_le_of_lt (const_le_natProgMaxConst hmem) hConst

theorem compileNat_codeAt_prologue (bp : BlockProg) :
    NatCodeAt (compileNat bp) 0 (emitPrologue bp.initFrame) := by
  unfold compileNat
  exact ((NatCodeAt.refl _).append_left.append_left.append_left)

theorem compileNat_codeAt_body (bp : BlockProg) :
    NatCodeAt (compileNat bp) 3 (compileBodyAux bp 3 bp.code) := by
  unfold compileNat
  have h := (NatCodeAt.refl (emitPrologue bp.initFrame ++ compileBodyAux bp 3 bp.code ++
    emitRetDispatch bp ++ emitHaltEpilogue bp)).append_left.append_left.append_right
  simpa [emitPrologue] using h

theorem compileNat_codeAt_retDispatch (bp : BlockProg) :
    NatCodeAt (compileNat bp) (retDispatchPC bp) (emitRetDispatch bp) := by
  unfold compileNat
  have h := (NatCodeAt.refl (emitPrologue bp.initFrame ++ compileBodyAux bp 3 bp.code ++
    emitRetDispatch bp ++ emitHaltEpilogue bp)).append_left.append_right
  have hlen : (emitPrologue bp.initFrame ++ compileBodyAux bp 3 bp.code).length =
      retDispatchPC bp := by
    simp [emitPrologue, compileBodyAux_length, retDispatchPC, blockPC]; omega
  simpa [hlen] using h

theorem compileNat_codeAt_haltEpilogue (bp : BlockProg) :
    NatCodeAt (compileNat bp) (haltEpiloguePC bp) (emitHaltEpilogue bp) := by
  unfold compileNat
  have h := (NatCodeAt.refl (emitPrologue bp.initFrame ++ compileBodyAux bp 3 bp.code ++
    emitRetDispatch bp ++ emitHaltEpilogue bp)).append_right
  have hlen : 0 + (emitPrologue bp.initFrame ++ compileBodyAux bp 3 bp.code ++
      emitRetDispatch bp).length = haltEpiloguePC bp := by
    simp [emitPrologue, compileBodyAux_length, emitRetDispatch, emitRetDispatchAux_length,
      haltEpiloguePC, retDispatchPC, blockPC]; omega
  rw [hlen] at h
  exact h

theorem compileBodyAux_lookup {bp : BlockProg} {full : NatProg}
    (xs : List BlockInstr) (p : ℕ)
    (hcode : NatCodeAt full p (compileBodyAux bp p xs))
    {i : ℕ} (hi : i < xs.length) :
    let off := p + ((xs.take i).map lowerInstrLen).sum
    NatCodeAt full off (lowerInstr bp off xs[i]) := by
  induction xs generalizing p i with
  | nil => cases hi
  | cons ins rest ih =>
      cases i with
      | zero =>
          simpa [compileBodyAux] using hcode.append_left
      | succ k =>
          have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
          have hrest := hcode.append_right
          rw [lowerInstr_length] at hrest
          have hrec := ih (p + lowerInstrLen ins) hrest hk
          have hoff : p + lowerInstrLen ins + ((rest.take k).map lowerInstrLen).sum =
              p + (((ins :: rest).take (k + 1)).map lowerInstrLen).sum := by
            simp; omega
          dsimp only at hrec ⊢
          rw [← hoff]
          exact hrec

theorem compileNat_codeAt_instr (bp : BlockProg) {i : ℕ} (hi : i < bp.code.length) :
    NatCodeAt (compileNat bp) (blockPC bp i) (lowerInstr bp (blockPC bp i) bp.code[i]) := by
  simpa [blockPC] using compileBodyAux_lookup bp.code 3 (compileNat_codeAt_body bp) hi

theorem emitLaneAddr_supported {ops : List WordRAM.Operation}
    (hA : .add ∈ ops) (dstR tmpR : NReg) (lane : ℕ) :
    ∀ ins ∈ emitLaneAddr dstR tmpR lane, ins.supported ops := by
  intro ins hins
  simp only [emitLaneAddr, List.mem_cons, List.mem_nil_iff, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl <;>
    simp [NatInstr.supported, NatBinOp.toWordOp, hA]

theorem emitLoadLocal_supported {ops : List WordRAM.Operation}
    (hA : .add ∈ ops) (dstR : NReg) (slot : ℕ) :
    ∀ ins ∈ emitLoadLocal dstR slot, ins.supported ops := by
  intro ins hins
  simp only [emitLoadLocal, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hins
  rcases hins with ((rfl | rfl) | h) | rfl
  · trivial
  · exact hA
  · exact emitLaneAddr_supported hA _ _ _ ins h
  · trivial

theorem emitStoreLocal_supported {ops : List WordRAM.Operation}
    (hA : .add ∈ ops) (srcR : NReg) (slot : ℕ) :
    ∀ ins ∈ emitStoreLocal srcR slot, ins.supported ops := by
  intro ins hins
  simp only [emitStoreLocal, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hins
  rcases hins with ((rfl | rfl) | h) | rfl
  · trivial
  · exact hA
  · exact emitLaneAddr_supported hA _ _ _ ins h
  · trivial

theorem emitLoadLane_supported {ops : List WordRAM.Operation}
    (hA : .add ∈ ops) (dstR idxR : NReg) (lane : ℕ) :
    ∀ ins ∈ emitLoadLane dstR idxR lane, ins.supported ops := by
  intro ins hins
  simp only [emitLoadLane, List.mem_append, List.mem_singleton] at hins
  rcases hins with (rfl | h) | rfl
  · trivial
  · exact emitLaneAddr_supported hA _ _ _ ins h
  · trivial

theorem emitStoreLane_supported {ops : List WordRAM.Operation}
    (hA : .add ∈ ops) (idxR srcR : NReg) (lane : ℕ) :
    ∀ ins ∈ emitStoreLane idxR srcR lane, ins.supported ops := by
  intro ins hins
  simp only [emitStoreLane, List.mem_append, List.mem_singleton] at hins
  rcases hins with (rfl | h) | rfl
  · trivial
  · exact emitLaneAddr_supported hA _ _ _ ins h
  · trivial

theorem emitCopyArgs_supported {ops : List WordRAM.Operation}
    (hA : .add ∈ ops) (pairs : List (ℕ × ℕ)) :
    ∀ ins ∈ emitCopyArgs pairs, ins.supported ops := by
  induction pairs with
  | nil => intro _ h; cases h
  | cons p rest ih =>
      rcases p with ⟨s, d⟩
      intro ins hins
      simp only [emitCopyArgs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hins
      rcases hins with ((h | (rfl | rfl)) | h) | h
      · exact emitLoadLocal_supported hA _ _ ins h
      · trivial
      · exact hA
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact ih ins h

theorem emitSaveRets_supported {ops : List WordRAM.Operation}
    (hA : .add ∈ ops) (i : ℕ) (srcs : List ℕ) :
    ∀ ins ∈ emitSaveRets i srcs, ins.supported ops := by
  induction srcs generalizing i with
  | nil => intro _ h; cases h
  | cons s rest ih =>
      intro ins hins
      simp only [emitSaveRets, List.mem_append, List.mem_singleton] at hins
      rcases hins with ((h | rfl) | h) | h
      · exact emitLoadLocal_supported hA _ _ ins h
      · trivial
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact ih (i + 1) ins h

theorem emitRecvRetsAux_supported {ops : List WordRAM.Operation}
    (hA : .add ∈ ops) (donePC p i : ℕ) (dsts : List ℕ) :
    ∀ ins ∈ emitRecvRetsAux donePC p i dsts, ins.supported ops := by
  induction dsts generalizing p i with
  | nil => intro _ h; cases h
  | cons d rest ih =>
      intro ins hins
      simp only [emitRecvRetsAux, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hins
      rcases hins with (((rfl | rfl | rfl) | h) | h) | h
      · trivial
      · trivial
      · trivial
      · exact emitLoadLane_supported hA _ _ _ ins h
      · exact emitStoreLocal_supported hA _ _ ins h
      · exact ih (p + 18) (i + 1) ins h

theorem lowerInstr_supported {ops : List WordRAM.Operation}
    (hL : .less ∈ ops) (hA : .add ∈ ops) (hS : .sub ∈ ops)
    (bp : BlockProg) (p : ℕ) (bi : BlockInstr)
    (hMD : bi.usesMulDiv = false ∨ (.mul ∈ ops ∧ .div ∈ ops)) :
    ∀ ins ∈ lowerInstr bp p bi, ins.supported ops := by
  cases bi with
  | setConst dst val =>
      intro ins hins
      simp only [lowerInstr, List.mem_append, List.mem_singleton] at hins
      rcases hins with rfl | h
      · trivial
      · exact emitStoreLocal_supported hA _ _ ins h
  | copy dst src =>
      intro ins hins
      simp only [lowerInstr, List.mem_append] at hins
      rcases hins with h | h
      · exact emitLoadLocal_supported hA _ _ ins h
      · exact emitStoreLocal_supported hA _ _ ins h
  | bin op dst l r =>
      intro ins hins
      simp only [lowerInstr, List.mem_append] at hins
      rcases hins with ((h | h) | h) | h
      · exact emitLoadLocal_supported hA _ _ ins h
      · exact emitLoadLocal_supported hA _ _ ins h
      · cases op with
        | add => simp only [emitBinOp, List.mem_singleton] at h; subst h; exact hA
        | sub => simp only [emitBinOp, List.mem_singleton] at h; subst h; exact hS
        | less => simp only [emitBinOp, List.mem_singleton] at h; subst h; exact hL
        | mul =>
            simp only [emitBinOp, List.mem_singleton] at h; subst h
            rcases hMD with hfalse | hmd
            · simp [BlockInstr.usesMulDiv] at hfalse
            · exact hmd.1
        | div =>
            simp only [emitBinOp, List.mem_singleton] at h; subst h
            rcases hMD with hfalse | hmd
            · simp [BlockInstr.usesMulDiv] at hfalse
            · exact hmd.2
        | le =>
            simp only [emitBinOp, List.mem_cons, List.mem_nil_iff, or_false] at h
            rcases h with rfl | rfl
            · exact hL
            · exact hS
        | eq | ne =>
            simp only [emitBinOp, List.mem_cons, List.mem_nil_iff, or_false] at h
            rcases h with rfl | rfl | rfl | rfl <;> trivial
        | and | or =>
            simp only [emitBinOp, List.mem_cons, List.mem_nil_iff, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl <;> trivial
      · exact emitStoreLocal_supported hA _ _ ins h
  | alloc dst lenS initS =>
      intro ins hins
      simp only [lowerInstr, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hins
      rcases hins with (((((((h | h) | h) | h) | (rfl | rfl | rfl)) | h) |
        (rfl | rfl | rfl)) | h) | rfl
      · exact emitLoadLocal_supported hA _ _ ins h
      · exact emitLoadLocal_supported hA _ _ ins h
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact hA
      · trivial
      · trivial
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact hA
      · exact hA
      · trivial
      · exact emitStoreLocal_supported hA _ _ ins h
      · exact hA
  | load dst blkS idxS =>
      intro ins hins
      simp only [lowerInstr, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hins
      rcases hins with (((((h | h) | h) | (rfl | rfl)) | h) | h)
      · exact emitLoadLocal_supported hA _ _ ins h
      · exact emitLoadLocal_supported hA _ _ ins h
      · exact emitLoadLane_supported hA _ _ _ ins h
      · exact hA
      · exact hA
      · exact emitLoadLane_supported hA _ _ _ ins h
      · exact emitStoreLocal_supported hA _ _ ins h
  | store blkS idxS valS =>
      intro ins hins
      simp only [lowerInstr, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hins
      rcases hins with (((((h | h) | h) | h) | (rfl | rfl)) | h)
      · exact emitLoadLocal_supported hA _ _ ins h
      · exact emitLoadLocal_supported hA _ _ ins h
      · exact emitLoadLocal_supported hA _ _ ins h
      · exact emitLoadLane_supported hA _ _ _ ins h
      · exact hA
      · exact hA
      · exact emitStoreLane_supported hA _ _ _ ins h
  | lenOf dst blkS =>
      intro ins hins
      simp only [lowerInstr, List.mem_append] at hins
      rcases hins with ((h | h) | h) | h
      · exact emitLoadLocal_supported hA _ _ ins h
      · exact emitLoadLane_supported hA _ _ _ ins h
      · exact emitLoadLane_supported hA _ _ _ ins h
      · exact emitStoreLocal_supported hA _ _ ins h
  | branchNZ condS t f =>
      intro ins hins
      simp only [lowerInstr, List.mem_append, List.mem_singleton] at hins
      rcases hins with h | rfl
      · exact emitLoadLocal_supported hA _ _ ins h
      · trivial
  | jump target =>
      intro ins hins
      simp only [lowerInstr, List.mem_singleton] at hins
      subst hins; trivial
  | callFrame argSrcs argDsts calleeFrame retSite calleePC =>
      intro ins hins
      simp only [lowerInstr, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hins
      rcases hins with (((((((h | (rfl | rfl)) | h) |
        (rfl | rfl | rfl | rfl | rfl)) | h) | (rfl | rfl | rfl)) | h) | (rfl | rfl | rfl))
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact hA
      · trivial
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact hA
      · trivial
      · trivial
      · trivial
      · trivial
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact hA
      · exact hA
      · trivial
      · exact emitCopyArgs_supported hA _ ins h
      · trivial
      · trivial
      · trivial
  | retFrame retSrcs =>
      intro ins hins
      simp only [lowerInstr, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hins
      rcases hins with (((((((rfl | h) | h) | rfl) | h) | rfl) | h) | (rfl | rfl | rfl))
      · trivial
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact emitSaveRets_supported hA _ _ ins h
      · exact hS
      · exact emitLoadLane_supported hA _ _ _ ins h
      · exact hS
      · exact emitLoadLane_supported hA _ _ _ ins h
      · trivial
      · exact hA
      · trivial
  | recvRets dsts =>
      intro ins hins
      simp only [lowerInstr, List.mem_append] at hins
      rcases hins with (h | h) | h
      · exact emitLoadLane_supported hA _ _ _ ins h
      · exact emitRecvRetsAux_supported hA _ _ _ _ ins h
      · exact emitStoreLane_supported hA _ _ _ ins h
  | enterArena =>
      intro ins hins
      simp only [lowerInstr, List.mem_append, List.mem_singleton] at hins
      rcases hins with ((h | rfl) | h) | rfl
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact hA
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact hA
  | exitArena =>
      intro ins hins
      simp only [lowerInstr, List.mem_append, List.mem_singleton] at hins
      rcases hins with ((rfl | h) | rfl) | h
      · exact hS
      · exact emitLoadLane_supported hA _ _ _ ins h
      · exact hS
      · exact emitLoadLane_supported hA _ _ _ ins h
  | readIn dst =>
      intro ins hins
      simp only [lowerInstr, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hins
      rcases hins with ((rfl | rfl) | h) | (rfl | rfl)
      · exact hA
      · trivial
      · exact emitStoreLocal_supported hA _ _ ins h
      · trivial
      · exact hA
  | writeOut src =>
      intro ins hins
      simp only [lowerInstr, List.mem_append, List.mem_singleton] at hins
      rcases hins with (h | h) | rfl
      · exact emitLoadLocal_supported hA _ _ ins h
      · exact emitStoreLane_supported hA _ _ _ ins h
      · exact hA
  | halt =>
      intro ins hins
      simp only [lowerInstr, List.mem_singleton] at hins
      subst hins; trivial

theorem emitRetDispatchAux_supported {ops : List WordRAM.Operation}
    (bp : BlockProg) (basePC site : ℕ) (rt : List ℕ) :
    ∀ ins ∈ emitRetDispatchAux bp basePC site rt, ins.supported ops := by
  induction rt generalizing site with
  | nil => intro _ h; cases h
  | cons t rest ih =>
      intro ins hins
      simp only [emitRetDispatchAux, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hins
      rcases hins with (rfl | rfl) | h
      · trivial
      · trivial
      · exact ih (site + 1) ins h

end Arena

open Arena in
/-- Pass 2 only uses `.mul`/`.div` when `bp.usesMulDiv = true`. -/
theorem compileNat_supported (bp : BlockProg) (ops : List WordRAM.Operation)
    (hL : .less ∈ ops) (hA : .add ∈ ops) (hS : .sub ∈ ops)
    (hMD : bp.usesMulDiv = false ∨ (.mul ∈ ops ∧ .div ∈ ops)) :
    (compileNat bp).supported ops := by
  refine ⟨hL, hA, hS, ?_⟩
  have hBody : ∀ (xs : List BlockInstr) (p : ℕ),
      (∀ bi ∈ xs, bi.usesMulDiv = false ∨ (.mul ∈ ops ∧ .div ∈ ops)) →
      ∀ ins ∈ compileBodyAux bp p xs, ins.supported ops := by
    intro xs p hxs
    induction xs generalizing p with
    | nil => intro _ h; cases h
    | cons bi rest ih =>
        intro ins hins
        simp only [compileBodyAux, List.mem_append] at hins
        rcases hins with h | h
        · exact lowerInstr_supported hL hA hS bp p bi (hxs bi List.mem_cons_self) ins h
        · exact ih (p + lowerInstrLen bi)
            (fun b hb => hxs b (List.mem_cons_of_mem _ hb)) ins h
  intro ins hins
  simp only [compileNat, List.mem_append] at hins
  rcases hins with ((h | h) | h) | h
  · simp only [emitPrologue, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl <;> trivial
  · refine hBody bp.code 3 ?_ ins h
    intro bi hbi
    rcases hMD with hfalse | hmd
    · left
      simp only [BlockProg.usesMulDiv, List.any_eq_false] at hfalse
      exact Bool.eq_false_iff.mpr (hfalse bi hbi)
    · exact Or.inr hmd
  · exact emitRetDispatchAux_supported bp _ _ _ ins h
  · simp only [emitHaltEpilogue, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with ((rfl | rfl) | h) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · trivial
    · trivial
    · exact emitLoadLane_supported hA _ _ _ ins h
    · trivial
    · exact hA
    · trivial
    · exact hA
    · trivial
    · exact hA
    · exact hA
    · trivial
    · trivial

namespace Arena

/-! ## Heap, List, and Lane-Address Helper Lemmas -/

theorem lane_addr_inj {a b l₁ l₂ : ℕ} (hl₁ : l₁ < 6) (hl₂ : l₂ < 6)
    (h : 6 * a + l₁ = 6 * b + l₂) : a = b ∧ l₁ = l₂ := by
  omega

theorem heapWords_ge_length (h : FullHeap) : h.length ≤ heapWords h := by
  induction h with
  | nil => simp [heapWords]
  | cons a rest ih =>
      simp only [List.length_cons, heapWords, List.map_cons, List.sum_cons] at ih ⊢
      omega

theorem heapWords_take_succ_le (h : FullHeap) {b : ℕ} (hb : b < h.length) :
    heapWords (h.take b) + h[b].size + 1 ≤ heapWords h := by
  have htake : h.take (b + 1) = h.take b ++ [h[b]] := List.take_succ_eq_append_getElem hb
  have h1 := heapWords_take_le h (b + 1)
  rw [htake, heapWords_append_singleton] at h1
  omega

theorem heapWords_take_set (h : FullHeap) {b : ℕ} (a : Array ℕ)
    (hb : b < h.length) (hsz : a.size = h[b].size) (m : ℕ) :
    heapWords ((h.set b a).take m) = heapWords (h.take m) := by
  induction h generalizing b m with
  | nil => cases hb
  | cons x rest ih =>
      cases m with
      | zero => simp [heapWords]
      | succ m' =>
          cases b with
          | zero =>
              simp only [List.set_cons_zero, List.take_succ_cons, heapWords, List.map_cons,
                List.sum_cons]
              simp only [List.getElem_cons_zero] at hsz
              rw [hsz]
          | succ b' =>
              simp only [List.set_cons_succ, List.take_succ_cons, heapWords, List.map_cons,
                List.sum_cons]
              have hlt : b' < rest.length := Nat.lt_of_succ_lt_succ hb
              have hrec := ih hlt (by simpa using hsz) m'
              simp only [heapWords] at hrec
              omega

theorem array_getD_replicate_zero (n x : ℕ) :
    (Array.replicate n 0).getD x 0 = 0 := by
  by_cases h : x < n <;> simp [Array.getD, h]

theorem array_getD_set_self_zero (a : Array ℕ) (i v : ℕ) (hi : i < a.size) :
    (a.set i v hi).getD i 0 = v := by
  simp [Array.getD, hi]

theorem array_getD_set_ne_zero (a : Array ℕ) {i j : ℕ} (v : ℕ)
    (hi : i < a.size) (hne : j ≠ i) :
    (a.set i v hi).getD j 0 = a.getD j 0 := by
  by_cases hj : j < a.size
  · simp [Array.getD, hj, Array.getElem_set_ne hi hj (Ne.symm hne)]
  · simp [Array.getD, hj]

end Arena

end Formalgo.Lib.IR
