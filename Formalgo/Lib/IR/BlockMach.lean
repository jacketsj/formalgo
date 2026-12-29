import Formalgo.Lib.IR.Semantics

/-!
# Stack-Frame Block Machine (`Formalgo/Lib/IR/BlockMach`)

LLM-generated; not checked by a human.

Intermediate CFG machine between structured `AlgoIR` (Pass 1) and flat-arena `NatRAM` (Pass 2):
- **Call stack** (`stack : List ℕ`) with explicit frame pointer `fp : ℕ` (locals live at `fp + x`)
  and static call-site return dispatch (`retDispatch`), supporting **arbitrary unbounded recursion**
  on Formalgo's finite-PC `ControlFlow`.
- **CompCert-style block heap** (`heap : List (Array ℕ)`), identical to `AlgoIR` (blocks are
  lowered to 4-stride flat memory in Pass 2).
- **Arena mark stack** (`marks : List ℕ`) for O(1) `withArena` bulk deallocation.
- **Abstract `inStream` / `outStream`** (lowered to upward tape + downward output buffer in Pass 2).
-/

namespace Formalgo.Lib.IR

/-- Flat instruction of the stack-frame block machine (`PC : ℕ`). -/
inductive BlockInstr where
  /-- `stack[fp + dst] := val` (requires `val < W`). -/
  | setConst (dst : ℕ) (val : ℕ)
  /-- `stack[fp + dst] := stack[fp + src]` -/
  | copy (dst src : ℕ)
  /-- `stack[fp + dst] := op stack[fp + l] stack[fp + r]` -/
  | bin (op : BinOp) (dst l r : ℕ)
  /-- Allocate a fresh block of size `stack[fp + lenS]` filled with `stack[fp + initS]`,
  storing the new `BlockId` in `stack[fp + dst]`. -/
  | alloc (dst lenS initS : ℕ)
  /-- `stack[fp + dst] := heap[stack[fp + blkS]][stack[fp + idxS]]` -/
  | load (dst blkS idxS : ℕ)
  /-- `heap[stack[fp + blkS]][stack[fp + idxS]] := stack[fp + valS]` -/
  | store (blkS idxS valS : ℕ)
  /-- `stack[fp + dst] := heap[stack[fp + blkS]].size` -/
  | lenOf (dst blkS : ℕ)
  /-- If `stack[fp + condS] ≠ 0` jump to `t` else `f`. -/
  | branchNZ (condS : ℕ) (t f : ℕ)
  /-- Unconditional jump to `target`. -/
  | jump (target : ℕ)
  /-- Push a new call frame of size `calleeFrame` initialized to `0`, copying `argSrcs` from
  the caller frame into `argDsts` of the callee frame, saving `(oldFP, retSite)` onto the
  call stack, and jumping to `calleePC`. -/
  | callFrame (argSrcs argDsts : List ℕ) (calleeFrame retSite calleePC : ℕ)
  /-- Pop the current call frame (returning values from `retSrcs` in the callee frame into a
  fixed return-value staging area, restoring `oldFP`, and jumping via `retTable[retSite]`). -/
  | retFrame (retSrcs : List ℕ)
  /-- Copy `k` staged return values into `dsts` of the caller frame. -/
  | recvRets (dsts : List ℕ)
  /-- Push current `heap.length` onto the arena mark stack. -/
  | enterArena
  /-- Pop arena mark `m` and truncate `heap := heap.take m`. -/
  | exitArena
  /-- Pop head of `inStream` into `stack[fp + dst]`. -/
  | readIn (dst : ℕ)
  /-- Append `stack[fp + src]` to `outStream`. -/
  | writeOut (src : ℕ)
  /-- Halt execution. -/
  | halt
  deriving DecidableEq, Repr

/-- A `BlockMach` program: instruction list, initial frame size, and static return-site PC table. -/
structure BlockProg where
  code : List BlockInstr
  initFrame : ℕ
  /-- `retTable[site]` is the continuation PC for call site `site`. -/
  retTable : List ℕ
  deriving DecidableEq, Repr

/-- Runtime state of `BlockMach`. -/
structure BlockState where
  pc : ℕ
  /-- Active call frames: top of list is the active frame (`Array ℕ` of locals),
  paired with the caller's return site ID (`none` for `main`). -/
  frames : List (Array ℕ × Option ℕ)
  /-- Staged return values between `retFrame` and `recvRets`. -/
  retVals : List ℕ
  /-- Arena mark stack (saved `heap.length` values). -/
  marks : List ℕ
  heap : FullHeap
  inStream : List ℕ
  outStream : List ℕ

/-- Read local `x` from the active frame (default `0`). -/
def BlockState.getLocal (st : BlockState) (x : ℕ) : ℕ :=
  match st.frames with
  | (fr, _) :: _ => fr.getD x 0
  | [] => 0

/-- Write `v` to local `x` in the active frame. -/
def BlockState.setLocal (st : BlockState) (x v : ℕ) : BlockState :=
  match st.frames with
  | (fr, rs) :: rest =>
      if h : x < fr.size then
        { st with frames := (fr.set x v h, rs) :: rest }
      else st
  | [] => st

/-- Write multiple `(dst, val)` pairs into the active frame. -/
def BlockState.setLocals (st : BlockState) : List ℕ → List ℕ → BlockState
  | [], _ => st
  | _, [] => st
  | x :: xs, v :: vs => (st.setLocal x v).setLocals xs vs

/-- Big-step operational semantics of `BlockMach` under ambient value cap `W`. -/
inductive BlockRun (prog : BlockProg) (W : ℕ) :
    BlockState → BlockState → ℕ → Prop where
  | halt (st : BlockState) :
      prog.code[st.pc]? = some .halt →
      BlockRun prog W st st 1
  | setConst {dst val st stf k} :
      prog.code[st.pc]? = some (.setConst dst val) →
      val < W →
      BlockRun prog W { (st.setLocal dst val) with pc := st.pc + 1 } stf k →
      BlockRun prog W st stf (k + 1)
  | copy {dst src st stf k} :
      prog.code[st.pc]? = some (.copy dst src) →
      BlockRun prog W { (st.setLocal dst (st.getLocal src)) with pc := st.pc + 1 } stf k →
      BlockRun prog W st stf (k + 1)
  | bin {op dst l r v st stf k} :
      prog.code[st.pc]? = some (.bin op dst l r) →
      evalBinOp W op (st.getLocal l) (st.getLocal r) = some v →
      BlockRun prog W { (st.setLocal dst v) with pc := st.pc + 1 } stf k →
      BlockRun prog W st stf (k + 1)
  | alloc {dst lenS initS st stf k} :
      prog.code[st.pc]? = some (.alloc dst lenS initS) →
      st.heap.length < W →
      BlockRun prog W
        { (st.setLocal dst st.heap.length) with
          pc := st.pc + 1
          heap := st.heap ++ [Array.replicate (st.getLocal lenS) (st.getLocal initS)] }
        stf k →
      BlockRun prog W st stf (k + st.getLocal lenS + 1)
  | load {dst blkS idxS a st stf k} :
      prog.code[st.pc]? = some (.load dst blkS idxS) →
      st.heap[st.getLocal blkS]? = some a →
      (hidx : st.getLocal idxS < a.size) →
      a[st.getLocal idxS] < W →
      BlockRun prog W { (st.setLocal dst a[st.getLocal idxS]) with pc := st.pc + 1 } stf k →
      BlockRun prog W st stf (k + 1)
  | store {blkS idxS valS a st stf k} :
      prog.code[st.pc]? = some (.store blkS idxS valS) →
      st.heap[st.getLocal blkS]? = some a →
      (hidx : st.getLocal idxS < a.size) →
      BlockRun prog W
        { st with
          pc := st.pc + 1
          heap := st.heap.set (st.getLocal blkS) (a.set (st.getLocal idxS) (st.getLocal valS)) }
        stf k →
      BlockRun prog W st stf (k + 1)
  | lenOf {dst blkS a st stf k} :
      prog.code[st.pc]? = some (.lenOf dst blkS) →
      st.heap[st.getLocal blkS]? = some a →
      a.size < W →
      BlockRun prog W { (st.setLocal dst a.size) with pc := st.pc + 1 } stf k →
      BlockRun prog W st stf (k + 1)
  | branchTrue {condS t f st stf k} :
      prog.code[st.pc]? = some (.branchNZ condS t f) →
      st.getLocal condS ≠ 0 →
      BlockRun prog W { st with pc := t } stf k →
      BlockRun prog W st stf (k + 1)
  | branchFalse {condS t f st stf k} :
      prog.code[st.pc]? = some (.branchNZ condS t f) →
      st.getLocal condS = 0 →
      BlockRun prog W { st with pc := f } stf k →
      BlockRun prog W st stf (k + 1)
  | jump {target st stf k} :
      prog.code[st.pc]? = some (.jump target) →
      BlockRun prog W { st with pc := target } stf k →
      BlockRun prog W st stf (k + 1)
  | callFrame {argSrcs argDsts calleeFrame retSite calleePC st stf k} :
      prog.code[st.pc]? = some (.callFrame argSrcs argDsts calleeFrame retSite calleePC) →
      BlockRun prog W
        { (({ st with
            frames := (Array.replicate calleeFrame 0, some retSite) :: st.frames }).setLocals
            argDsts (argSrcs.map st.getLocal)) with pc := calleePC }
        stf k →
      BlockRun prog W st stf (k + 1)
  | retFrame {retSrcs fr rs rest target st stf k} :
      prog.code[st.pc]? = some (.retFrame retSrcs) →
      st.frames = (fr, some rs) :: rest →
      prog.retTable[rs]? = some target →
      (∀ v ∈ retSrcs.map (fun x => fr.getD x 0), v < W) →
      BlockRun prog W
        { st with pc := target, frames := rest, retVals := retSrcs.map (fun x => fr.getD x 0) }
        stf k →
      BlockRun prog W st stf (k + 1)
  | recvRets {dsts st stf k} :
      prog.code[st.pc]? = some (.recvRets dsts) →
      BlockRun prog W { (st.setLocals dsts st.retVals) with pc := st.pc + 1, retVals := [] }
        stf k →
      BlockRun prog W st stf (k + 1)
  | enterArena {st stf k} :
      prog.code[st.pc]? = some .enterArena →
      BlockRun prog W { st with pc := st.pc + 1, marks := st.heap.length :: st.marks } stf k →
      BlockRun prog W st stf (k + 1)
  | exitArena {m rest st stf k} :
      prog.code[st.pc]? = some .exitArena →
      st.marks = m :: rest →
      BlockRun prog W
        { st with pc := st.pc + 1, marks := rest, heap := st.heap.take m } stf k →
      BlockRun prog W st stf (k + 1)
  | readIn {dst x rest st stf k} :
      prog.code[st.pc]? = some (.readIn dst) →
      st.inStream = x :: rest →
      x < W →
      BlockRun prog W { (st.setLocal dst x) with pc := st.pc + 1, inStream := rest } stf k →
      BlockRun prog W st stf (k + 1)
  | writeOut {src st stf k} :
      prog.code[st.pc]? = some (.writeOut src) →
      BlockRun prog W
        { st with pc := st.pc + 1, outStream := st.outStream ++ [st.getLocal src] } stf k →
      BlockRun prog W st stf (k + 1)

/-- Whether a `BlockInstr` uses `.mul` or `.div`. -/
def BlockInstr.usesMulDiv : BlockInstr → Bool
  | .bin .mul _ _ _ | .bin .div _ _ _ => true
  | _ => false

/-- Whether any instruction in `prog` uses `.mul` or `.div`. -/
def BlockProg.usesMulDiv (prog : BlockProg) : Bool :=
  prog.code.any BlockInstr.usesMulDiv

end Formalgo.Lib.IR
