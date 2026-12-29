import Formalgo.Core.TDWordRAM
import Formalgo.Lib.IR.CodeCompatBase

/-!
# Flat `ℕ`-RAM Target & Verified Lowering to `tdWordRAM` (`Formalgo/Lib/IR/NatRAM`)

LLM-generated; not checked by a human.

Pass 3 of the `AlgoIR` compiler: compiles a clean, `BitVec`-free `NatRAM` program (operating on
16 fast registers `reg : Fin 16 → ℕ`, an unbounded runtime memory `mem : ℕ → ℕ`, and the
input/output tape `tape : ℕ → ℕ`) into Formalgo's `tdWordRAM ops` for any `ops` containing
`[.less, .add, .sub]` (plus `.mul`/`.div` if used).

### Downward Runtime Memory Map (O(1) startup, zero tape/memory collision)
- Low physical cells `0..19` serve as fixed registers (`0..15` = user `NatRAM` registers,
  `16..19` = compiler scratch).
- A fixed O(1) prologue backs up initial tape cells `0..19` to downward cells `2^w - 1 - 0..19`,
  using the guaranteed `TDAlgorithm` header `(tape[0], tape[1], tape[2]) = (1, w, 0)`.
- `NatRAM.mem[a]` is stored at physical address `2^w - 1 - (20 + a)`.
- `NatRAM.tape[i]` is stored at `2^w - 1 - i` if `i < 20`, and at `i` if `i ≥ 20`.
- A fixed O(1) epilogue restores cells `0..19` from backup before halting.

Whenever `maxTape + maxMem + 32 < 2^w`, `W ≤ 2^w`, and `natProgWidth prog ≤ w`, `tdWordRAM`
simulates `NatRAM` with exact value fidelity, zero address collision, and `≤ 6 * k + 300` steps.
-/

namespace Formalgo.Lib.IR

/-- Binary operations supported by `NatRAM`. -/
inductive NatBinOp where
  | add | sub | mul | div | less
  deriving DecidableEq, Repr

/-- Map `NatBinOp` to `WordRAM.Operation`. -/
def NatBinOp.toWordOp : NatBinOp → WordRAM.Operation
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .less => .less

/-- Evaluate `NatBinOp` on naturals with value cap `W`. -/
def NatBinOp.eval (W : ℕ) (op : NatBinOp) (a b : ℕ) : Option ℕ :=
  match op with
  | .add => if a + b < W then some (a + b) else none
  | .sub => if b ≤ a ∧ a < W then some (a - b) else none
  | .mul => if a * b < W then some (a * b) else none
  | .div => if a < W then some (a / b) else none
  | .less => if 1 < W then some (if a < b then 1 else 0) else none

theorem NatBinOp.eval_lt {W : ℕ} {op : NatBinOp} {a b v : ℕ}
    (h : op.eval W a b = some v) : v < W := by
  cases op <;> simp only [NatBinOp.eval] at h
  · split_ifs at h with h1; injection h with h; omega
  · split_ifs at h with h1; injection h with h; omega
  · split_ifs at h with h1; injection h with h; omega
  · split_ifs at h with h1; injection h with h; subst h
    exact lt_of_le_of_lt (Nat.div_le_self _ _) h1
  · split_ifs at h with h1 <;> (injection h with h; omega)

/-- Register index in `NatRAM` (`0..15`). -/
abbrev NReg := Fin 16

/-- Flat `ℕ`-RAM instruction separating registers, runtime memory, and tape. -/
inductive NatInstr where
  | const (dst : NReg) (val : ℕ)
  | copy (dst src : NReg)
  | bin (op : NatBinOp) (dst l r : NReg)
  | loadMem (dst ptr : NReg)
  | storeMem (ptr src : NReg)
  | loadTape (dst ptr : NReg)
  | storeTape (ptr src : NReg)
  | branchEq (l r : NReg) (t f : ℕ)
  | jump (target : ℕ)
  | halt
  deriving DecidableEq, Repr

/-- A `NatRAM` program is a finite list of `NatInstr`s starting at PC `0`. -/
abbrev NatProg := List NatInstr

/-- Maximum literal constant embedded in a `NatProg`. -/
def natProgMaxConst (prog : NatProg) : ℕ :=
  prog.foldl (fun acc ins => match ins with
    | .const _ v => max acc v
    | _ => acc) 20

/-- Static minimum word width for compiling `prog` (at least `6` bits, strictly larger than
every embedded constant in `prog`). -/
def natProgWidth (prog : NatProg) : ℕ :=
  max 6 (Nat.log 2 (natProgMaxConst prog) + 2)

theorem natProgWidth_ge_six (prog : NatProg) : 6 ≤ natProgWidth prog :=
  le_max_left ..

private theorem foldl_max_ge (init : ℕ) (l : List NatInstr) :
    init ≤ l.foldl (fun acc ins => match ins with | .const _ v => max acc v | _ => acc) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      refine le_trans ?_ (ih _)
      cases x <;> simp

private theorem foldl_max_mem (init : ℕ) (l : List NatInstr) {dst val}
    (h : .const dst val ∈ l) :
    val ≤ l.foldl (fun acc ins => match ins with | .const _ v => max acc v | _ => acc) init := by
  induction l generalizing init with
  | nil => cases h
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact le_trans (le_max_right _ _) (foldl_max_ge _ xs)
      · exact ih _ hmem

theorem const_lt_two_pow_width {prog : NatProg} {dst val} (h : .const dst val ∈ prog) :
    val < 2 ^ natProgWidth prog := by
  have hle : val ≤ natProgMaxConst prog := foldl_max_mem 20 prog h
  have h1 : natProgMaxConst prog < 2 ^ (Nat.log 2 (natProgMaxConst prog) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have h2 : Nat.log 2 (natProgMaxConst prog) + 1 ≤ natProgWidth prog := by
    unfold natProgWidth; omega
  exact lt_of_le_of_lt hle (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) h2))

/-- Whether a `NatInstr` only uses operations present in `ops`. -/
def NatInstr.supported (ops : List WordRAM.Operation) : NatInstr → Prop
  | .bin op _ _ _ => op.toWordOp ∈ ops
  | _ => True

/-- Whether a `NatProg` is supported by `tdWordRAM ops`. -/
def NatProg.supported (ops : List WordRAM.Operation) (prog : NatProg) : Prop :=
  .less ∈ ops ∧ .add ∈ ops ∧ .sub ∈ ops ∧ ∀ ins ∈ prog, ins.supported ops

/-- Runtime state of `NatRAM`. -/
structure NatState where
  pc : ℕ
  reg : NReg → ℕ
  mem : ℕ → ℕ
  tape : ℕ → ℕ

/-- Bounded big-step run of `NatRAM` tracking bounds `(W, maxMem, maxTape)` and steps `k`. -/
inductive NatRun (prog : NatProg) (W maxMem maxTape : ℕ) :
    NatState → NatState → ℕ → Prop where
  | halt (st : NatState) :
      prog[st.pc]? = some .halt →
      NatRun prog W maxMem maxTape st st 1
  | const {dst val st stf k} :
      prog[st.pc]? = some (.const dst val) →
      val < W →
      NatRun prog W maxMem maxTape
        { st with pc := st.pc + 1, reg := Function.update st.reg dst val } stf k →
      NatRun prog W maxMem maxTape st stf (k + 1)
  | copy {dst src st stf k} :
      prog[st.pc]? = some (.copy dst src) →
      NatRun prog W maxMem maxTape
        { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.reg src) } stf k →
      NatRun prog W maxMem maxTape st stf (k + 1)
  | bin {op dst l r v st stf k} :
      prog[st.pc]? = some (.bin op dst l r) →
      op.eval W (st.reg l) (st.reg r) = some v →
      NatRun prog W maxMem maxTape
        { st with pc := st.pc + 1, reg := Function.update st.reg dst v } stf k →
      NatRun prog W maxMem maxTape st stf (k + 1)
  | loadMem {dst ptr st stf k} :
      prog[st.pc]? = some (.loadMem dst ptr) →
      st.reg ptr < maxMem →
      st.mem (st.reg ptr) < W →
      NatRun prog W maxMem maxTape
        { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.mem (st.reg ptr)) }
        stf k →
      NatRun prog W maxMem maxTape st stf (k + 1)
  | storeMem {ptr src st stf k} :
      prog[st.pc]? = some (.storeMem ptr src) →
      st.reg ptr < maxMem →
      NatRun prog W maxMem maxTape
        { st with pc := st.pc + 1, mem := Function.update st.mem (st.reg ptr) (st.reg src) }
        stf k →
      NatRun prog W maxMem maxTape st stf (k + 1)
  | loadTape {dst ptr st stf k} :
      prog[st.pc]? = some (.loadTape dst ptr) →
      st.reg ptr < maxTape →
      st.tape (st.reg ptr) < W →
      NatRun prog W maxMem maxTape
        { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.tape (st.reg ptr)) }
        stf k →
      NatRun prog W maxMem maxTape st stf (k + 1)
  | storeTape {ptr src st stf k} :
      prog[st.pc]? = some (.storeTape ptr src) →
      3 ≤ st.reg ptr →
      st.reg ptr < maxTape →
      NatRun prog W maxMem maxTape
        { st with pc := st.pc + 1, tape := Function.update st.tape (st.reg ptr) (st.reg src) }
        stf k →
      NatRun prog W maxMem maxTape st stf (k + 1)
  | branchTrue {l r t f st stf k} :
      prog[st.pc]? = some (.branchEq l r t f) →
      st.reg l = st.reg r →
      NatRun prog W maxMem maxTape { st with pc := t } stf k →
      NatRun prog W maxMem maxTape st stf (k + 1)
  | branchFalse {l r t f st stf k} :
      prog[st.pc]? = some (.branchEq l r t f) →
      st.reg l ≠ st.reg r →
      NatRun prog W maxMem maxTape { st with pc := f } stf k →
      NatRun prog W maxMem maxTape st stf (k + 1)
  | jump {target st stf k} :
      prog[st.pc]? = some (.jump target) →
      NatRun prog W maxMem maxTape { st with pc := target } stf k →
      NatRun prog W maxMem maxTape st stf (k + 1)

/-! ### Physical Word-RAM Compilation (`width := natProgWidth prog`) -/

section Compile

variable (ops : List WordRAM.Operation)

/-- Shorthand for a `w`-bit word-RAM instruction over `ops`. -/
abbrev WInstr (w : ℕ) :=
  RAM.Instruction (BitVec w) (BitVec w)
    (RAM.Arithmetic (BitVec w) {op // op ∈ ops})

/-- A single compiled transition entry at static width `w₀`. -/
structure WStep (w₀ : ℕ) where
  instr : WInstr ops w₀
  nextT : ℕ
  nextF : ℕ

/-- Non-branching `WStep` advancing unconditionally to `next`. -/
def mkStep {w₀ : ℕ} (ins : WInstr ops w₀) (next : ℕ) : WStep ops w₀ :=
  ⟨ins, next, next⟩

/-- Fixed O(1) prologue length. -/
def prologueLen : ℕ := 35
/-- Fixed slot stride per `NatInstr`. -/
def slotStride : ℕ := 8
/-- Fixed O(1) epilogue length. -/
def epilogueLen : ℕ := 25

/-- Physical PC corresponding to `NatRAM` PC `i`. -/
def slotPC (i : ℕ) : ℕ := prologueLen + slotStride * i
/-- Physical PC of the teardown epilogue for a program of length `n`. -/
def epiloguePC (n : ℕ) : ℕ := prologueLen + slotStride * n
/-- Total number of physical PCs in a compiled program of length `n`. -/
def totalPCs (n : ℕ) : ℕ := epiloguePC n + epilogueLen

/-- Build the 35-step startup prologue at width `w₀` (`6 ≤ w₀`). -/
def buildPrologue {w₀ : ℕ} (hLess : .less ∈ ops) (hAdd : .add ∈ ops) (hSub : .sub ∈ ops) :
    List (WStep ops w₀) :=
  let bv (n : ℕ) : BitVec w₀ := BitVec.ofNat w₀ n
  let sub (d l r : ℕ) : WInstr ops w₀ := .extension (.apply ⟨.sub, hSub⟩ (bv d) (bv l) (bv r))
  let add (d l r : ℕ) : WInstr ops w₀ := .extension (.apply ⟨.add, hAdd⟩ (bv d) (bv l) (bv r))
  let lt  (d l r : ℕ) : WInstr ops w₀ := .extension (.apply ⟨.less, hLess⟩ (bv d) (bv l) (bv r))
  let eq  (l r : ℕ)   : WInstr ops w₀ := .extension (.equal (bv l) (bv r))
  [ mkStep ops (sub 0 2 0) 1,
    mkStep ops (.const (bv 2) (bv 1)) 2,
    mkStep ops (sub 0 0 2) 3,
    mkStep ops (.store (bv 0) (bv 1)) 4,
    mkStep ops (sub 0 0 2) 5,
    mkStep ops (.const (bv 1) (bv 0)) 6,
    mkStep ops (.store (bv 0) (bv 1)) 7,
    mkStep ops (sub 0 0 2) 8,
    mkStep ops (.store (bv 0) (bv 3)) 9,
    mkStep ops (sub 0 0 2) 10,
    mkStep ops (.store (bv 0) (bv 4)) 11,
    mkStep ops (sub 1 0 2) 12,
    mkStep ops (.const (bv 0) (bv 5)) 13,
    mkStep ops (.const (bv 3) (bv 20)) 14,
    mkStep ops (.const (bv 4) (bv 1)) 15,
    mkStep ops (lt 2 0 3) 16,
    ⟨eq 2 4, 17, 21⟩,
    mkStep ops (.load (bv 2) (bv 0)) 18,
    mkStep ops (.store (bv 1) (bv 2)) 19,
    mkStep ops (add 0 0 4) 20,
    mkStep ops (sub 1 1 4) 15,
    mkStep ops (.copy (bv 17) (bv 1)) 22,
    mkStep ops (add 16 1 3) 23,
    mkStep ops (.store (bv 16) (bv 4)) 24,
    mkStep ops (.const (bv 18) (bv 0)) 25,
    mkStep ops (.const (bv 15) (bv 14)) 26,
    mkStep ops (.const (bv 14) (bv 1)) 27,
    mkStep ops (lt 19 18 15) 28,
    ⟨eq 19 14, 29, 32⟩,
    mkStep ops (.const (bv 19) (bv 0)) 30,
    mkStep ops (.store (bv 18) (bv 19)) 31,
    mkStep ops (add 18 18 14) 27,
    mkStep ops (.const (bv 14) (bv 0)) 33,
    mkStep ops (.const (bv 15) (bv 0)) 34,
    mkStep ops (.const (bv 19) (bv 0)) 35 ]

/-- Build the 25-step teardown epilogue starting at `ep := epiloguePC progLen`. -/
def buildEpilogue {w₀ : ℕ} (ep : ℕ) (hLess : .less ∈ ops) (hAdd : .add ∈ ops)
    (hSub : .sub ∈ ops) : List (WStep ops w₀) :=
  let bv (n : ℕ) : BitVec w₀ := BitVec.ofNat w₀ n
  let sub (d l r : ℕ) : WInstr ops w₀ := .extension (.apply ⟨.sub, hSub⟩ (bv d) (bv l) (bv r))
  let add (d l r : ℕ) : WInstr ops w₀ := .extension (.apply ⟨.add, hAdd⟩ (bv d) (bv l) (bv r))
  let lt  (d l r : ℕ) : WInstr ops w₀ := .extension (.apply ⟨.less, hLess⟩ (bv d) (bv l) (bv r))
  let eq  (l r : ℕ)   : WInstr ops w₀ := .extension (.equal (bv l) (bv r))
  [ mkStep ops (.const (bv 0) (bv 5)) (ep + 1),
    mkStep ops (.const (bv 1) (bv 5)) (ep + 2),
    mkStep ops (sub 1 16 1) (ep + 3),
    mkStep ops (.const (bv 3) (bv 20)) (ep + 4),
    mkStep ops (.const (bv 4) (bv 1)) (ep + 5),
    mkStep ops (lt 2 0 3) (ep + 6),
    ⟨eq 2 4, ep + 7, ep + 11⟩,
    mkStep ops (.load (bv 2) (bv 1)) (ep + 8),
    mkStep ops (.store (bv 0) (bv 2)) (ep + 9),
    mkStep ops (add 0 0 4) (ep + 10),
    mkStep ops (sub 1 1 4) (ep + 5),
    mkStep ops (.const (bv 0) (bv 0)) (ep + 12),
    mkStep ops (sub 0 0 4) (ep + 13),
    mkStep ops (.const (bv 2) (bv 4)) (ep + 14),
    mkStep ops (sub 1 0 2) (ep + 15),
    mkStep ops (.load (bv 4) (bv 1)) (ep + 16),
    mkStep ops (.const (bv 2) (bv 3)) (ep + 17),
    mkStep ops (sub 1 0 2) (ep + 18),
    mkStep ops (.load (bv 3) (bv 1)) (ep + 19),
    mkStep ops (.const (bv 2) (bv 1)) (ep + 20),
    mkStep ops (sub 1 0 2) (ep + 21),
    mkStep ops (.load (bv 1) (bv 1)) (ep + 22),
    mkStep ops (.const (bv 2) (bv 0)) (ep + 23),
    mkStep ops (.const (bv 0) (bv 1)) (ep + 24),
    mkStep ops .halt (ep + 24) ]

/-- Compile one `NatInstr` at index `i` into an 8-step block. -/
def compileInstr {w₀ : ℕ} (progLen i : ℕ) (hLess : .less ∈ ops) (hSub : .sub ∈ ops)
    (ins : NatInstr) (hsup : ins.supported ops) : List (WStep ops w₀) :=
  let bv (n : ℕ) : BitVec w₀ := BitVec.ofNat w₀ n
  let sub (d l r : ℕ) : WInstr ops w₀ := .extension (.apply ⟨.sub, hSub⟩ (bv d) (bv l) (bv r))
  let lt  (d l r : ℕ) : WInstr ops w₀ := .extension (.apply ⟨.less, hLess⟩ (bv d) (bv l) (bv r))
  let eq  (l r : ℕ)   : WInstr ops w₀ := .extension (.equal (bv l) (bv r))
  let pc := slotPC i
  let nxt := slotPC (i + 1)
  let ep := epiloguePC progLen
  let pad := mkStep ops .halt ep
  match ins, hsup with
  | .const dst val, _ =>
      [mkStep ops (.const (bv dst.val) (bv val)) nxt, pad, pad, pad, pad, pad, pad, pad]
  | .copy dst src, _ =>
      [mkStep ops (.copy (bv dst.val) (bv src.val)) nxt, pad, pad, pad, pad, pad, pad, pad]
  | .bin op dst l r, hop =>
      [mkStep ops (.extension (.apply ⟨op.toWordOp, hop⟩ (bv dst.val) (bv l.val) (bv r.val))) nxt,
       pad, pad, pad, pad, pad, pad, pad]
  | .loadMem dst ptr, _ =>
      [mkStep ops (sub 18 17 ptr.val) (pc + 1),
       mkStep ops (.load (bv dst.val) (bv 18)) nxt,
       pad, pad, pad, pad, pad, pad]
  | .storeMem ptr src, _ =>
      [mkStep ops (sub 18 17 ptr.val) (pc + 1),
       mkStep ops (.store (bv 18) (bv src.val)) nxt,
       pad, pad, pad, pad, pad, pad]
  | .loadTape dst ptr, _ =>
      [mkStep ops (.const (bv 19) (bv 20)) (pc + 1),
       mkStep ops (lt 18 ptr.val 19) (pc + 2),
       mkStep ops (.const (bv 19) (bv 0)) (pc + 3),
       ⟨eq 18 19, pc + 4, pc + 5⟩,
       mkStep ops (.load (bv dst.val) (bv ptr.val)) nxt,
       mkStep ops (sub 18 16 ptr.val) (pc + 6),
       mkStep ops (.load (bv dst.val) (bv 18)) nxt,
       pad]
  | .storeTape ptr src, _ =>
      [mkStep ops (.const (bv 19) (bv 20)) (pc + 1),
       mkStep ops (lt 18 ptr.val 19) (pc + 2),
       mkStep ops (.const (bv 19) (bv 0)) (pc + 3),
       ⟨eq 18 19, pc + 4, pc + 5⟩,
       mkStep ops (.store (bv ptr.val) (bv src.val)) nxt,
       mkStep ops (sub 18 16 ptr.val) (pc + 6),
       mkStep ops (.store (bv 18) (bv src.val)) nxt,
       pad]
  | .branchEq l r t f, _ =>
      [⟨eq l.val r.val, slotPC t, slotPC f⟩, pad, pad, pad, pad, pad, pad, pad]
  | .jump target, _ =>
      [⟨eq 0 0, slotPC target, slotPC target⟩, pad, pad, pad, pad, pad, pad, pad]
  | .halt, _ =>
      [⟨eq 0 0, ep, ep⟩, pad, pad, pad, pad, pad, pad, pad]

private theorem buildPrologue_length {w₀ : ℕ} (hL : .less ∈ ops) (hA : .add ∈ ops)
    (hS : .sub ∈ ops) : (buildPrologue ops (w₀ := w₀) hL hA hS).length = prologueLen := rfl

private theorem buildEpilogue_length {w₀ : ℕ} (ep : ℕ) (hL : .less ∈ ops) (hA : .add ∈ ops)
    (hS : .sub ∈ ops) : (buildEpilogue ops (w₀ := w₀) ep hL hA hS).length = epilogueLen := rfl

private theorem compileInstr_length {w₀ : ℕ} (progLen i : ℕ) (hL : .less ∈ ops) (hS : .sub ∈ ops)
    (ins : NatInstr) (hsup : ins.supported ops) :
    (compileInstr ops progLen i hL hS ins hsup : List (WStep ops w₀)).length = slotStride := by
  cases ins <;> rfl

/-- Compile a `NatProg` into a flat array of `WStep`s of length `totalPCs prog.length`. -/
def compileSteps (prog : NatProg) (hsup : prog.supported ops) :
    Array (WStep ops (natProgWidth prog)) :=
  let hLess := hsup.1; let hAdd := hsup.2.1; let hSub := hsup.2.2.1; let hAll := hsup.2.2.2
  let rec go : (i : ℕ) → (rest : List NatInstr) → (∀ ins ∈ rest, ins.supported ops) →
      List (WStep ops (natProgWidth prog))
    | _, [], _ => []
    | i, ins :: rest, h =>
        compileInstr ops prog.length i hLess hSub ins (h ins List.mem_cons_self) ++
          go (i + 1) rest (fun x hx => h x (List.mem_cons_of_mem ins hx))
  (buildPrologue ops hLess hAdd hSub ++
    go 0 prog hAll ++
    buildEpilogue ops (epiloguePC prog.length) hLess hAdd hSub).toArray

private theorem go_length (prog : NatProg) (hLess : .less ∈ ops) (hSub : .sub ∈ ops) :
    ∀ (i : ℕ) (rest : List NatInstr) (h : ∀ ins ∈ rest, ins.supported ops),
      (compileSteps.go ops prog hLess hSub i rest h).length = slotStride * rest.length
  | _, [], _ => by simp [compileSteps.go]
  | i, ins :: rest, h => by
      simp only [compileSteps.go, List.length_append,
        compileInstr_length ops prog.length i hLess hSub ins,
        go_length prog hLess hSub (i + 1) rest, List.length_cons]
      unfold slotStride; omega

theorem compileSteps_size (prog : NatProg) (hsup : prog.supported ops) :
    (compileSteps ops prog hsup).size = totalPCs prog.length := by
  unfold compileSteps totalPCs epiloguePC
  simp only [List.size_toArray, List.length_append, buildPrologue_length, go_length,
    buildEpilogue_length]

/-- Assemble the compiled `Formalgo.Program` on `Fin (totalPCs prog.length)`. -/
def compileProgram (prog : NatProg) (hsup : prog.supported ops) :
    Program (Fin (totalPCs prog.length)) (WInstr ops (natProgWidth prog)) Bool :=
  let steps := compileSteps ops prog hsup
  let hsz : steps.size = totalPCs prog.length := compileSteps_size ops prog hsup
  let clamp (n : ℕ) : Fin (totalPCs prog.length) :=
    if h : n < totalPCs prog.length then ⟨n, h⟩
    else ⟨0, by unfold totalPCs epiloguePC prologueLen; omega⟩
  { init := ⟨0, by unfold totalPCs epiloguePC prologueLen; omega⟩
    next := fun pc b =>
      let st := steps[pc.val]'(by omega)
      clamp (if b then st.nextT else st.nextF)
    instruction := fun pc => (steps[pc.val]'(by omega)).instr }

/-- Build a `Formalgo.TDAlgorithm` from `prog` and a chosen word-size `scale`. -/
def compileTDAlgorithm {Input Output : Type*} [Code Input ℕ] (prog : NatProg)
    (hsup : prog.supported ops) (scale : ℕ) :
    TDAlgorithm (fun w => WInstr ops w) (Fin (totalPCs prog.length)) Input Output where
  width := natProgWidth prog
  program := compileProgram ops prog hsup
  wordBits := fun input => scale * TDMachine.logInputSize input

/-! ### BitVec & Single-Step Execution Combinators -/

private theorem bv_setWidth'_ofNat {w₀ w n : ℕ} (hle : w₀ ≤ w) (hn : n < 2 ^ w₀) :
    (BitVec.ofNat w₀ n).setWidth' hle = BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq
  have hlt : n < 2 ^ w := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hlt]

private theorem small_lt_pow {w₀ : ℕ} (h6 : 6 ≤ w₀) {n : ℕ} (hn : n < 64) : n < 2 ^ w₀ :=
  lt_of_lt_of_le hn (by have := Nat.pow_le_pow_right (by decide : 0 < 2) h6; omega)

private theorem bv_sub_ofNat {w a b : ℕ} (hba : b ≤ a) (ha : a < 2 ^ w) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ w := lt_of_le_of_lt hba ha
  have hab : a - b < 2 ^ w := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]
  have : 2 ^ w - b + a = 2 ^ w + (a - b) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hab]

private theorem bv_zero_sub_one {w : ℕ} (hw : 1 ≤ w) :
    BitVec.ofNat w 0 - BitVec.ofNat w 1 = BitVec.ofNat w (2 ^ w - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ w := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 0 < 2 ^ w), Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt h1]
  simp [Nat.mod_eq_of_lt h1]

private theorem bv_add_ofNat {w a b : ℕ} (hab : a + b < 2 ^ w) :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ w := by omega
  have hb : b < 2 ^ w := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

private theorem bv_mul_ofNat {w a b : ℕ} (_hab : a * b < 2 ^ w) :
    BitVec.ofNat w a * BitVec.ofNat w b = BitVec.ofNat w (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem bv_div_ofNat {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    BitVec.ofNat w a / BitVec.ofNat w b = BitVec.ofNat w (a / b) := by
  apply BitVec.eq_of_toNat_eq
  have hdiv : a / b < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) ha
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hdiv]

private theorem bv_ofNat_inj {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

private theorem bv_ne_of_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hne : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b :=
  fun h => hne (bv_ofNat_inj ha hb h)

private theorem bv_lt_iff {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (BitVec.ofNat w a < BitVec.ofNat w b) ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem rd_wr_self {w a : ℕ} (t : Tape (BitVec w) (BitVec w)) (v : BitVec w) :
    (t.write (BitVec.ofNat w a) v).read (BitVec.ofNat w a) = v := by
  simp [Tape.write]

private theorem rd_wr_ne {w a b : ℕ} (t : Tape (BitVec w) (BitVec w)) (v : BitVec w)
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hne : b ≠ a) :
    (t.write (BitVec.ofNat w a) v).read (BitVec.ofNat w b) = t.read (BitVec.ofNat w b) := by
  simp [Tape.write, bv_ne_of_lt hb ha hne]

private theorem run_add {PC Instr Out Memory : Type*} [Fintype PC] [Fintype Out]
    (P : Program PC Instr Out) (sem : Semantics Instr Out Memory)
    (s0 s1 : Program.State PC Memory) (n m : ℕ)
    (h1 : P.run sem n s0 = .running s1) :
    P.run sem (n + m) s0 = P.run sem m s1 := by
  induction n generalizing s0 with
  | zero => simp only [Program.run, Status.running.injEq] at h1; subst h1; simp
  | succ k ih =>
      simp only [Nat.succ_add, Program.run] at h1 ⊢
      cases hs : P.step sem s0 with
      | halted f => rw [hs] at h1; cases h1
      | running next => rw [hs] at h1; exact ih next h1

private theorem run_step_cons {PC Instr Out Memory : Type*} [Fintype PC] [Fintype Out]
    (P : Program PC Instr Out) (sem : Semantics Instr Out Memory)
    (s0 s1 : Program.State PC Memory) (m : ℕ)
    (h1 : P.step sem s0 = .running s1) :
    P.run sem (m + 1) s0 = P.run sem m s1 := by
  simp [Program.run, h1]

/-! ### Clean 1-Step Execution Lemmas for Compiled `WStep`s -/

private theorem step_of_raw (prog : NatProg) (hsup : prog.supported ops)
    {w : ℕ} (hw : natProgWidth prog ≤ w)
    {idx : ℕ} (hidx : idx < totalPCs prog.length)
    (st : WStep ops (natProgWidth prog))
    (hget : (compileSteps ops prog hsup)[idx]'(by rw [compileSteps_size]; exact hidx) = st)
    (pt : Tape (BitVec w) (BitVec w)) :
    ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).step
      (wordRAM w ops).semantics ⟨⟨idx, hidx⟩, pt⟩ =
    match (wordRAM w ops).semantics.exec (WordRAM.liftInstruction hw st.instr) pt with
    | (none, pt') => .halted ⟨⟨idx, hidx⟩, pt'⟩
    | (some b, pt') => .running ⟨
        if h : (if b then st.nextT else st.nextF) < totalPCs prog.length
        then ⟨if b then st.nextT else st.nextF, h⟩
        else ⟨0, by unfold totalPCs epiloguePC prologueLen; omega⟩, pt'⟩ := by
  unfold Program.step Program.map compileProgram
  dsimp only
  rw [hget]
  cases (wordRAM w ops).semantics.exec (WordRAM.liftInstruction hw st.instr) pt with
  | mk o pt' => cases o <;> rfl

private theorem step_const (prog : NatProg) (hsup : prog.supported ops)
    {w : ℕ} (hw : natProgWidth prog ≤ w) {idx nxt d v : ℕ}
    (hidx : idx < totalPCs prog.length) (hnxt : nxt < totalPCs prog.length)
    (hd : d < 2 ^ natProgWidth prog) (hv : v < 2 ^ natProgWidth prog)
    (hget : (compileSteps ops prog hsup)[idx]'(by rw [compileSteps_size]; exact hidx) =
      mkStep ops (.const (BitVec.ofNat _ d) (BitVec.ofNat _ v)) nxt)
    (pt : Tape (BitVec w) (BitVec w)) :
    ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).step
      (wordRAM w ops).semantics ⟨⟨idx, hidx⟩, pt⟩ =
    .running ⟨⟨nxt, hnxt⟩, pt.write (BitVec.ofNat w d) (BitVec.ofNat w v)⟩ := by
  rw [step_of_raw ops prog hsup hw hidx _ hget]
  simp only [mkStep, WordRAM.liftInstruction, RAM.Instruction.map,
    bv_setWidth'_ofNat hw hd, bv_setWidth'_ofNat hw hv, RAM.semantics, wordRAM,
    ite_self, hnxt, ↓reduceDIte]

private theorem step_copy (prog : NatProg) (hsup : prog.supported ops)
    {w : ℕ} (hw : natProgWidth prog ≤ w) {idx nxt d s : ℕ}
    (hidx : idx < totalPCs prog.length) (hnxt : nxt < totalPCs prog.length)
    (hd : d < 2 ^ natProgWidth prog) (hs : s < 2 ^ natProgWidth prog)
    (hget : (compileSteps ops prog hsup)[idx]'(by rw [compileSteps_size]; exact hidx) =
      mkStep ops (.copy (BitVec.ofNat _ d) (BitVec.ofNat _ s)) nxt)
    (pt : Tape (BitVec w) (BitVec w)) :
    ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).step
      (wordRAM w ops).semantics ⟨⟨idx, hidx⟩, pt⟩ =
    .running ⟨⟨nxt, hnxt⟩, pt.write (BitVec.ofNat w d) (pt.read (BitVec.ofNat w s))⟩ := by
  rw [step_of_raw ops prog hsup hw hidx _ hget]
  simp only [mkStep, WordRAM.liftInstruction, RAM.Instruction.map,
    bv_setWidth'_ofNat hw hd, bv_setWidth'_ofNat hw hs, RAM.semantics, wordRAM,
    ite_self, hnxt, ↓reduceDIte]

private theorem step_load (prog : NatProg) (hsup : prog.supported ops)
    {w : ℕ} (hw : natProgWidth prog ≤ w) {idx nxt d p : ℕ}
    (hidx : idx < totalPCs prog.length) (hnxt : nxt < totalPCs prog.length)
    (hd : d < 2 ^ natProgWidth prog) (hp : p < 2 ^ natProgWidth prog)
    (hget : (compileSteps ops prog hsup)[idx]'(by rw [compileSteps_size]; exact hidx) =
      mkStep ops (.load (BitVec.ofNat _ d) (BitVec.ofNat _ p)) nxt)
    (pt : Tape (BitVec w) (BitVec w)) :
    ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).step
      (wordRAM w ops).semantics ⟨⟨idx, hidx⟩, pt⟩ =
    .running ⟨⟨nxt, hnxt⟩, pt.write (BitVec.ofNat w d) (pt.read (pt.read (BitVec.ofNat w p)))⟩ := by
  rw [step_of_raw ops prog hsup hw hidx _ hget]
  simp only [mkStep, WordRAM.liftInstruction, RAM.Instruction.map,
    bv_setWidth'_ofNat hw hd, bv_setWidth'_ofNat hw hp, RAM.semantics, wordRAM,
    ite_self, hnxt, ↓reduceDIte]

private theorem step_store (prog : NatProg) (hsup : prog.supported ops)
    {w : ℕ} (hw : natProgWidth prog ≤ w) {idx nxt p s : ℕ}
    (hidx : idx < totalPCs prog.length) (hnxt : nxt < totalPCs prog.length)
    (hp : p < 2 ^ natProgWidth prog) (hs : s < 2 ^ natProgWidth prog)
    (hget : (compileSteps ops prog hsup)[idx]'(by rw [compileSteps_size]; exact hidx) =
      mkStep ops (.store (BitVec.ofNat _ p) (BitVec.ofNat _ s)) nxt)
    (pt : Tape (BitVec w) (BitVec w)) :
    ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).step
      (wordRAM w ops).semantics ⟨⟨idx, hidx⟩, pt⟩ =
    .running ⟨⟨nxt, hnxt⟩, pt.write (pt.read (BitVec.ofNat w p)) (pt.read (BitVec.ofNat w s))⟩ := by
  rw [step_of_raw ops prog hsup hw hidx _ hget]
  simp only [mkStep, WordRAM.liftInstruction, RAM.Instruction.map,
    bv_setWidth'_ofNat hw hp, bv_setWidth'_ofNat hw hs, RAM.semantics, wordRAM,
    ite_self, hnxt, ↓reduceDIte]

private theorem step_apply (prog : NatProg) (hsup : prog.supported ops)
    {w : ℕ} (hw : natProgWidth prog ≤ w) {idx nxt d l r : ℕ} {op : {o // o ∈ ops}}
    (hidx : idx < totalPCs prog.length) (hnxt : nxt < totalPCs prog.length)
    (hd : d < 2 ^ natProgWidth prog) (hl : l < 2 ^ natProgWidth prog)
    (hr : r < 2 ^ natProgWidth prog)
    (hget : (compileSteps ops prog hsup)[idx]'(by rw [compileSteps_size]; exact hidx) =
      mkStep ops (.extension (.apply op (BitVec.ofNat _ d) (BitVec.ofNat _ l) (BitVec.ofNat _ r)))
        nxt)
    (pt : Tape (BitVec w) (BitVec w)) (val : BitVec w)
    (heval : ((wordRAM w ops).extension.exec
        (.apply op (BitVec.ofNat w d) (BitVec.ofNat w l) (BitVec.ofNat w r)) pt) =
      (some true, pt.write (BitVec.ofNat w d) val)) :
    ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).step
      (wordRAM w ops).semantics ⟨⟨idx, hidx⟩, pt⟩ =
    .running ⟨⟨nxt, hnxt⟩, pt.write (BitVec.ofNat w d) val⟩ := by
  rw [step_of_raw ops prog hsup hw hidx _ hget]
  simp only [mkStep, WordRAM.liftInstruction, RAM.Instruction.map, RAM.Arithmetic.map,
    bv_setWidth'_ofNat hw hd, bv_setWidth'_ofNat hw hl, bv_setWidth'_ofNat hw hr,
    RAM.semantics, heval, ite_self, hnxt, ↓reduceDIte]

private theorem step_equal (prog : NatProg) (hsup : prog.supported ops)
    {w : ℕ} (hw : natProgWidth prog ≤ w) {idx nt nf l r : ℕ}
    (hidx : idx < totalPCs prog.length)
    (hl : l < 2 ^ natProgWidth prog) (hr : r < 2 ^ natProgWidth prog)
    (hget : (compileSteps ops prog hsup)[idx]'(by rw [compileSteps_size]; exact hidx) =
      ⟨.extension (.equal (BitVec.ofNat _ l) (BitVec.ofNat _ r)), nt, nf⟩)
    (pt : Tape (BitVec w) (BitVec w)) (b : Bool)
    (hb : decide (pt.read (BitVec.ofNat w l) = pt.read (BitVec.ofNat w r)) = b)
    (hTarget : (if b then nt else nf) < totalPCs prog.length) :
    ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).step
      (wordRAM w ops).semantics ⟨⟨idx, hidx⟩, pt⟩ =
    .running ⟨⟨if b then nt else nf, hTarget⟩, pt⟩ := by
  rw [step_of_raw ops prog hsup hw hidx _ hget]
  simp only [WordRAM.liftInstruction, RAM.Instruction.map, RAM.Arithmetic.map,
    bv_setWidth'_ofNat hw hl, bv_setWidth'_ofNat hw hr,
    RAM.semantics, wordRAM, RAM.arithmetic, hb, hTarget, ↓reduceDIte]

private theorem step_halt (prog : NatProg) (hsup : prog.supported ops)
    {w : ℕ} (hw : natProgWidth prog ≤ w) {idx nxt : ℕ}
    (hidx : idx < totalPCs prog.length)
    (hget : (compileSteps ops prog hsup)[idx]'(by rw [compileSteps_size]; exact hidx) =
      mkStep ops .halt nxt)
    (pt : Tape (BitVec w) (BitVec w)) :
    ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).step
      (wordRAM w ops).semantics ⟨⟨idx, hidx⟩, pt⟩ =
    .halted ⟨⟨idx, hidx⟩, pt⟩ := by
  rw [step_of_raw ops prog hsup hw hidx _ hget]
  simp only [mkStep, WordRAM.liftInstruction, RAM.Instruction.map, RAM.semantics]

/-! ### Index Lookup Lemmas into `compileSteps` -/

private theorem go_getElem (prog : NatProg) (hLess : .less ∈ ops) (hSub : .sub ∈ ops) :
    ∀ (base : ℕ) (rest : List NatInstr) (h : ∀ ins ∈ rest, ins.supported ops)
      (i : ℕ) (hi : i < rest.length) (off : ℕ) (hoff : off < slotStride),
      (compileSteps.go ops prog hLess hSub base rest h)[slotStride * i + off]'(by
        rw [go_length]; unfold slotStride at *; omega) =
      (compileInstr ops prog.length (base + i) hLess hSub rest[i]
        (h _ (List.getElem_mem hi)))[off]'(by rw [compileInstr_length]; exact hoff)
  | _, [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | base, ins :: rest, h, 0, _, off, hoff => by
      simp only [compileSteps.go, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      rw [List.getElem_append_left (by rw [compileInstr_length]; exact hoff)]
      rfl
  | base, ins :: rest, h, i + 1, hi, off, hoff => by
      simp only [compileSteps.go]
      have hlen := compileInstr_length (w₀ := natProgWidth prog) ops prog.length base hLess hSub
        ins (h ins List.mem_cons_self)
      rw [List.getElem_append_right (by rw [hlen]; unfold slotStride at *; omega)]
      have hidx : slotStride * (i + 1) + off -
          (compileInstr ops prog.length base hLess hSub ins (h ins List.mem_cons_self) :
            List (WStep ops (natProgWidth prog))).length =
          slotStride * i + off := by rw [hlen]; unfold slotStride at *; omega
      simp only [hidx]
      have hrec := go_getElem prog hLess hSub (base + 1) rest
        (fun x hx => h x (List.mem_cons_of_mem ins hx)) i (Nat.lt_of_succ_lt_succ hi) off hoff
      have heq : base + 1 + i = base + (i + 1) := by omega
      simpa [heq] using hrec

private theorem get_pro (prog : NatProg) (hsup : prog.supported ops)
    (idx : ℕ) (hidx : idx < prologueLen) :
    (compileSteps ops prog hsup)[idx]'(by
      rw [compileSteps_size]; unfold totalPCs epiloguePC; omega) =
    (buildPrologue ops (w₀ := natProgWidth prog) hsup.1 hsup.2.1 hsup.2.2.1)[idx]'(by
      rw [buildPrologue_length]; exact hidx) := by
  unfold compileSteps
  simp only [List.getElem_toArray]
  rw [List.getElem_append_left (by rw [List.length_append, buildPrologue_length]; omega)]
  rw [List.getElem_append_left (by rw [buildPrologue_length]; exact hidx)]

private theorem get_epi (prog : NatProg) (hsup : prog.supported ops)
    (off : ℕ) (hoff : off < epilogueLen) :
    (compileSteps ops prog hsup)[epiloguePC prog.length + off]'(by
      rw [compileSteps_size]; unfold totalPCs; omega) =
    (buildEpilogue ops (w₀ := natProgWidth prog) (epiloguePC prog.length)
      hsup.1 hsup.2.1 hsup.2.2.1)[off]'(by rw [buildEpilogue_length]; exact hoff) := by
  unfold compileSteps
  simp only [List.getElem_toArray]
  have hlen1 : (buildPrologue ops (w₀ := natProgWidth prog) hsup.1 hsup.2.1 hsup.2.2.1 ++
      compileSteps.go ops prog hsup.1 hsup.2.2.1 0 prog hsup.2.2.2).length =
      epiloguePC prog.length := by
    rw [List.length_append, buildPrologue_length, go_length]; rfl
  rw [List.getElem_append_right (by omega)]
  simp only [hlen1, Nat.add_sub_cancel_left]

private theorem get_epi0 (prog : NatProg) (hsup : prog.supported ops) :
    (compileSteps ops prog hsup)[epiloguePC prog.length]'(by
      rw [compileSteps_size]; unfold totalPCs epilogueLen; omega) =
    (buildEpilogue ops (w₀ := natProgWidth prog) (epiloguePC prog.length)
      hsup.1 hsup.2.1 hsup.2.2.1)[0]'(by rw [buildEpilogue_length]; unfold epilogueLen; omega) := by
  simpa using get_epi ops prog hsup 0 (by unfold epilogueLen; omega)

private theorem get_ins (prog : NatProg) (hsup : prog.supported ops)
    {i : ℕ} (hi : i < prog.length) (off : ℕ) (hoff : off < slotStride) :
    (compileSteps ops prog hsup)[slotPC i + off]'(by
      rw [compileSteps_size]; unfold totalPCs epiloguePC slotPC slotStride at *; omega) =
    (compileInstr ops (w₀ := natProgWidth prog) prog.length i hsup.1 hsup.2.2.1 prog[i]
      (hsup.2.2.2 _ (List.getElem_mem hi)))[off]'(by rw [compileInstr_length]; exact hoff) := by
  unfold compileSteps
  simp only [List.getElem_toArray]
  have hpLen := buildPrologue_length ops (w₀ := natProgWidth prog) hsup.1 hsup.2.1 hsup.2.2.1
  have hgLen := go_length ops prog hsup.1 hsup.2.2.1 0 prog hsup.2.2.2
  rw [List.getElem_append_left (by
    rw [List.length_append, hpLen, hgLen]; unfold slotPC slotStride at *; omega)]
  rw [List.getElem_append_right (by rw [hpLen]; unfold slotPC; omega)]
  have hsub : slotPC i + off -
      (buildPrologue ops (w₀ := natProgWidth prog) hsup.1 hsup.2.1 hsup.2.2.1).length =
      slotStride * i + off := by rw [hpLen]; unfold slotPC; omega
  simp only [hsub]
  simpa using go_getElem ops prog hsup.1 hsup.2.2.1 0 prog hsup.2.2.2 i hi off hoff

private theorem get_ins0 (prog : NatProg) (hsup : prog.supported ops)
    {i : ℕ} (hi : i < prog.length) :
    (compileSteps ops prog hsup)[slotPC i]'(by
      rw [compileSteps_size]; unfold totalPCs epiloguePC slotPC slotStride; omega) =
    (compileInstr ops (w₀ := natProgWidth prog) prog.length i hsup.1 hsup.2.2.1 prog[i]
      (hsup.2.2.2 _ (List.getElem_mem hi)))[0]'(by
      rw [compileInstr_length]; unfold slotStride; omega) := by
  simpa using get_ins ops prog hsup hi 0 (by unfold slotStride; omega)

private theorem compileInstr_congr {w₀ : ℕ} (progLen i : ℕ) (hL : .less ∈ ops) (hS : .sub ∈ ops)
    {x y : NatInstr} (hxy : x = y) (hx : x.supported ops) (hy : y.supported ops) :
    (compileInstr ops (w₀ := w₀) progLen i hL hS x hx) =
    (compileInstr ops (w₀ := w₀) progLen i hL hS y hy) := by
  subst hxy; rfl

private theorem get_ins_eq (prog : NatProg) (hsup : prog.supported ops)
    {i : ℕ} (hi : i < prog.length) {ins : NatInstr} (hins : prog[i] = ins)
    (hsupI : ins.supported ops) (off : ℕ) (hoff : off < slotStride) :
    (compileSteps ops prog hsup)[slotPC i + off]'(by
      rw [compileSteps_size]; unfold totalPCs epiloguePC slotPC slotStride at *; omega) =
    (compileInstr ops (w₀ := natProgWidth prog) prog.length i hsup.1 hsup.2.2.1 ins hsupI)[off]'(by
      rw [compileInstr_length]; exact hoff) := by
  rw [get_ins ops prog hsup hi off hoff]
  have hc := compileInstr_congr ops (w₀ := natProgWidth prog) prog.length i hsup.1 hsup.2.2.1
    hins (hsup.2.2.2 _ (List.getElem_mem hi)) hsupI
  simp only [hc]

private theorem get_ins0_eq (prog : NatProg) (hsup : prog.supported ops)
    {i : ℕ} (hi : i < prog.length) {ins : NatInstr} (hins : prog[i] = ins)
    (hsupI : ins.supported ops) :
    (compileSteps ops prog hsup)[slotPC i]'(by
      rw [compileSteps_size]; unfold totalPCs epiloguePC slotPC slotStride; omega) =
    (compileInstr ops (w₀ := natProgWidth prog) prog.length i hsup.1 hsup.2.2.1 ins hsupI)[0]'(by
      rw [compileInstr_length]; unfold slotStride; omega) := by
  simpa using get_ins_eq ops prog hsup hi hins hsupI 0 (by unfold slotStride; omega)

/-! ### Simulation Invariant & Loops -/

/-- Simulation invariant between a `NatState` and a physical `w`-bit `wordRAM` tape. -/
structure SimInv (w W maxMem maxTape : ℕ) (mid : ℕ → BitVec w) (st : NatState)
    (pt : Tape (BitVec w) (BitVec w)) : Prop where
  hReg : ∀ r : NReg, pt.read (BitVec.ofNat w r.val) = BitVec.ofNat w (st.reg r)
  hRegLt : ∀ r : NReg, st.reg r < W
  hSysMax : pt.read (BitVec.ofNat w 16) = BitVec.ofNat w (2 ^ w - 1)
  hSysBase : pt.read (BitVec.ofNat w 17) = BitVec.ofNat w (2 ^ w - 21)
  hMem : ∀ a < maxMem, pt.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = BitVec.ofNat w (st.mem a)
  hTapeLo : ∀ i < 20, pt.read (BitVec.ofNat w (2 ^ w - 1 - i)) = BitVec.ofNat w (st.tape i)
  hTapeHi : ∀ i, 20 ≤ i → i < maxTape → pt.read (BitVec.ofNat w i) = BitVec.ofNat w (st.tape i)
  hMid : ∀ i, maxTape ≤ i → 20 ≤ i → i + 20 + maxMem < 2 ^ w - 1 →
    pt.read (BitVec.ofNat w i) = mid i
  hHdr : st.tape 0 = 1 ∧ st.tape 1 = w ∧ st.tape 2 = 0

/-- Helper: arithmetic evaluation lemmas for `add`, `sub`, `less`. -/
private theorem eval_add_step {w d l r a b : ℕ} (hAdd : .add ∈ ops)
    (pt : Tape (BitVec w) (BitVec w))
    (hl : pt.read (BitVec.ofNat w l) = BitVec.ofNat w a)
    (hr : pt.read (BitVec.ofNat w r) = BitVec.ofNat w b)
    (hab : a + b < 2 ^ w) :
    (wordRAM w ops).extension.exec
      (.apply ⟨.add, hAdd⟩ (BitVec.ofNat w d) (BitVec.ofNat w l) (BitVec.ofNat w r)) pt =
    (some true, pt.write (BitVec.ofNat w d) (BitVec.ofNat w (a + b))) := by
  simp only [wordRAM, RAM.arithmetic, hl, hr, bv_add_ofNat hab]

private theorem eval_sub_step {w d l r a b : ℕ} (hSub : .sub ∈ ops)
    (pt : Tape (BitVec w) (BitVec w))
    (hl : pt.read (BitVec.ofNat w l) = BitVec.ofNat w a)
    (hr : pt.read (BitVec.ofNat w r) = BitVec.ofNat w b)
    (hba : b ≤ a) (ha : a < 2 ^ w) :
    (wordRAM w ops).extension.exec
      (.apply ⟨.sub, hSub⟩ (BitVec.ofNat w d) (BitVec.ofNat w l) (BitVec.ofNat w r)) pt =
    (some true, pt.write (BitVec.ofNat w d) (BitVec.ofNat w (a - b))) := by
  simp only [wordRAM, RAM.arithmetic, hl, hr, bv_sub_ofNat hba ha]

private theorem eval_sub_zero_one_step {w d l r : ℕ} (hSub : .sub ∈ ops) (hw : 1 ≤ w)
    (pt : Tape (BitVec w) (BitVec w))
    (hl : pt.read (BitVec.ofNat w l) = BitVec.ofNat w 0)
    (hr : pt.read (BitVec.ofNat w r) = BitVec.ofNat w 1) :
    (wordRAM w ops).extension.exec
      (.apply ⟨.sub, hSub⟩ (BitVec.ofNat w d) (BitVec.ofNat w l) (BitVec.ofNat w r)) pt =
    (some true, pt.write (BitVec.ofNat w d) (BitVec.ofNat w (2 ^ w - 1))) := by
  simp only [wordRAM, RAM.arithmetic, hl, hr, bv_zero_sub_one hw]

private theorem eval_lt_step {w d l r a b : ℕ} (hLess : .less ∈ ops)
    (pt : Tape (BitVec w) (BitVec w))
    (hl : pt.read (BitVec.ofNat w l) = BitVec.ofNat w a)
    (hr : pt.read (BitVec.ofNat w r) = BitVec.ofNat w b)
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (wordRAM w ops).extension.exec
      (.apply ⟨.less, hLess⟩ (BitVec.ofNat w d) (BitVec.ofNat w l) (BitVec.ofNat w r)) pt =
    (some true, pt.write (BitVec.ofNat w d) (BitVec.ofNat w (if a < b then 1 else 0))) := by
  simp only [wordRAM, RAM.arithmetic, hl, hr]
  congr 2
  by_cases h : a < b
  · rw [if_pos h, if_pos ((bv_lt_iff ha hb).mpr h)]; rfl
  · rw [if_neg h, if_neg (mt (bv_lt_iff ha hb).mp h)]; rfl

private theorem prologue_backup_loop (prog : NatProg) (hsup : prog.supported ops)
    {w : ℕ} (hw : natProgWidth prog ≤ w) (hpow : 64 ≤ 2 ^ w)
    (orig : ℕ → BitVec w) :
    ∀ (rem k : ℕ), k + rem = 20 → 5 ≤ k →
      ∀ pt : Tape (BitVec w) (BitVec w),
        pt.read (BitVec.ofNat w 0) = BitVec.ofNat w k →
        pt.read (BitVec.ofNat w 1) = BitVec.ofNat w (2 ^ w - 1 - k) →
        pt.read (BitVec.ofNat w 3) = BitVec.ofNat w 20 →
        pt.read (BitVec.ofNat w 4) = BitVec.ofNat w 1 →
        (∀ j, k ≤ j → j < 20 → pt.read (BitVec.ofNat w j) = orig j) →
        (∀ j, 1 ≤ j → j < k → pt.read (BitVec.ofNat w (2 ^ w - 1 - j)) = orig j) →
        (∀ a, 20 ≤ a → a < 2 ^ w - 20 → pt.read (BitVec.ofNat w a) = orig a) →
        ∃ pt',
          ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
            (wordRAM w ops).semantics (6 * rem + 2)
            ⟨⟨15, by unfold totalPCs epiloguePC prologueLen; omega⟩, pt⟩ =
          .running ⟨⟨21, by unfold totalPCs epiloguePC prologueLen; omega⟩, pt'⟩ ∧
          pt'.read (BitVec.ofNat w 0) = BitVec.ofNat w 20 ∧
          pt'.read (BitVec.ofNat w 1) = BitVec.ofNat w (2 ^ w - 21) ∧
          pt'.read (BitVec.ofNat w 3) = BitVec.ofNat w 20 ∧
          pt'.read (BitVec.ofNat w 4) = BitVec.ofNat w 1 ∧
          (∀ j, 1 ≤ j → j < 20 → pt'.read (BitVec.ofNat w (2 ^ w - 1 - j)) = orig j) ∧
          (∀ a, 20 ≤ a → a < 2 ^ w - 20 → pt'.read (BitVec.ofNat w a) = orig a) := by
  have h6 : 6 ≤ natProgWidth prog := natProgWidth_ge_six prog
  have hltP : ∀ j < 22, j < totalPCs prog.length := fun j hj => by
    unfold totalPCs epiloguePC prologueLen; omega
  let P := (compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)
  let sem := (wordRAM w ops).semantics
  intro rem
  induction rem with
  | zero =>
      intro k hk _ pt h0 h1 h3 h4 _ hB hMid
      have hk20 : k = 20 := by omega
      subst hk20
      let pt1 := pt.write (BitVec.ofNat w 2) (BitVec.ofNat w 0)
      have hs15 : P.step sem ⟨⟨15, hltP 15 (by decide)⟩, pt⟩ =
          .running ⟨⟨16, hltP 16 (by decide)⟩, pt1⟩ :=
        step_apply ops prog hsup hw (hltP 15 (by decide)) (hltP 16 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 15 (by unfold prologueLen; omega)) pt _
          (by simpa using eval_lt_step ops hsup.1 pt h0 h3 (by omega) (by omega))
      have hs16 : P.step sem ⟨⟨16, hltP 16 (by decide)⟩, pt1⟩ =
          .running ⟨⟨21, hltP 21 (by decide)⟩, pt1⟩ :=
        step_equal ops prog hsup hw (hltP 16 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 16 (by unfold prologueLen; omega)) pt1 false
          (by rw [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by decide), h4]
              exact decide_eq_false (bv_ne_of_lt (by omega) (by omega) (by decide)))
          (hltP 21 (by decide))
      refine ⟨pt1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Nat.mul_zero, Nat.zero_add]
        rw [run_step_cons P sem _ _ 1 hs15, run_step_cons P sem _ _ 0 hs16]; rfl
      · rw [rd_wr_ne _ _ (by omega) (by omega) (by decide)]; exact h0
      · rw [rd_wr_ne _ _ (by omega) (by omega) (by decide)]; exact h1
      · rw [rd_wr_ne _ _ (by omega) (by omega) (by decide)]; exact h3
      · rw [rd_wr_ne _ _ (by omega) (by omega) (by decide)]; exact h4
      · intro j hj1 hj2; rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)]; exact hB j hj1 hj2
      · intro a ha1 ha2; rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)]; exact hMid a ha1 ha2
  | succ r ih =>
      intro k hk hk5 pt h0 h1 h3 h4 hHi hB hMid
      have hk20 : k < 20 := by omega
      let t1 := pt.write (BitVec.ofNat w 2) (BitVec.ofNat w 1)
      let t2 := t1.write (BitVec.ofNat w 2) (orig k)
      let t3 := t2.write (BitVec.ofNat w (2 ^ w - 1 - k)) (orig k)
      let t4 := t3.write (BitVec.ofNat w 0) (BitVec.ofNat w (k + 1))
      let t5 := t4.write (BitVec.ofNat w 1) (BitVec.ofNat w (2 ^ w - 1 - (k + 1)))
      have hs15 : P.step sem ⟨⟨15, hltP 15 (by decide)⟩, pt⟩ =
          .running ⟨⟨16, hltP 16 (by decide)⟩, t1⟩ :=
        step_apply ops prog hsup hw (hltP 15 (by decide)) (hltP 16 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 15 (by unfold prologueLen; omega)) pt _
          (by simpa [hk20] using eval_lt_step ops hsup.1 pt h0 h3 (by omega) (by omega))
      have hs16 : P.step sem ⟨⟨16, hltP 16 (by decide)⟩, t1⟩ =
          .running ⟨⟨17, hltP 17 (by decide)⟩, t1⟩ :=
        step_equal ops prog hsup hw (hltP 16 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 16 (by unfold prologueLen; omega)) t1 true
          (by rw [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by decide), h4]; simp)
          (hltP 17 (by decide))
      have hs17 : P.step sem ⟨⟨17, hltP 17 (by decide)⟩, t1⟩ =
          .running ⟨⟨18, hltP 18 (by decide)⟩, t2⟩ := by
        have h := step_load ops prog hsup hw (hltP 17 (by decide)) (hltP 18 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 17 (by unfold prologueLen; omega)) t1
        rwa [rd_wr_ne _ _ (by omega) (by omega) (by decide), h0,
          rd_wr_ne _ _ (by omega) (by omega) (by omega), hHi k le_rfl hk20] at h
      have hs18 : P.step sem ⟨⟨18, hltP 18 (by decide)⟩, t2⟩ =
          .running ⟨⟨19, hltP 19 (by decide)⟩, t3⟩ := by
        have h := step_store ops prog hsup hw (hltP 18 (by decide)) (hltP 19 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 18 (by unfold prologueLen; omega)) t2
        rwa [rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), h1, rd_wr_self] at h
      have ht3_0 : t3.read (BitVec.ofNat w 0) = BitVec.ofNat w k := by
        rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), h0]
      have ht3_4 : t3.read (BitVec.ofNat w 4) = BitVec.ofNat w 1 := by
        rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), h4]
      have hs19 : P.step sem ⟨⟨19, hltP 19 (by decide)⟩, t3⟩ =
          .running ⟨⟨20, hltP 20 (by decide)⟩, t4⟩ :=
        step_apply ops prog hsup hw (hltP 19 (by decide)) (hltP 20 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 19 (by unfold prologueLen; omega)) t3 _
          (eval_add_step ops hsup.2.1 t3 ht3_0 ht3_4 (by omega))
      have ht4_1 : t4.read (BitVec.ofNat w 1) = BitVec.ofNat w (2 ^ w - 1 - k) := by
        rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), h1]
      have ht4_4 : t4.read (BitVec.ofNat w 4) = BitVec.ofNat w 1 := by
        rw [rd_wr_ne _ _ (by omega) (by omega) (by decide)]; exact ht3_4
      have hs20 : P.step sem ⟨⟨20, hltP 20 (by decide)⟩, t4⟩ =
          .running ⟨⟨15, hltP 15 (by decide)⟩, t5⟩ :=
        step_apply ops prog hsup hw (hltP 20 (by decide)) (hltP 15 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 20 (by unfold prologueLen; omega)) t4 _
          (by rw [show 2 ^ w - 1 - (k + 1) = 2 ^ w - 1 - k - 1 by omega]
              exact eval_sub_step ops hsup.2.2.1 t4 ht4_1 ht4_4 (by omega) (by omega))
      have h6s : P.run sem 6 ⟨⟨15, hltP 15 (by decide)⟩, pt⟩ =
          .running ⟨⟨15, hltP 15 (by decide)⟩, t5⟩ := by
        rw [run_step_cons P sem _ _ 5 hs15, run_step_cons P sem _ _ 4 hs16,
          run_step_cons P sem _ _ 3 hs17, run_step_cons P sem _ _ 2 hs18,
          run_step_cons P sem _ _ 1 hs19, run_step_cons P sem _ _ 0 hs20]; rfl
      have hKeep : ∀ a, a < 2 ^ w → a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 2 ^ w - 1 - k →
          t5.read (BitVec.ofNat w a) = pt.read (BitVec.ofNat w a) := fun a ha h0' h1' h2' hk' => by
        simp only [t5, t4, t3, t2, t1]
        rw [rd_wr_ne _ _ (by omega) ha h1', rd_wr_ne _ _ (by omega) ha h0',
          rd_wr_ne _ _ (by omega) ha hk', rd_wr_ne _ _ (by omega) ha h2',
          rd_wr_ne _ _ (by omega) ha h2']
      obtain ⟨pt', hrun, hrest⟩ := ih (k + 1) (by omega) (by omega) t5
        (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self])
        (by rw [rd_wr_self])
        (by rw [hKeep 3 (by omega) (by decide) (by decide) (by decide) (by omega)]; exact h3)
        (by rw [hKeep 4 (by omega) (by decide) (by decide) (by decide) (by omega)]; exact h4)
        (fun j hj1 hj2 => by
          rw [hKeep j (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact hHi j (by omega) hj2)
        (fun j hj1 hj2 => by
          by_cases hjk : j = k
          · subst hjk
            rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
              rd_wr_ne _ _ (by omega) (by omega) (by omega), rd_wr_self]
          · rw [hKeep (2 ^ w - 1 - j) (by omega) (by omega) (by omega) (by omega) (by omega)]
            exact hB j hj1 (by omega))
        (fun a ha1 ha2 => by
          rw [hKeep a (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact hMid a ha1 ha2)
      refine ⟨pt', ?_, hrest⟩
      rw [show 6 * (r + 1) + 2 = 6 + (6 * r + 2) by omega, run_add P sem _ _ 6 _ h6s]
      exact hrun

private theorem prologue_zero_loop (prog : NatProg) (hsup : prog.supported ops)
    {w : ℕ} (hw : natProgWidth prog ≤ w) (hpow : 64 ≤ 2 ^ w) :
    ∀ (rem k : ℕ), k + rem = 14 →
      ∀ pt : Tape (BitVec w) (BitVec w),
        pt.read (BitVec.ofNat w 18) = BitVec.ofNat w k →
        pt.read (BitVec.ofNat w 15) = BitVec.ofNat w 14 →
        pt.read (BitVec.ofNat w 14) = BitVec.ofNat w 1 →
        (∀ j < k, pt.read (BitVec.ofNat w j) = BitVec.ofNat w 0) →
        ∃ pt',
          ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
            (wordRAM w ops).semantics (5 * rem + 2)
            ⟨⟨27, by unfold totalPCs epiloguePC prologueLen; omega⟩, pt⟩ =
          .running ⟨⟨32, by unfold totalPCs epiloguePC prologueLen; omega⟩, pt'⟩ ∧
          (∀ j < 14, pt'.read (BitVec.ofNat w j) = BitVec.ofNat w 0) ∧
          (∀ a, 16 ≤ a → a < 2 ^ w → a ≠ 18 → a ≠ 19 →
            pt'.read (BitVec.ofNat w a) = pt.read (BitVec.ofNat w a)) := by
  have h6 : 6 ≤ natProgWidth prog := natProgWidth_ge_six prog
  have hltP : ∀ j < 35, j < totalPCs prog.length := fun j hj => by
    unfold totalPCs epiloguePC prologueLen; omega
  let P := (compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)
  let sem := (wordRAM w ops).semantics
  intro rem
  induction rem with
  | zero =>
      intro k hk pt h18 h15 h14 hZ
      have hk14 : k = 14 := by omega
      subst hk14
      let t1 := pt.write (BitVec.ofNat w 19) (BitVec.ofNat w 0)
      have hs27 : P.step sem ⟨⟨27, hltP 27 (by decide)⟩, pt⟩ =
          .running ⟨⟨28, hltP 28 (by decide)⟩, t1⟩ :=
        step_apply ops prog hsup hw (hltP 27 (by decide)) (hltP 28 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 27 (by unfold prologueLen; omega)) pt _
          (by simpa using eval_lt_step ops hsup.1 pt h18 h15 (by omega) (by omega))
      have hs28 : P.step sem ⟨⟨28, hltP 28 (by decide)⟩, t1⟩ =
          .running ⟨⟨32, hltP 32 (by decide)⟩, t1⟩ :=
        step_equal ops prog hsup hw (hltP 28 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 28 (by unfold prologueLen; omega)) t1 false
          (by rw [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by decide), h14]
              exact decide_eq_false (bv_ne_of_lt (by omega) (by omega) (by decide)))
          (hltP 32 (by decide))
      refine ⟨t1, ?_, fun j hj => ?_, fun a ha1 ha2 _ ha19 => ?_⟩
      · simp only [Nat.mul_zero, Nat.zero_add]
        rw [run_step_cons P sem _ _ 1 hs27, run_step_cons P sem _ _ 0 hs28]; rfl
      · rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)]; exact hZ j hj
      · rw [rd_wr_ne _ _ (by omega) ha2 ha19]
  | succ r ih =>
      intro k hk pt h18 h15 h14 hZ
      have hk14 : k < 14 := by omega
      let t1 := pt.write (BitVec.ofNat w 19) (BitVec.ofNat w 1)
      let t2 := t1.write (BitVec.ofNat w 19) (BitVec.ofNat w 0)
      let t3 := t2.write (BitVec.ofNat w k) (BitVec.ofNat w 0)
      let t4 := t3.write (BitVec.ofNat w 18) (BitVec.ofNat w (k + 1))
      have hs27 : P.step sem ⟨⟨27, hltP 27 (by decide)⟩, pt⟩ =
          .running ⟨⟨28, hltP 28 (by decide)⟩, t1⟩ :=
        step_apply ops prog hsup hw (hltP 27 (by decide)) (hltP 28 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 27 (by unfold prologueLen; omega)) pt _
          (by simpa [hk14] using eval_lt_step ops hsup.1 pt h18 h15 (by omega) (by omega))
      have hs28 : P.step sem ⟨⟨28, hltP 28 (by decide)⟩, t1⟩ =
          .running ⟨⟨29, hltP 29 (by decide)⟩, t1⟩ :=
        step_equal ops prog hsup hw (hltP 28 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 28 (by unfold prologueLen; omega)) t1 true
          (by rw [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by decide), h14]; simp)
          (hltP 29 (by decide))
      have hs29 : P.step sem ⟨⟨29, hltP 29 (by decide)⟩, t1⟩ =
          .running ⟨⟨30, hltP 30 (by decide)⟩, t2⟩ :=
        step_const ops prog hsup hw (hltP 29 (by decide)) (hltP 30 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 29 (by unfold prologueLen; omega)) t1
      have hs30 : P.step sem ⟨⟨30, hltP 30 (by decide)⟩, t2⟩ =
          .running ⟨⟨31, hltP 31 (by decide)⟩, t3⟩ := by
        have h := step_store ops prog hsup hw (hltP 30 (by decide)) (hltP 31 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 30 (by unfold prologueLen; omega)) t2
        rwa [rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), h18, rd_wr_self] at h
      have ht3_18 : t3.read (BitVec.ofNat w 18) = BitVec.ofNat w k := by
        rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), h18]
      have ht3_14 : t3.read (BitVec.ofNat w 14) = BitVec.ofNat w 1 := by
        rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), h14]
      have hs31 : P.step sem ⟨⟨31, hltP 31 (by decide)⟩, t3⟩ =
          .running ⟨⟨27, hltP 27 (by decide)⟩, t4⟩ :=
        step_apply ops prog hsup hw (hltP 31 (by decide)) (hltP 27 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_pro ops prog hsup 31 (by unfold prologueLen; omega)) t3 _
          (eval_add_step ops hsup.2.1 t3 ht3_18 ht3_14 (by omega))
      have h5s : P.run sem 5 ⟨⟨27, hltP 27 (by decide)⟩, pt⟩ =
          .running ⟨⟨27, hltP 27 (by decide)⟩, t4⟩ := by
        rw [run_step_cons P sem _ _ 4 hs27, run_step_cons P sem _ _ 3 hs28,
          run_step_cons P sem _ _ 2 hs29, run_step_cons P sem _ _ 1 hs30,
          run_step_cons P sem _ _ 0 hs31]; rfl
      have hKeep : ∀ a, a < 2 ^ w → a ≠ 18 → a ≠ 19 → a ≠ k →
          t4.read (BitVec.ofNat w a) = pt.read (BitVec.ofNat w a) := fun a ha h18' h19' hk' => by
        simp only [t4, t3, t2, t1]
        rw [rd_wr_ne _ _ (by omega) ha h18', rd_wr_ne _ _ (by omega) ha hk',
          rd_wr_ne _ _ (by omega) ha h19', rd_wr_ne _ _ (by omega) ha h19']
      obtain ⟨pt', hrun, hZ', hKeep'⟩ := ih (k + 1) (by omega) t4
        (by rw [rd_wr_self])
        (by rw [hKeep 15 (by omega) (by decide) (by decide) (by omega)]; exact h15)
        (by rw [hKeep 14 (by omega) (by decide) (by decide) (by omega)]; exact h14)
        (fun j hj => by
          by_cases hjk : j = k
          · subst hjk; rw [rd_wr_ne _ _ (by omega) (by omega) (by omega), rd_wr_self]
          · rw [hKeep j (by omega) (by omega) (by omega) hjk]; exact hZ j (by omega))
      refine ⟨pt', ?_, hZ', fun a ha1 ha2 ha18 ha19 => ?_⟩
      · rw [show 5 * (r + 1) + 2 = 5 + (5 * r + 2) by omega, run_add P sem _ _ 5 _ h5s]
        exact hrun
      · rw [hKeep' a ha1 ha2 ha18 ha19, hKeep a ha2 ha18 ha19 (by omega)]

private theorem epilogue_restore_loop (prog : NatProg) (hsup : prog.supported ops)
    {w : ℕ} (hw : natProgWidth prog ≤ w) (hpow : 64 ≤ 2 ^ w)
    (finalT : ℕ → BitVec w) :
    ∀ (rem k : ℕ), k + rem = 20 → 5 ≤ k →
      ∀ pt : Tape (BitVec w) (BitVec w),
        pt.read (BitVec.ofNat w 0) = BitVec.ofNat w k →
        pt.read (BitVec.ofNat w 1) = BitVec.ofNat w (2 ^ w - 1 - k) →
        pt.read (BitVec.ofNat w 3) = BitVec.ofNat w 20 →
        pt.read (BitVec.ofNat w 4) = BitVec.ofNat w 1 →
        (∀ j, 1 ≤ j → j < 20 → pt.read (BitVec.ofNat w (2 ^ w - 1 - j)) = finalT j) →
        (∀ j, 5 ≤ j → j < k → pt.read (BitVec.ofNat w j) = finalT j) →
        (∀ a, 20 ≤ a → a < 2 ^ w - 20 → pt.read (BitVec.ofNat w a) = finalT a) →
        ∃ pt',
          ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
            (wordRAM w ops).semantics (6 * rem + 2)
            ⟨⟨epiloguePC prog.length + 5, by unfold totalPCs epilogueLen; omega⟩, pt⟩ =
          .running ⟨⟨epiloguePC prog.length + 11, by unfold totalPCs epilogueLen; omega⟩, pt'⟩ ∧
          pt'.read (BitVec.ofNat w 4) = BitVec.ofNat w 1 ∧
          (∀ j, 1 ≤ j → j < 5 → pt'.read (BitVec.ofNat w (2 ^ w - 1 - j)) = finalT j) ∧
          (∀ j, 5 ≤ j → j < 20 → pt'.read (BitVec.ofNat w j) = finalT j) ∧
          (∀ a, 20 ≤ a → a < 2 ^ w - 20 → pt'.read (BitVec.ofNat w a) = finalT a) := by
  have h6 : 6 ≤ natProgWidth prog := natProgWidth_ge_six prog
  let ep := epiloguePC prog.length
  have hltE : ∀ j < 25, ep + j < totalPCs prog.length := fun j hj => by
    unfold totalPCs epilogueLen ep; omega
  let P := (compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)
  let sem := (wordRAM w ops).semantics
  intro rem
  induction rem with
  | zero =>
      intro k hk _ pt h0 h1 h3 h4 hB hDone hMid
      have hk20 : k = 20 := by omega
      subst hk20
      let t1 := pt.write (BitVec.ofNat w 2) (BitVec.ofNat w 0)
      have hs5 : P.step sem ⟨⟨ep + 5, hltE 5 (by decide)⟩, pt⟩ =
          .running ⟨⟨ep + 6, hltE 6 (by decide)⟩, t1⟩ :=
        step_apply ops prog hsup hw (hltE 5 (by decide)) (hltE 6 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_epi ops prog hsup 5 (by unfold epilogueLen; omega)) pt _
          (by simpa using eval_lt_step ops hsup.1 pt h0 h3 (by omega) (by omega))
      have hs6 : P.step sem ⟨⟨ep + 6, hltE 6 (by decide)⟩, t1⟩ =
          .running ⟨⟨ep + 11, hltE 11 (by decide)⟩, t1⟩ :=
        step_equal ops prog hsup hw (hltE 6 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_epi ops prog hsup 6 (by unfold epilogueLen; omega)) t1 false
          (by rw [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by decide), h4]
              exact decide_eq_false (bv_ne_of_lt (by omega) (by omega) (by decide)))
          (hltE 11 (by decide))
      refine ⟨t1, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Nat.mul_zero, Nat.zero_add]
        rw [run_step_cons P sem _ _ 1 hs5, run_step_cons P sem _ _ 0 hs6]; rfl
      · rw [rd_wr_ne _ _ (by omega) (by omega) (by decide)]; exact h4
      · intro j hj1 hj2
        rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)]; exact hB j hj1 (by omega)
      · intro j hj1 hj2; rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)]; exact hDone j hj1 hj2
      · intro a ha1 ha2; rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)]; exact hMid a ha1 ha2
  | succ r ih =>
      intro k hk hk5 pt h0 h1 h3 h4 hB hDone hMid
      have hk20 : k < 20 := by omega
      let t1 := pt.write (BitVec.ofNat w 2) (BitVec.ofNat w 1)
      let t2 := t1.write (BitVec.ofNat w 2) (finalT k)
      let t3 := t2.write (BitVec.ofNat w k) (finalT k)
      let t4 := t3.write (BitVec.ofNat w 0) (BitVec.ofNat w (k + 1))
      let t5 := t4.write (BitVec.ofNat w 1) (BitVec.ofNat w (2 ^ w - 1 - (k + 1)))
      have hs5 : P.step sem ⟨⟨ep + 5, hltE 5 (by decide)⟩, pt⟩ =
          .running ⟨⟨ep + 6, hltE 6 (by decide)⟩, t1⟩ :=
        step_apply ops prog hsup hw (hltE 5 (by decide)) (hltE 6 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_epi ops prog hsup 5 (by unfold epilogueLen; omega)) pt _
          (by simpa [hk20] using eval_lt_step ops hsup.1 pt h0 h3 (by omega) (by omega))
      have hs6 : P.step sem ⟨⟨ep + 6, hltE 6 (by decide)⟩, t1⟩ =
          .running ⟨⟨ep + 7, hltE 7 (by decide)⟩, t1⟩ :=
        step_equal ops prog hsup hw (hltE 6 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_epi ops prog hsup 6 (by unfold epilogueLen; omega)) t1 true
          (by rw [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by decide), h4]; simp)
          (hltE 7 (by decide))
      have hs7 : P.step sem ⟨⟨ep + 7, hltE 7 (by decide)⟩, t1⟩ =
          .running ⟨⟨ep + 8, hltE 8 (by decide)⟩, t2⟩ := by
        have h := step_load ops prog hsup hw (hltE 7 (by decide)) (hltE 8 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_epi ops prog hsup 7 (by unfold epilogueLen; omega)) t1
        rwa [rd_wr_ne _ _ (by omega) (by omega) (by decide), h1,
          rd_wr_ne _ _ (by omega) (by omega) (by omega), hB k (by omega) hk20] at h
      have hs8 : P.step sem ⟨⟨ep + 8, hltE 8 (by decide)⟩, t2⟩ =
          .running ⟨⟨ep + 9, hltE 9 (by decide)⟩, t3⟩ := by
        have h := step_store ops prog hsup hw (hltE 8 (by decide)) (hltE 9 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_epi ops prog hsup 8 (by unfold epilogueLen; omega)) t2
        rwa [rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), h0, rd_wr_self] at h
      have ht3_0 : t3.read (BitVec.ofNat w 0) = BitVec.ofNat w k := by
        rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), h0]
      have ht3_4 : t3.read (BitVec.ofNat w 4) = BitVec.ofNat w 1 := by
        rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), h4]
      have hs9 : P.step sem ⟨⟨ep + 9, hltE 9 (by decide)⟩, t3⟩ =
          .running ⟨⟨ep + 10, hltE 10 (by decide)⟩, t4⟩ :=
        step_apply ops prog hsup hw (hltE 9 (by decide)) (hltE 10 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_epi ops prog hsup 9 (by unfold epilogueLen; omega)) t3 _
          (eval_add_step ops hsup.2.1 t3 ht3_0 ht3_4 (by omega))
      have ht4_1 : t4.read (BitVec.ofNat w 1) = BitVec.ofNat w (2 ^ w - 1 - k) := by
        rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), h1]
      have ht4_4 : t4.read (BitVec.ofNat w 4) = BitVec.ofNat w 1 := by
        rw [rd_wr_ne _ _ (by omega) (by omega) (by decide)]; exact ht3_4
      have hs10 : P.step sem ⟨⟨ep + 10, hltE 10 (by decide)⟩, t4⟩ =
          .running ⟨⟨ep + 5, hltE 5 (by decide)⟩, t5⟩ :=
        step_apply ops prog hsup hw (hltE 10 (by decide)) (hltE 5 (by decide))
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (get_epi ops prog hsup 10 (by unfold epilogueLen; omega)) t4 _
          (by rw [show 2 ^ w - 1 - (k + 1) = 2 ^ w - 1 - k - 1 by omega]
              exact eval_sub_step ops hsup.2.2.1 t4 ht4_1 ht4_4 (by omega) (by omega))
      have h6s : P.run sem 6 ⟨⟨ep + 5, hltE 5 (by decide)⟩, pt⟩ =
          .running ⟨⟨ep + 5, hltE 5 (by decide)⟩, t5⟩ := by
        rw [run_step_cons P sem _ _ 5 hs5, run_step_cons P sem _ _ 4 hs6,
          run_step_cons P sem _ _ 3 hs7, run_step_cons P sem _ _ 2 hs8,
          run_step_cons P sem _ _ 1 hs9, run_step_cons P sem _ _ 0 hs10]; rfl
      have hKeep : ∀ a, a < 2 ^ w → a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ k →
          t5.read (BitVec.ofNat w a) = pt.read (BitVec.ofNat w a) := fun a ha h0' h1' h2' hk' => by
        simp only [t5, t4, t3, t2, t1]
        rw [rd_wr_ne _ _ (by omega) ha h1', rd_wr_ne _ _ (by omega) ha h0',
          rd_wr_ne _ _ (by omega) ha hk', rd_wr_ne _ _ (by omega) ha h2',
          rd_wr_ne _ _ (by omega) ha h2']
      obtain ⟨pt', hrun, hrest⟩ := ih (k + 1) (by omega) (by omega) t5
        (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self])
        (by rw [rd_wr_self])
        (by rw [hKeep 3 (by omega) (by decide) (by decide) (by decide) (by omega)]; exact h3)
        (by rw [hKeep 4 (by omega) (by decide) (by decide) (by decide) (by omega)]; exact h4)
        (fun j hj1 hj2 => by
          rw [hKeep (2 ^ w - 1 - j) (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact hB j hj1 hj2)
        (fun j hj1 hj2 => by
          by_cases hjk : j = k
          · subst hjk
            rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
              rd_wr_ne _ _ (by omega) (by omega) (by omega), rd_wr_self]
          · rw [hKeep j (by omega) (by omega) (by omega) (by omega) hjk]
            exact hDone j hj1 (by omega))
        (fun a ha1 ha2 => by
          rw [hKeep a (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact hMid a ha1 ha2)
      refine ⟨pt', ?_, hrest⟩
      rw [show 6 * (r + 1) + 2 = 6 + (6 * r + 2) by omega, run_add P sem _ _ 6 _ h6s]
      exact hrun

/-- Full prologue soundness (188 steps from PC `0` to `slotPC 0 = 35`). -/
private theorem prologue_sound (prog : NatProg) (hsup : prog.supported ops)
    {w W maxMem maxTape : ℕ} (hw : natProgWidth prog ≤ w)
    (hTape3 : 3 ≤ maxTape) (hBound : maxTape + maxMem + 64 < 2 ^ w) (hW : 1 ≤ W)
    (initTape initMem : ℕ → ℕ) (hHdr : initTape 0 = 1 ∧ initTape 1 = w ∧ initTape 2 = 0)
    (pt0 : Tape (BitVec w) (BitVec w))
    (hPtTape : ∀ i < maxTape, pt0.read (BitVec.ofNat w i) = BitVec.ofNat w (initTape i))
    (hPtLo : ∀ i, maxTape ≤ i → i < 20 → pt0.read (BitVec.ofNat w i) = 0)
    (hPtMem : ∀ a < maxMem,
      pt0.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = BitVec.ofNat w (initMem a)) :
    ∃ pt1,
      ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
        (wordRAM w ops).semantics 188
        ⟨⟨0, by unfold totalPCs epiloguePC prologueLen; omega⟩, pt0⟩ =
      .running
        ⟨⟨slotPC 0, by unfold totalPCs epiloguePC slotPC prologueLen epilogueLen; omega⟩, pt1⟩ ∧
      SimInv w W maxMem maxTape (fun i => pt0.read (BitVec.ofNat w i))
        ⟨0, fun _ => 0, initMem, fun i => if i < maxTape then initTape i else 0⟩ pt1 := by
  have h6 : 6 ≤ natProgWidth prog := natProgWidth_ge_six prog
  have hpow : 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans h6 hw)
  have hw1 : 1 ≤ w := by omega
  have hltP : ∀ j < 36, j < totalPCs prog.length := fun j hj => by
    unfold totalPCs epiloguePC prologueLen epilogueLen; omega
  let P := (compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)
  let sem := (wordRAM w ops).semantics
  let orig : ℕ → BitVec w := fun i => pt0.read (BitVec.ofNat w i)
  have horig0 : pt0.read (BitVec.ofNat w 0) = BitVec.ofNat w 1 := by
    rw [hPtTape 0 (by omega), hHdr.1]
  have horig2 : pt0.read (BitVec.ofNat w 2) = BitVec.ofNat w 0 := by
    rw [hPtTape 2 (by omega), hHdr.2.2]
  -- Phase 1: PC 0..14 (15 straight-line steps)
  let t1 := pt0.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 1))
  let t2 := t1.write (BitVec.ofNat w 2) (BitVec.ofNat w 1)
  let t3 := t2.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 2))
  let t4 := t3.write (BitVec.ofNat w (2 ^ w - 2)) (orig 1)
  let t5 := t4.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 3))
  let t6 := t5.write (BitVec.ofNat w 1) (BitVec.ofNat w 0)
  let t7 := t6.write (BitVec.ofNat w (2 ^ w - 3)) (BitVec.ofNat w 0)
  let t8 := t7.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 4))
  let t9 := t8.write (BitVec.ofNat w (2 ^ w - 4)) (orig 3)
  let t10 := t9.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 5))
  let t11 := t10.write (BitVec.ofNat w (2 ^ w - 5)) (orig 4)
  let t12 := t11.write (BitVec.ofNat w 1) (BitVec.ofNat w (2 ^ w - 6))
  let t13 := t12.write (BitVec.ofNat w 0) (BitVec.ofNat w 5)
  let t14 := t13.write (BitVec.ofNat w 3) (BitVec.ofNat w 20)
  let t15 := t14.write (BitVec.ofNat w 4) (BitVec.ofNat w 1)
  have hs0 : P.step sem ⟨⟨0, hltP 0 (by decide)⟩, pt0⟩ = .running ⟨⟨1, hltP 1 (by decide)⟩, t1⟩ :=
    step_apply ops prog hsup hw (hltP 0 (by decide)) (hltP 1 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 0 (by unfold prologueLen; omega)) pt0 _
      (eval_sub_zero_one_step ops hsup.2.2.1 hw1 pt0 horig2 horig0)
  have hs1 : P.step sem ⟨⟨1, hltP 1 (by decide)⟩, t1⟩ = .running ⟨⟨2, hltP 2 (by decide)⟩, t2⟩ :=
    step_const ops prog hsup hw (hltP 1 (by decide)) (hltP 2 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 1 (by unfold prologueLen; omega)) t1
  have hs2 : P.step sem ⟨⟨2, hltP 2 (by decide)⟩, t2⟩ = .running ⟨⟨3, hltP 3 (by decide)⟩, t3⟩ :=
    step_apply ops prog hsup hw (hltP 2 (by decide)) (hltP 3 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 2 (by unfold prologueLen; omega)) t2 _
      (by rw [show 2 ^ w - 2 = 2 ^ w - 1 - 1 by omega]
          exact eval_sub_step ops hsup.2.2.1 t2
            (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self])
            (by rw [rd_wr_self]) (by omega) (by omega))
  have hs3 : P.step sem ⟨⟨3, hltP 3 (by decide)⟩, t3⟩ = .running ⟨⟨4, hltP 4 (by decide)⟩, t4⟩ := by
    have h := step_store ops prog hsup hw (hltP 3 (by decide)) (hltP 4 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 3 (by unfold prologueLen; omega)) t3
    rwa [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide)] at h
  have hs4 : P.step sem ⟨⟨4, hltP 4 (by decide)⟩, t4⟩ = .running ⟨⟨5, hltP 5 (by decide)⟩, t5⟩ :=
    step_apply ops prog hsup hw (hltP 4 (by decide)) (hltP 5 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 4 (by unfold prologueLen; omega)) t4 _
      (by rw [show 2 ^ w - 3 = 2 ^ w - 2 - 1 by omega]
          exact eval_sub_step ops hsup.2.2.1 t4
            (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega), rd_wr_self])
            (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
                  rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self])
            (by omega) (by omega))
  have hs5 : P.step sem ⟨⟨5, hltP 5 (by decide)⟩, t5⟩ = .running ⟨⟨6, hltP 6 (by decide)⟩, t6⟩ :=
    step_const ops prog hsup hw (hltP 5 (by decide)) (hltP 6 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 5 (by unfold prologueLen; omega)) t5
  have hs6 : P.step sem ⟨⟨6, hltP 6 (by decide)⟩, t6⟩ = .running ⟨⟨7, hltP 7 (by decide)⟩, t7⟩ := by
    have h := step_store ops prog hsup hw (hltP 6 (by decide)) (hltP 7 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 6 (by unfold prologueLen; omega)) t6
    rwa [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self, rd_wr_self] at h
  have ht7_2 : t7.read (BitVec.ofNat w 2) = BitVec.ofNat w 1 := by
    rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by omega),
      rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self]
  have hs7 : P.step sem ⟨⟨7, hltP 7 (by decide)⟩, t7⟩ = .running ⟨⟨8, hltP 8 (by decide)⟩, t8⟩ :=
    step_apply ops prog hsup hw (hltP 7 (by decide)) (hltP 8 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 7 (by unfold prologueLen; omega)) t7 _
      (by rw [show 2 ^ w - 4 = 2 ^ w - 3 - 1 by omega]
          exact eval_sub_step ops hsup.2.2.1 t7
            (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
                  rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self])
            ht7_2 (by omega) (by omega))
  have hs8 : P.step sem ⟨⟨8, hltP 8 (by decide)⟩, t8⟩ = .running ⟨⟨9, hltP 9 (by decide)⟩, t9⟩ := by
    have h := step_store ops prog hsup hw (hltP 8 (by decide)) (hltP 9 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 8 (by unfold prologueLen; omega)) t8
    rwa [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by omega),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by omega),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide)] at h
  have ht9_2 : t9.read (BitVec.ofNat w 2) = BitVec.ofNat w 1 := by
    rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
      rd_wr_ne _ _ (by omega) (by omega) (by decide), ht7_2]
  have hs9 : P.step sem ⟨⟨9, hltP 9 (by decide)⟩, t9⟩ = .running ⟨⟨10, hltP 10 (by decide)⟩, t10⟩ :=
    step_apply ops prog hsup hw (hltP 9 (by decide)) (hltP 10 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 9 (by unfold prologueLen; omega)) t9 _
      (by rw [show 2 ^ w - 5 = 2 ^ w - 4 - 1 by omega]
          exact eval_sub_step ops hsup.2.2.1 t9
            (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega), rd_wr_self])
            ht9_2 (by omega) (by omega))
  have hs10 : P.step sem ⟨⟨10, hltP 10 (by decide)⟩, t10⟩ =
      .running ⟨⟨11, hltP 11 (by decide)⟩, t11⟩ := by
    have h := step_store ops prog hsup hw (hltP 10 (by decide)) (hltP 11 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 10 (by unfold prologueLen; omega)) t10
    rwa [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by omega),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by omega),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by omega),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide)] at h
  have hs11 : P.step sem ⟨⟨11, hltP 11 (by decide)⟩, t11⟩ =
      .running ⟨⟨12, hltP 12 (by decide)⟩, t12⟩ :=
    step_apply ops prog hsup hw (hltP 11 (by decide)) (hltP 12 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 11 (by unfold prologueLen; omega)) t11 _
      (by rw [show 2 ^ w - 6 = 2 ^ w - 5 - 1 by omega]
          exact eval_sub_step ops hsup.2.2.1 t11
            (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega), rd_wr_self])
            (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
                  rd_wr_ne _ _ (by omega) (by omega) (by decide), ht9_2])
            (by omega) (by omega))
  have hs12 : P.step sem ⟨⟨12, hltP 12 (by decide)⟩, t12⟩ =
      .running ⟨⟨13, hltP 13 (by decide)⟩, t13⟩ :=
    step_const ops prog hsup hw (hltP 12 (by decide)) (hltP 13 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 12 (by unfold prologueLen; omega)) t12
  have hs13 : P.step sem ⟨⟨13, hltP 13 (by decide)⟩, t13⟩ =
      .running ⟨⟨14, hltP 14 (by decide)⟩, t14⟩ :=
    step_const ops prog hsup hw (hltP 13 (by decide)) (hltP 14 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 13 (by unfold prologueLen; omega)) t13
  have hs14 : P.step sem ⟨⟨14, hltP 14 (by decide)⟩, t14⟩ =
      .running ⟨⟨15, hltP 15 (by decide)⟩, t15⟩ :=
    step_const ops prog hsup hw (hltP 14 (by decide)) (hltP 15 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 14 (by unfold prologueLen; omega)) t14
  have hp1 : P.run sem 15 ⟨⟨0, hltP 0 (by decide)⟩, pt0⟩ =
      .running ⟨⟨15, hltP 15 (by decide)⟩, t15⟩ := by
    rw [run_step_cons P sem _ _ 14 hs0, run_step_cons P sem _ _ 13 hs1,
      run_step_cons P sem _ _ 12 hs2, run_step_cons P sem _ _ 11 hs3,
      run_step_cons P sem _ _ 10 hs4, run_step_cons P sem _ _ 9 hs5,
      run_step_cons P sem _ _ 8 hs6, run_step_cons P sem _ _ 7 hs7,
      run_step_cons P sem _ _ 6 hs8, run_step_cons P sem _ _ 5 hs9,
      run_step_cons P sem _ _ 4 hs10, run_step_cons P sem _ _ 3 hs11,
      run_step_cons P sem _ _ 2 hs12, run_step_cons P sem _ _ 1 hs13,
      run_step_cons P sem _ _ 0 hs14]; rfl
  have ht15_mid : ∀ a, 5 ≤ a → a < 2 ^ w - 5 → t15.read (BitVec.ofNat w a) = orig a :=
    fun a h1 h2 => by
    simp only [t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1]
    repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
  -- Phase 2: Backup loop (92 steps: 15 -> 21)
  obtain ⟨pt21, hrun2, _, h21_1, h21_3, h21_4, h21_B, h21_Mid⟩ :=
    prologue_backup_loop ops prog hsup hw hpow orig 15 5 (by decide) (by decide) t15
      (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
            rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self])
      (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
            rd_wr_ne _ _ (by omega) (by omega) (by decide),
            rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self]; congr 1)
      (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self])
      (by rw [rd_wr_self])
      (fun j hj1 hj2 => ht15_mid j hj1 (by omega))
      (fun j hj1 hj2 => by
        have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases hc with rfl | rfl | rfl | rfl
        · rw [show 2 ^ w - 1 - 1 = 2 ^ w - 2 by omega]
          simp only [t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4]
          repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
          exact rd_wr_self ..
        · rw [show 2 ^ w - 1 - 2 = 2 ^ w - 3 by omega]
          simp only [t15, t14, t13, t12, t11, t10, t9, t8, t7, orig, horig2]
          repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
          exact rd_wr_self ..
        · rw [show 2 ^ w - 1 - 3 = 2 ^ w - 4 by omega]
          simp only [t15, t14, t13, t12, t11, t10, t9]
          repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
          exact rd_wr_self ..
        · rw [show 2 ^ w - 1 - 4 = 2 ^ w - 5 by omega]
          simp only [t15, t14, t13, t12, t11]
          repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
          exact rd_wr_self ..)
      (fun a ha1 ha2 => ht15_mid a (by omega) (by omega))
  -- Phase 3: PC 21..26 (6 steps -> 27)
  let u1 := pt21.write (BitVec.ofNat w 17) (BitVec.ofNat w (2 ^ w - 21))
  let u2 := u1.write (BitVec.ofNat w 16) (BitVec.ofNat w (2 ^ w - 1))
  let u3 := u2.write (BitVec.ofNat w (2 ^ w - 1)) (BitVec.ofNat w 1)
  let u4 := u3.write (BitVec.ofNat w 18) (BitVec.ofNat w 0)
  let u5 := u4.write (BitVec.ofNat w 15) (BitVec.ofNat w 14)
  let u6 := u5.write (BitVec.ofNat w 14) (BitVec.ofNat w 1)
  have hs21 : P.step sem ⟨⟨21, hltP 21 (by decide)⟩, pt21⟩ =
      .running ⟨⟨22, hltP 22 (by decide)⟩, u1⟩ := by
    have h := step_copy ops prog hsup hw (hltP 21 (by decide)) (hltP 22 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 21 (by unfold prologueLen; omega)) pt21
    rwa [h21_1] at h
  have hs22 : P.step sem ⟨⟨22, hltP 22 (by decide)⟩, u1⟩ =
      .running ⟨⟨23, hltP 23 (by decide)⟩, u2⟩ :=
    step_apply ops prog hsup hw (hltP 22 (by decide)) (hltP 23 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 22 (by unfold prologueLen; omega)) u1 _
      (by rw [show 2 ^ w - 1 = 2 ^ w - 21 + 20 by omega]
          exact eval_add_step ops hsup.2.1 u1
            (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), h21_1])
            (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), h21_3]) (by omega))
  have hs23 : P.step sem ⟨⟨23, hltP 23 (by decide)⟩, u2⟩ =
      .running ⟨⟨24, hltP 24 (by decide)⟩, u3⟩ := by
    have h := step_store ops prog hsup hw (hltP 23 (by decide)) (hltP 24 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 23 (by unfold prologueLen; omega)) u2
    rwa [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide), h21_4] at h
  have hs24 : P.step sem ⟨⟨24, hltP 24 (by decide)⟩, u3⟩ =
      .running ⟨⟨25, hltP 25 (by decide)⟩, u4⟩ :=
    step_const ops prog hsup hw (hltP 24 (by decide)) (hltP 25 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 24 (by unfold prologueLen; omega)) u3
  have hs25 : P.step sem ⟨⟨25, hltP 25 (by decide)⟩, u4⟩ =
      .running ⟨⟨26, hltP 26 (by decide)⟩, u5⟩ :=
    step_const ops prog hsup hw (hltP 25 (by decide)) (hltP 26 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 25 (by unfold prologueLen; omega)) u4
  have hs26 : P.step sem ⟨⟨26, hltP 26 (by decide)⟩, u5⟩ =
      .running ⟨⟨27, hltP 27 (by decide)⟩, u6⟩ :=
    step_const ops prog hsup hw (hltP 26 (by decide)) (hltP 27 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 26 (by unfold prologueLen; omega)) u5
  have hp3 : P.run sem 6 ⟨⟨21, hltP 21 (by decide)⟩, pt21⟩ =
      .running ⟨⟨27, hltP 27 (by decide)⟩, u6⟩ := by
    rw [run_step_cons P sem _ _ 5 hs21, run_step_cons P sem _ _ 4 hs22,
      run_step_cons P sem _ _ 3 hs23, run_step_cons P sem _ _ 2 hs24,
      run_step_cons P sem _ _ 1 hs25, run_step_cons P sem _ _ 0 hs26]; rfl
  -- Phase 4: Zeroing loop (72 steps: 27 -> 32)
  obtain ⟨pt32, hrun4, hZ32, hKeep32⟩ :=
    prologue_zero_loop ops prog hsup hw hpow 14 0 (by decide) u6
    (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
          rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self])
    (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self])
    (by rw [rd_wr_self])
    (fun j hj => by omega)
  -- Phase 5: PC 32..34 (3 steps -> slotPC 0 = 35)
  let v1 := pt32.write (BitVec.ofNat w 14) (BitVec.ofNat w 0)
  let v2 := v1.write (BitVec.ofNat w 15) (BitVec.ofNat w 0)
  let ptF := v2.write (BitVec.ofNat w 19) (BitVec.ofNat w 0)
  have hs32 : P.step sem ⟨⟨32, hltP 32 (by decide)⟩, pt32⟩ =
      .running ⟨⟨33, hltP 33 (by decide)⟩, v1⟩ :=
    step_const ops prog hsup hw (hltP 32 (by decide)) (hltP 33 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 32 (by unfold prologueLen; omega)) pt32
  have hs33 : P.step sem ⟨⟨33, hltP 33 (by decide)⟩, v1⟩ =
      .running ⟨⟨34, hltP 34 (by decide)⟩, v2⟩ :=
    step_const ops prog hsup hw (hltP 33 (by decide)) (hltP 34 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 33 (by unfold prologueLen; omega)) v1
  have hs34 : P.step sem ⟨⟨34, hltP 34 (by decide)⟩, v2⟩ =
      .running
        ⟨⟨slotPC 0, by unfold totalPCs epiloguePC slotPC prologueLen epilogueLen; omega⟩, ptF⟩ :=
    step_const ops prog hsup hw (hltP 34 (by decide))
      (by unfold totalPCs epiloguePC prologueLen epilogueLen; omega)
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_pro ops prog hsup 34 (by unfold prologueLen; omega)) v2
  have hp5 : P.run sem 3 ⟨⟨32, hltP 32 (by decide)⟩, pt32⟩ =
      .running
        ⟨⟨slotPC 0, by unfold totalPCs epiloguePC slotPC prologueLen epilogueLen; omega⟩, ptF⟩ := by
    rw [run_step_cons P sem _ _ 2 hs32, run_step_cons P sem _ _ 1 hs33,
      run_step_cons P sem _ _ 0 hs34]; rfl
  have hKeepU : ∀ a, 20 ≤ a → a < 2 ^ w - 1 →
      ptF.read (BitVec.ofNat w a) = pt21.read (BitVec.ofNat w a) :=
    fun a ha1 ha2 => by
      simp only [ptF, v2, v1]
      rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ (by omega) (by omega) (by omega),
        rd_wr_ne _ _ (by omega) (by omega) (by omega),
        hKeep32 a (by omega) (by omega) (by omega) (by omega)]
      simp only [u6, u5, u4, u3, u2, u1]
      repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
  refine ⟨ptF, ?_, ?_⟩
  · rw [show (188 : ℕ) = 15 + (92 + (6 + (72 + 3))) by decide,
      run_add P sem _ _ 15 _ hp1, run_add P sem _ _ 92 _ hrun2,
      run_add P sem _ _ 6 _ hp3, run_add P sem _ _ 72 _ hrun4]
    exact hp5
  · refine ⟨?_, fun _ => hW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      by_cases hr14 : r.val < 14
      · simp only [ptF, v2, v1]
        rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by omega)]
        exact hZ32 r.val hr14
      · have hc : r.val = 14 ∨ r.val = 15 := by omega
        rcases hc with h14 | h15
        · rw [h14]; simp only [ptF, v2, v1]
          rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
            rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self]
        · rw [h15]; simp only [ptF, v2]
          rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self]
    · simp only [ptF, v2, v1]
      rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
        rd_wr_ne _ _ (by omega) (by omega) (by decide),
        rd_wr_ne _ _ (by omega) (by omega) (by decide),
        hKeep32 16 (by decide) (by omega) (by decide) (by decide)]
      simp only [u6, u5, u4, u3, u2]
      repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
      exact rd_wr_self ..
    · simp only [ptF, v2, v1]
      rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
        rd_wr_ne _ _ (by omega) (by omega) (by decide),
        rd_wr_ne _ _ (by omega) (by omega) (by decide),
        hKeep32 17 (by decide) (by omega) (by decide) (by decide)]
      simp only [u6, u5, u4, u3, u2, u1]
      repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
      exact rd_wr_self ..
    · intro a ha
      rw [hKeepU (2 ^ w - 1 - (20 + a)) (by omega) (by omega),
        h21_Mid (2 ^ w - 1 - (20 + a)) (by omega) (by omega)]
      simp only [orig, hPtMem a ha]
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.sub_zero, ptF, v2, v1]
        rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by omega),
          rd_wr_ne _ _ (by omega) (by omega) (by omega),
          hKeep32 (2 ^ w - 1) (by omega) (by omega) (by omega) (by omega)]
        simp only [u6, u5, u4, u3]
        repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
        rw [rd_wr_self]; simp [show (0 : ℕ) < maxTape by omega, hHdr.1]
      · rw [hKeepU (2 ^ w - 1 - i) (by omega) (by omega), h21_B i (by omega) hi]
        by_cases hmt : i < maxTape
        · simp [orig, hPtTape i hmt, hmt]
        · simp [orig, hPtLo i (by omega) hi, hmt]
    · intro i hi1 hi2
      rw [hKeepU i hi1 (by omega), h21_Mid i hi1 (by omega)]
      simp [orig, hPtTape i hi2, hi2]
    · intro i _ hi20 hiHi
      rw [hKeepU i hi20 (by omega), h21_Mid i hi20 (by omega)]
    · simp [show (0 : ℕ) < maxTape by omega, show (1 : ℕ) < maxTape by omega,
        show (2 : ℕ) < maxTape by omega, hHdr]

/-- Full epilogue soundness (111 steps restoring `M[0..19]` and halting). -/
private theorem epilogue_sound (prog : NatProg) (hsup : prog.supported ops)
    {w W maxMem maxTape : ℕ} {mid : ℕ → BitVec w} (hw : natProgWidth prog ≤ w)
    (hBound : maxTape + maxMem + 64 < 2 ^ w)
    (st : NatState) (pt : Tape (BitVec w) (BitVec w))
    (hSim : SimInv w W maxMem maxTape mid st pt) :
    ∃ ptFinal,
      ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
        (wordRAM w ops).semantics 111
        ⟨⟨epiloguePC prog.length, by unfold totalPCs epilogueLen; omega⟩, pt⟩ =
      .halted ⟨⟨epiloguePC prog.length + 24, by unfold totalPCs epilogueLen; omega⟩, ptFinal⟩ ∧
      (∀ i < maxTape, ptFinal.read (BitVec.ofNat w i) = BitVec.ofNat w (st.tape i)) ∧
      (∀ i, maxTape ≤ i → 20 ≤ i → i + 20 + maxMem < 2 ^ w - 1 →
        ptFinal.read (BitVec.ofNat w i) = mid i) := by
  have h6 : 6 ≤ natProgWidth prog := natProgWidth_ge_six prog
  have hpow : 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans h6 hw)
  have hw1 : 1 ≤ w := by omega
  let P := (compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)
  let sem := (wordRAM w ops).semantics
  let ep := epiloguePC prog.length
  have hltE : ∀ j < 25, ep + j < totalPCs prog.length := fun j hj => by
    unfold totalPCs epilogueLen ep; omega
  let finalT : ℕ → BitVec w := fun i =>
    if i < 20 then pt.read (BitVec.ofNat w (2 ^ w - 1 - i)) else pt.read (BitVec.ofNat w i)
  -- Phase 1: ep+0..ep+4
  let e1 := pt.write (BitVec.ofNat w 0) (BitVec.ofNat w 5)
  let e2 := e1.write (BitVec.ofNat w 1) (BitVec.ofNat w 5)
  let e3 := e2.write (BitVec.ofNat w 1) (BitVec.ofNat w (2 ^ w - 6))
  let e4 := e3.write (BitVec.ofNat w 3) (BitVec.ofNat w 20)
  let e5 := e4.write (BitVec.ofNat w 4) (BitVec.ofNat w 1)
  have hs0 : P.step sem ⟨⟨ep, hltE 0 (by decide)⟩, pt⟩ =
      .running ⟨⟨ep + 1, hltE 1 (by decide)⟩, e1⟩ :=
    step_const ops prog hsup hw (hltE 0 (by decide)) (hltE 1 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (get_epi0 ops prog hsup) pt
  have hs1 : P.step sem ⟨⟨ep + 1, hltE 1 (by decide)⟩, e1⟩ =
      .running ⟨⟨ep + 2, hltE 2 (by decide)⟩, e2⟩ :=
    step_const ops prog hsup hw (hltE 1 (by decide)) (hltE 2 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 1 (by unfold epilogueLen; omega)) e1
  have hs2 : P.step sem ⟨⟨ep + 2, hltE 2 (by decide)⟩, e2⟩ =
      .running ⟨⟨ep + 3, hltE 3 (by decide)⟩, e3⟩ :=
    step_apply ops prog hsup hw (hltE 2 (by decide)) (hltE 3 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 2 (by unfold epilogueLen; omega)) e2 _
      (by rw [show 2 ^ w - 6 = 2 ^ w - 1 - 5 by omega]
          exact eval_sub_step ops hsup.2.2.1 e2
            (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
                  rd_wr_ne _ _ (by omega) (by omega) (by decide), hSim.hSysMax])
            (by rw [rd_wr_self]) (by omega) (by omega))
  have hs3 : P.step sem ⟨⟨ep + 3, hltE 3 (by decide)⟩, e3⟩ =
      .running ⟨⟨ep + 4, hltE 4 (by decide)⟩, e4⟩ :=
    step_const ops prog hsup hw (hltE 3 (by decide)) (hltE 4 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 3 (by unfold epilogueLen; omega)) e3
  have hs4 : P.step sem ⟨⟨ep + 4, hltE 4 (by decide)⟩, e4⟩ =
      .running ⟨⟨ep + 5, hltE 5 (by decide)⟩, e5⟩ :=
    step_const ops prog hsup hw (hltE 4 (by decide)) (hltE 5 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 4 (by unfold epilogueLen; omega)) e4
  have he1 : P.run sem 5 ⟨⟨ep, hltE 0 (by decide)⟩, pt⟩ =
      .running ⟨⟨ep + 5, hltE 5 (by decide)⟩, e5⟩ := by
    rw [run_step_cons P sem _ _ 4 hs0, run_step_cons P sem _ _ 3 hs1,
      run_step_cons P sem _ _ 2 hs2, run_step_cons P sem _ _ 1 hs3,
      run_step_cons P sem _ _ 0 hs4]; rfl
  -- Phase 2: restore loop (92 steps: ep+5 -> ep+11)
  obtain ⟨pt11, hrun2, h11_4, h11_B, h11_Done, h11_Mid⟩ :=
    epilogue_restore_loop ops prog hsup hw hpow finalT 15 5 (by decide) (by decide) e5
      (by simp only [e5, e4, e3, e2, e1]
          repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by decide)])
          exact rd_wr_self ..)
      (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
            rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self]; congr 1)
      (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self])
      (by rw [rd_wr_self])
      (fun j hj1 hj2 => by
        simp only [finalT, hj2, ↓reduceIte, e5, e4, e3, e2, e1]
        repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)]))
      (fun j hj1 hj2 => by omega)
      (fun a ha1 ha2 => by
        have ha20 : ¬ (a < 20) := by omega
        simp only [finalT, ha20, ↓reduceIte, e5, e4, e3, e2, e1]
        repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)]))
  -- Phase 3: ep+11..ep+24
  let r1 := pt11.write (BitVec.ofNat w 0) (BitVec.ofNat w 0)
  let r2 := r1.write (BitVec.ofNat w 0) (BitVec.ofNat w (2 ^ w - 1))
  let r3 := r2.write (BitVec.ofNat w 2) (BitVec.ofNat w 4)
  let r4 := r3.write (BitVec.ofNat w 1) (BitVec.ofNat w (2 ^ w - 5))
  let r5 := r4.write (BitVec.ofNat w 4) (finalT 4)
  let r6 := r5.write (BitVec.ofNat w 2) (BitVec.ofNat w 3)
  let r7 := r6.write (BitVec.ofNat w 1) (BitVec.ofNat w (2 ^ w - 4))
  let r8 := r7.write (BitVec.ofNat w 3) (finalT 3)
  let r9 := r8.write (BitVec.ofNat w 2) (BitVec.ofNat w 1)
  let r10 := r9.write (BitVec.ofNat w 1) (BitVec.ofNat w (2 ^ w - 2))
  let r11 := r10.write (BitVec.ofNat w 1) (finalT 1)
  let r12 := r11.write (BitVec.ofNat w 2) (BitVec.ofNat w 0)
  let ptFinal := r12.write (BitVec.ofNat w 0) (BitVec.ofNat w 1)
  have hs11 : P.step sem ⟨⟨ep + 11, hltE 11 (by decide)⟩, pt11⟩ =
      .running ⟨⟨ep + 12, hltE 12 (by decide)⟩, r1⟩ :=
    step_const ops prog hsup hw (hltE 11 (by decide)) (hltE 12 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 11 (by unfold epilogueLen; omega)) pt11
  have hs12 : P.step sem ⟨⟨ep + 12, hltE 12 (by decide)⟩, r1⟩ =
      .running ⟨⟨ep + 13, hltE 13 (by decide)⟩, r2⟩ :=
    step_apply ops prog hsup hw (hltE 12 (by decide)) (hltE 13 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 12 (by unfold epilogueLen; omega)) r1 _
      (eval_sub_zero_one_step ops hsup.2.2.1 hw1 r1 (by rw [rd_wr_self])
        (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), h11_4]))
  have hs13 : P.step sem ⟨⟨ep + 13, hltE 13 (by decide)⟩, r2⟩ =
      .running ⟨⟨ep + 14, hltE 14 (by decide)⟩, r3⟩ :=
    step_const ops prog hsup hw (hltE 13 (by decide)) (hltE 14 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 13 (by unfold epilogueLen; omega)) r2
  have hs14 : P.step sem ⟨⟨ep + 14, hltE 14 (by decide)⟩, r3⟩ =
      .running ⟨⟨ep + 15, hltE 15 (by decide)⟩, r4⟩ :=
    step_apply ops prog hsup hw (hltE 14 (by decide)) (hltE 15 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 14 (by unfold epilogueLen; omega)) r3 _
      (by rw [show 2 ^ w - 5 = 2 ^ w - 1 - 4 by omega]
          exact eval_sub_step ops hsup.2.2.1 r3
            (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self])
            (by rw [rd_wr_self]) (by omega) (by omega))
  have hs15 : P.step sem ⟨⟨ep + 15, hltE 15 (by decide)⟩, r4⟩ =
      .running ⟨⟨ep + 16, hltE 16 (by decide)⟩, r5⟩ := by
    have h := step_load ops prog hsup hw (hltE 15 (by decide)) (hltE 16 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 15 (by unfold epilogueLen; omega)) r4
    rw [rd_wr_self] at h
    have hB4 : pt11.read (BitVec.ofNat w (2 ^ w - 5)) = finalT 4 := by
      have := h11_B 4 (by decide) (by decide)
      rwa [show 2 ^ w - 1 - 4 = 2 ^ w - 5 by omega] at this
    rwa [rd_wr_ne _ _ (by omega) (by omega) (by omega),
      rd_wr_ne _ _ (by omega) (by omega) (by omega),
      rd_wr_ne _ _ (by omega) (by omega) (by omega),
      rd_wr_ne _ _ (by omega) (by omega) (by omega), hB4] at h
  have hs16 : P.step sem ⟨⟨ep + 16, hltE 16 (by decide)⟩, r5⟩ =
      .running ⟨⟨ep + 17, hltE 17 (by decide)⟩, r6⟩ :=
    step_const ops prog hsup hw (hltE 16 (by decide)) (hltE 17 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 16 (by unfold epilogueLen; omega)) r5
  have hr6_0 : r6.read (BitVec.ofNat w 0) = BitVec.ofNat w (2 ^ w - 1) := by
    simp only [r6, r5, r4, r3, r2]
    repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by decide)])
    exact rd_wr_self ..
  have hs17 : P.step sem ⟨⟨ep + 17, hltE 17 (by decide)⟩, r6⟩ =
      .running ⟨⟨ep + 18, hltE 18 (by decide)⟩, r7⟩ :=
    step_apply ops prog hsup hw (hltE 17 (by decide)) (hltE 18 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 17 (by unfold epilogueLen; omega)) r6 _
      (by rw [show 2 ^ w - 4 = 2 ^ w - 1 - 3 by omega]
          exact eval_sub_step ops hsup.2.2.1 r6 hr6_0 (by rw [rd_wr_self]) (by omega) (by omega))
  have hs18 : P.step sem ⟨⟨ep + 18, hltE 18 (by decide)⟩, r7⟩ =
      .running ⟨⟨ep + 19, hltE 19 (by decide)⟩, r8⟩ := by
    have h := step_load ops prog hsup hw (hltE 18 (by decide)) (hltE 19 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 18 (by unfold epilogueLen; omega)) r7
    rw [rd_wr_self] at h
    have hB3 : pt11.read (BitVec.ofNat w (2 ^ w - 4)) = finalT 3 := by
      have := h11_B 3 (by decide) (by decide); rwa [show 2 ^ w - 1 - 3 = 2 ^ w - 4 by omega] at this
    have hr7_B : r7.read (BitVec.ofNat w (2 ^ w - 4)) = finalT 3 := by
      simp only [r7, r6, r5, r4, r3, r2, r1]
      repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
      exact hB3
    rwa [hr7_B] at h
  have hs19 : P.step sem ⟨⟨ep + 19, hltE 19 (by decide)⟩, r8⟩ =
      .running ⟨⟨ep + 20, hltE 20 (by decide)⟩, r9⟩ :=
    step_const ops prog hsup hw (hltE 19 (by decide)) (hltE 20 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 19 (by unfold epilogueLen; omega)) r8
  have hr9_0 : r9.read (BitVec.ofNat w 0) = BitVec.ofNat w (2 ^ w - 1) := by
    simp only [r9, r8, r7]
    rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide),
      rd_wr_ne _ _ (by omega) (by omega) (by decide)]
    exact hr6_0
  have hs20 : P.step sem ⟨⟨ep + 20, hltE 20 (by decide)⟩, r9⟩ =
      .running ⟨⟨ep + 21, hltE 21 (by decide)⟩, r10⟩ :=
    step_apply ops prog hsup hw (hltE 20 (by decide)) (hltE 21 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 20 (by unfold epilogueLen; omega)) r9 _
      (by rw [show 2 ^ w - 2 = 2 ^ w - 1 - 1 by omega]
          exact eval_sub_step ops hsup.2.2.1 r9 hr9_0 (by rw [rd_wr_self]) (by omega) (by omega))
  have hs21 : P.step sem ⟨⟨ep + 21, hltE 21 (by decide)⟩, r10⟩ =
      .running ⟨⟨ep + 22, hltE 22 (by decide)⟩, r11⟩ := by
    have h := step_load ops prog hsup hw (hltE 21 (by decide)) (hltE 22 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 21 (by unfold epilogueLen; omega)) r10
    rw [rd_wr_self] at h
    have hB1 : pt11.read (BitVec.ofNat w (2 ^ w - 2)) = finalT 1 := by
      have := h11_B 1 (by decide) (by decide); rwa [show 2 ^ w - 1 - 1 = 2 ^ w - 2 by omega] at this
    have hr10_B : r10.read (BitVec.ofNat w (2 ^ w - 2)) = finalT 1 := by
      simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
      repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
      exact hB1
    rwa [hr10_B] at h
  have hs22 : P.step sem ⟨⟨ep + 22, hltE 22 (by decide)⟩, r11⟩ =
      .running ⟨⟨ep + 23, hltE 23 (by decide)⟩, r12⟩ :=
    step_const ops prog hsup hw (hltE 22 (by decide)) (hltE 23 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 22 (by unfold epilogueLen; omega)) r11
  have hs23 : P.step sem ⟨⟨ep + 23, hltE 23 (by decide)⟩, r12⟩ =
      .running ⟨⟨ep + 24, hltE 24 (by decide)⟩, ptFinal⟩ :=
    step_const ops prog hsup hw (hltE 23 (by decide)) (hltE 24 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (get_epi ops prog hsup 23 (by unfold epilogueLen; omega)) r12
  have hs24 : P.step sem ⟨⟨ep + 24, hltE 24 (by decide)⟩, ptFinal⟩ =
      .halted ⟨⟨ep + 24, hltE 24 (by decide)⟩, ptFinal⟩ :=
    step_halt ops prog hsup hw (hltE 24 (by decide))
      (get_epi ops prog hsup 24 (by unfold epilogueLen; omega)) ptFinal
  have he3 : P.run sem 14 ⟨⟨ep + 11, hltE 11 (by decide)⟩, pt11⟩ =
      .halted ⟨⟨ep + 24, hltE 24 (by decide)⟩, ptFinal⟩ := by
    rw [run_step_cons P sem _ _ 13 hs11, run_step_cons P sem _ _ 12 hs12,
      run_step_cons P sem _ _ 11 hs13, run_step_cons P sem _ _ 10 hs14,
      run_step_cons P sem _ _ 9 hs15, run_step_cons P sem _ _ 8 hs16,
      run_step_cons P sem _ _ 7 hs17, run_step_cons P sem _ _ 6 hs18,
      run_step_cons P sem _ _ 5 hs19, run_step_cons P sem _ _ 4 hs20,
      run_step_cons P sem _ _ 3 hs21, run_step_cons P sem _ _ 2 hs22,
      run_step_cons P sem _ _ 1 hs23]
    simp [Program.run, hs24]
  refine ⟨ptFinal, ?_, ?_, ?_⟩
  · rw [show (111 : ℕ) = 5 + (92 + 14) by decide,
      run_add P sem _ _ 5 _ he1, run_add P sem _ _ 92 _ hrun2]
    exact he3
  · intro i hi
    by_cases hi20 : i < 20
    · have hFT : finalT i = BitVec.ofNat w (st.tape i) := by
        simp only [finalT, hi20, ↓reduceIte, hSim.hTapeLo i hi20]
      by_cases hi5 : i < 5
      · have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · rw [rd_wr_self, hSim.hHdr.1]
        · rw [← hFT]; simp only [ptFinal, r12, r11]
          rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
            rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self]
        · rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self, hSim.hHdr.2.2]
        · rw [← hFT]; simp only [ptFinal, r12, r11, r10, r9, r8]
          repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by decide)])
          exact rd_wr_self ..
        · rw [← hFT]; simp only [ptFinal, r12, r11, r10, r9, r8, r7, r6, r5]
          repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by decide)])
          exact rd_wr_self ..
      · rw [← hFT]
        simp only [ptFinal, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
        repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
        exact h11_Done i (by omega) hi20
    · have hFT : finalT i = BitVec.ofNat w (st.tape i) := by
        simp only [finalT, hi20, ↓reduceIte, hSim.hTapeHi i (by omega) hi]
      rw [← hFT]
      simp only [ptFinal, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
      repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
      exact h11_Mid i (by omega) (by omega)
  · intro i hlo hi20 hhi
    have hFT : finalT i = mid i := by
      simp only [finalT, show ¬ i < 20 by omega, ↓reduceIte, hSim.hMid i hlo hi20 hhi]
    rw [← hFT]
    simp only [ptFinal, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
    exact h11_Mid i hi20 (by omega)

/-! ### Per-Instruction `SimInv` Preservation Helpers -/

private theorem simInv_setReg {w W maxMem maxTape : ℕ} {mid : ℕ → BitVec w} {st : NatState}
    {pt : Tape (BitVec w) (BitVec w)} (hSim : SimInv w W maxMem maxTape mid st pt)
    (hBound : maxTape + maxMem + 64 < 2 ^ w)
    (dst : NReg) (val : ℕ) (hval : val < W) (pc' : ℕ)
    (pt' : Tape (BitVec w) (BitVec w))
    (hReg' : pt'.read (BitVec.ofNat w dst.val) = BitVec.ofNat w val)
    (hKeep : ∀ a, a < 2 ^ w → a ≠ dst.val → a ≠ 18 → a ≠ 19 →
      pt'.read (BitVec.ofNat w a) = pt.read (BitVec.ofNat w a)) :
    SimInv w W maxMem maxTape mid
      { st with pc := pc', reg := Function.update st.reg dst val } pt' := by
  have hdst := dst.isLt
  refine ⟨fun r => ?_, fun r => ?_, ?_, ?_, fun a ha => ?_, fun i hi => ?_, fun i h1 h2 => ?_,
    fun i h1 h2 h3 => ?_, hSim.hHdr⟩
  · have hrLt := r.isLt
    dsimp only
    by_cases hr : r = dst
    · subst hr; simp [hReg']
    · rw [Function.update_of_ne hr,
        hKeep r.val (by omega) (Fin.val_ne_of_ne hr) (by omega) (by omega)]
      exact hSim.hReg r
  · dsimp only
    by_cases hr : r = dst
    · subst hr; simp [hval]
    · simp [Function.update_of_ne hr, hSim.hRegLt r]
  · rw [hKeep 16 (by omega) (by omega) (by decide) (by decide)]; exact hSim.hSysMax
  · rw [hKeep 17 (by omega) (by omega) (by decide) (by decide)]; exact hSim.hSysBase
  · rw [hKeep (2 ^ w - 1 - (20 + a)) (by omega) (by omega) (by omega) (by omega)]
    exact hSim.hMem a ha
  · rw [hKeep (2 ^ w - 1 - i) (by omega) (by omega) (by omega) (by omega)]
    exact hSim.hTapeLo i hi
  · rw [hKeep i (by omega) (by omega) (by omega) (by omega)]
    exact hSim.hTapeHi i h1 h2
  · rw [hKeep i (by omega) (by omega) (by omega) (by omega)]
    exact hSim.hMid i h1 h2 h3

private theorem eval_natBinOp_bv {w W : ℕ} {op : NatBinOp} {d l r a b v : ℕ}
    (hop : op.toWordOp ∈ ops) (hW : W ≤ 2 ^ w) (ha : a < W) (hb : b < W)
    (hev : op.eval W a b = some v) (pt : Tape (BitVec w) (BitVec w))
    (hl : pt.read (BitVec.ofNat w l) = BitVec.ofNat w a)
    (hr : pt.read (BitVec.ofNat w r) = BitVec.ofNat w b) :
    (wordRAM w ops).extension.exec
      (.apply ⟨op.toWordOp, hop⟩ (BitVec.ofNat w d) (BitVec.ofNat w l) (BitVec.ofNat w r)) pt =
    (some true, pt.write (BitVec.ofNat w d) (BitVec.ofNat w v)) := by
  have ha' : a < 2 ^ w := lt_of_lt_of_le ha hW
  have hb' : b < 2 ^ w := lt_of_lt_of_le hb hW
  cases op <;> simp only [NatBinOp.eval, NatBinOp.toWordOp] at hev ⊢
  · split_ifs at hev with h1; injection hev with h; subst h
    exact eval_add_step ops hop pt hl hr (lt_of_lt_of_le h1 hW)
  · split_ifs at hev with h1; injection hev with h; subst h
    exact eval_sub_step ops hop pt hl hr h1.1 ha'
  · split_ifs at hev with h1; injection hev with h; subst h
    simp only [wordRAM, RAM.arithmetic, hl, hr, bv_mul_ofNat (lt_of_lt_of_le h1 hW)]
  · split_ifs at hev; injection hev with h; subst h
    simp only [wordRAM, RAM.arithmetic, hl, hr, bv_div_ofNat ha' hb']
  · split_ifs at hev with h1 h2
    · injection hev with h; subst h
      simpa [h2] using eval_lt_step ops hop pt hl hr ha' hb'
    · injection hev with h; subst h
      simpa [h2] using eval_lt_step ops hop pt hl hr ha' hb'

private theorem sim_loadTape_step (prog : NatProg) (hsup : prog.supported ops)
    {w W maxMem maxTape : ℕ} {mid : ℕ → BitVec w} (hw : natProgWidth prog ≤ w)
    (hBound : maxTape + maxMem + 64 < 2 ^ w)
    {dst ptr : NReg} {st : NatState} {pt : Tape (BitVec w) (BitVec w)}
    (hSim : SimInv w W maxMem maxTape mid st pt)
    (hget : prog[st.pc]? = some (.loadTape dst ptr))
    (hptr : st.reg ptr < maxTape) (hval : st.tape (st.reg ptr) < W)
    (hltNext : st.pc + 1 < prog.length) :
    ∃ s pt', s ≤ 6 ∧
      ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
        (wordRAM w ops).semantics s
        ⟨⟨slotPC st.pc, by
          have := (List.getElem?_eq_some_iff.mp hget).1
          unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
      .running ⟨⟨slotPC (st.pc + 1), by
        unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt'⟩ ∧
      SimInv w W maxMem maxTape mid
        { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.tape (st.reg ptr)) }
        pt' := by
  have h6 : 6 ≤ natProgWidth prog := natProgWidth_ge_six prog
  have hlt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : prog[st.pc] = .loadTape dst ptr := (List.getElem?_eq_some_iff.mp hget).2
  have hltS : ∀ o < 7, slotPC st.pc + o < totalPCs prog.length := fun o ho => by
    unfold totalPCs epiloguePC slotPC slotStride; omega
  have hltN : slotPC (st.pc + 1) < totalPCs prog.length := by
    unfold totalPCs epiloguePC slotPC slotStride; omega
  let P := (compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)
  let sem := (wordRAM w ops).semantics
  let q1 := pt.write (BitVec.ofNat w 19) (BitVec.ofNat w 20)
  have hs0 : P.step sem ⟨⟨slotPC st.pc, hltS 0 (by decide)⟩, pt⟩ =
      .running ⟨⟨slotPC st.pc + 1, hltS 1 (by decide)⟩, q1⟩ :=
    step_const ops prog hsup hw (hltS 0 (by decide)) (hltS 1 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (by simpa [compileInstr] using get_ins0_eq ops prog hsup hlt hins trivial) pt
  by_cases h20 : st.reg ptr < 20
  · let q2 := q1.write (BitVec.ofNat w 18) (BitVec.ofNat w 1)
    let q3 := q2.write (BitVec.ofNat w 19) (BitVec.ofNat w 0)
    let q4 := q3.write (BitVec.ofNat w 18) (BitVec.ofNat w (2 ^ w - 1 - st.reg ptr))
    let q5 := q4.write (BitVec.ofNat w dst.val) (BitVec.ofNat w (st.tape (st.reg ptr)))
    have hs1 : P.step sem ⟨⟨slotPC st.pc + 1, hltS 1 (by decide)⟩, q1⟩ =
        .running ⟨⟨slotPC st.pc + 2, hltS 2 (by decide)⟩, q2⟩ :=
      step_apply ops prog hsup hw (d := 18) (l := ptr.val) (r := 19)
        (hltS 1 (by decide)) (hltS 2 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 1 (by unfold slotStride; omega)) q1 _
        (by have h := eval_lt_step (d := 18) (l := ptr.val) (r := 19) ops hsup.1 q1
              (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega), hSim.hReg ptr])
              (by rw [rd_wr_self]) (by omega) (by omega)
            rwa [if_pos h20] at h)
    have hs2 : P.step sem ⟨⟨slotPC st.pc + 2, hltS 2 (by decide)⟩, q2⟩ =
        .running ⟨⟨slotPC st.pc + 3, hltS 3 (by decide)⟩, q3⟩ :=
      step_const ops prog hsup hw (hltS 2 (by decide)) (hltS 3 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 2 (by unfold slotStride; omega)) q2
    have hs3 : P.step sem ⟨⟨slotPC st.pc + 3, hltS 3 (by decide)⟩, q3⟩ =
        .running ⟨⟨slotPC st.pc + 5, hltS 5 (by decide)⟩, q3⟩ :=
      step_equal ops prog hsup hw (l := 18) (r := 19) (hltS 3 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 3 (by unfold slotStride; omega)) q3 false
        (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self, rd_wr_self]
            exact decide_eq_false (bv_ne_of_lt (by omega) (by omega) (by decide)))
        (hltS 5 (by decide))
    have hs5 : P.step sem ⟨⟨slotPC st.pc + 5, hltS 5 (by decide)⟩, q3⟩ =
        .running ⟨⟨slotPC st.pc + 6, hltS 6 (by decide)⟩, q4⟩ :=
      step_apply ops prog hsup hw (d := 18) (l := 16) (r := ptr.val)
        (hltS 5 (by decide)) (hltS 6 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by omega))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 5 (by unfold slotStride; omega)) q3 _
        (eval_sub_step (d := 18) (l := 16) (r := ptr.val) ops hsup.2.2.1 q3
          (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
                rd_wr_ne _ _ (by omega) (by omega) (by decide),
                rd_wr_ne _ _ (by omega) (by omega) (by decide), hSim.hSysMax])
          (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
                rd_wr_ne _ _ (by omega) (by omega) (by omega),
                rd_wr_ne _ _ (by omega) (by omega) (by omega), hSim.hReg ptr])
          (by omega) (by omega))
    have hs6 : P.step sem ⟨⟨slotPC st.pc + 6, hltS 6 (by decide)⟩, q4⟩ =
        .running ⟨⟨slotPC (st.pc + 1), hltN⟩, q5⟩ := by
      have h := step_load ops prog hsup hw (d := dst.val) (p := 18) (hltS 6 (by decide)) hltN
        (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 6 (by unfold slotStride; omega)) q4
      rw [rd_wr_self] at h
      have hT : q4.read (BitVec.ofNat w (2 ^ w - 1 - st.reg ptr)) =
          BitVec.ofNat w (st.tape (st.reg ptr)) := by
        simp only [q4, q3, q2, q1]
        repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
        exact hSim.hTapeLo (st.reg ptr) h20
      rwa [hT] at h
    refine ⟨6, q5, le_rfl, ?_, simInv_setReg hSim hBound dst _ hval (st.pc + 1) q5
      (by rw [rd_wr_self]) fun a ha hd h18 h19 => by
        simp only [q5, q4, q3, q2, q1]
        rw [rd_wr_ne _ _ (by omega) ha hd, rd_wr_ne _ _ (by omega) ha h18,
          rd_wr_ne _ _ (by omega) ha h19, rd_wr_ne _ _ (by omega) ha h18,
          rd_wr_ne _ _ (by omega) ha h19]⟩
    rw [run_step_cons P sem _ _ 5 hs0, run_step_cons P sem _ _ 4 hs1,
      run_step_cons P sem _ _ 3 hs2, run_step_cons P sem _ _ 2 hs3,
      run_step_cons P sem _ _ 1 hs5, run_step_cons P sem _ _ 0 hs6]; rfl
  · let q2 := q1.write (BitVec.ofNat w 18) (BitVec.ofNat w 0)
    let q3 := q2.write (BitVec.ofNat w 19) (BitVec.ofNat w 0)
    let q4 := q3.write (BitVec.ofNat w dst.val) (BitVec.ofNat w (st.tape (st.reg ptr)))
    have hs1 : P.step sem ⟨⟨slotPC st.pc + 1, hltS 1 (by decide)⟩, q1⟩ =
        .running ⟨⟨slotPC st.pc + 2, hltS 2 (by decide)⟩, q2⟩ :=
      step_apply ops prog hsup hw (d := 18) (l := ptr.val) (r := 19)
        (hltS 1 (by decide)) (hltS 2 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 1 (by unfold slotStride; omega)) q1 _
        (by have h := eval_lt_step (d := 18) (l := ptr.val) (r := 19) ops hsup.1 q1
              (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega), hSim.hReg ptr])
              (by rw [rd_wr_self]) (by omega) (by omega)
            rwa [if_neg h20] at h)
    have hs2 : P.step sem ⟨⟨slotPC st.pc + 2, hltS 2 (by decide)⟩, q2⟩ =
        .running ⟨⟨slotPC st.pc + 3, hltS 3 (by decide)⟩, q3⟩ :=
      step_const ops prog hsup hw (hltS 2 (by decide)) (hltS 3 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 2 (by unfold slotStride; omega)) q2
    have hs3 : P.step sem ⟨⟨slotPC st.pc + 3, hltS 3 (by decide)⟩, q3⟩ =
        .running ⟨⟨slotPC st.pc + 4, hltS 4 (by decide)⟩, q3⟩ :=
      step_equal ops prog hsup hw (l := 18) (r := 19) (hltS 3 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 3 (by unfold slotStride; omega)) q3 true
        (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self, rd_wr_self]; simp)
        (hltS 4 (by decide))
    have hs4 : P.step sem ⟨⟨slotPC st.pc + 4, hltS 4 (by decide)⟩, q3⟩ =
        .running ⟨⟨slotPC (st.pc + 1), hltN⟩, q4⟩ := by
      have h := step_load ops prog hsup hw (d := dst.val) (p := ptr.val) (hltS 4 (by decide)) hltN
        (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by omega))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 4 (by unfold slotStride; omega)) q3
      have hP : q3.read (BitVec.ofNat w ptr.val) = BitVec.ofNat w (st.reg ptr) := by
        simp only [q3, q2, q1]
        repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
        exact hSim.hReg ptr
      rw [hP] at h
      have hT : q3.read (BitVec.ofNat w (st.reg ptr)) = BitVec.ofNat w (st.tape (st.reg ptr)) := by
        simp only [q3, q2, q1]
        repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
        exact hSim.hTapeHi (st.reg ptr) (by omega) hptr
      rwa [hT] at h
    refine ⟨5, q4, by decide, ?_, simInv_setReg hSim hBound dst _ hval (st.pc + 1) q4
      (by rw [rd_wr_self]) fun a ha hd h18 h19 => by
        simp only [q4, q3, q2, q1]
        rw [rd_wr_ne _ _ (by omega) ha hd, rd_wr_ne _ _ (by omega) ha h19,
          rd_wr_ne _ _ (by omega) ha h18, rd_wr_ne _ _ (by omega) ha h19]⟩
    rw [run_step_cons P sem _ _ 4 hs0, run_step_cons P sem _ _ 3 hs1,
      run_step_cons P sem _ _ 2 hs2, run_step_cons P sem _ _ 1 hs3,
      run_step_cons P sem _ _ 0 hs4]; rfl

private theorem sim_storeTape_step (prog : NatProg) (hsup : prog.supported ops)
    {w W maxMem maxTape : ℕ} {mid : ℕ → BitVec w} (hw : natProgWidth prog ≤ w)
    (hBound : maxTape + maxMem + 64 < 2 ^ w)
    {ptr src : NReg} {st : NatState} {pt : Tape (BitVec w) (BitVec w)}
    (hSim : SimInv w W maxMem maxTape mid st pt)
    (hget : prog[st.pc]? = some (.storeTape ptr src))
    (hptr3 : 3 ≤ st.reg ptr) (hptr : st.reg ptr < maxTape)
    (hltNext : st.pc + 1 < prog.length) :
    ∃ s pt', s ≤ 6 ∧
      ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
        (wordRAM w ops).semantics s
        ⟨⟨slotPC st.pc, by
          have := (List.getElem?_eq_some_iff.mp hget).1
          unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
      .running ⟨⟨slotPC (st.pc + 1), by
        unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt'⟩ ∧
      SimInv w W maxMem maxTape mid
        { st with pc := st.pc + 1, tape := Function.update st.tape (st.reg ptr) (st.reg src) }
        pt' := by
  have h6 : 6 ≤ natProgWidth prog := natProgWidth_ge_six prog
  have hlt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
  have hins : prog[st.pc] = .storeTape ptr src := (List.getElem?_eq_some_iff.mp hget).2
  have hltS : ∀ o < 7, slotPC st.pc + o < totalPCs prog.length := fun o ho => by
    unfold totalPCs epiloguePC slotPC slotStride; omega
  have hltN : slotPC (st.pc + 1) < totalPCs prog.length := by
    unfold totalPCs epiloguePC slotPC slotStride; omega
  let P := (compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)
  let sem := (wordRAM w ops).semantics
  have hHdr1 : Function.update st.tape (st.reg ptr) (st.reg src) 0 = 1 ∧
      Function.update st.tape (st.reg ptr) (st.reg src) 1 = w ∧
      Function.update st.tape (st.reg ptr) (st.reg src) 2 = 0 :=
    ⟨by rw [Function.update_of_ne (by omega)]; exact hSim.hHdr.1,
     by rw [Function.update_of_ne (by omega)]; exact hSim.hHdr.2.1,
     by rw [Function.update_of_ne (by omega)]; exact hSim.hHdr.2.2⟩
  let q1 := pt.write (BitVec.ofNat w 19) (BitVec.ofNat w 20)
  have hs0 : P.step sem ⟨⟨slotPC st.pc, hltS 0 (by decide)⟩, pt⟩ =
      .running ⟨⟨slotPC st.pc + 1, hltS 1 (by decide)⟩, q1⟩ :=
    step_const ops prog hsup hw (hltS 0 (by decide)) (hltS 1 (by decide))
      (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
      (by simpa [compileInstr] using get_ins0_eq ops prog hsup hlt hins trivial) pt
  by_cases h20 : st.reg ptr < 20
  · let q2 := q1.write (BitVec.ofNat w 18) (BitVec.ofNat w 1)
    let q3 := q2.write (BitVec.ofNat w 19) (BitVec.ofNat w 0)
    let q4 := q3.write (BitVec.ofNat w 18) (BitVec.ofNat w (2 ^ w - 1 - st.reg ptr))
    let q5 := q4.write (BitVec.ofNat w (2 ^ w - 1 - st.reg ptr)) (BitVec.ofNat w (st.reg src))
    have hs1 : P.step sem ⟨⟨slotPC st.pc + 1, hltS 1 (by decide)⟩, q1⟩ =
        .running ⟨⟨slotPC st.pc + 2, hltS 2 (by decide)⟩, q2⟩ :=
      step_apply ops prog hsup hw (d := 18) (l := ptr.val) (r := 19)
        (hltS 1 (by decide)) (hltS 2 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 1 (by unfold slotStride; omega)) q1 _
        (by have h := eval_lt_step (d := 18) (l := ptr.val) (r := 19) ops hsup.1 q1
              (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega), hSim.hReg ptr])
              (by rw [rd_wr_self]) (by omega) (by omega)
            rwa [if_pos h20] at h)
    have hs2 : P.step sem ⟨⟨slotPC st.pc + 2, hltS 2 (by decide)⟩, q2⟩ =
        .running ⟨⟨slotPC st.pc + 3, hltS 3 (by decide)⟩, q3⟩ :=
      step_const ops prog hsup hw (hltS 2 (by decide)) (hltS 3 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 2 (by unfold slotStride; omega)) q2
    have hs3 : P.step sem ⟨⟨slotPC st.pc + 3, hltS 3 (by decide)⟩, q3⟩ =
        .running ⟨⟨slotPC st.pc + 5, hltS 5 (by decide)⟩, q3⟩ :=
      step_equal ops prog hsup hw (l := 18) (r := 19) (hltS 3 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 3 (by unfold slotStride; omega)) q3 false
        (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self, rd_wr_self]
            exact decide_eq_false (bv_ne_of_lt (by omega) (by omega) (by decide)))
        (hltS 5 (by decide))
    have hs5 : P.step sem ⟨⟨slotPC st.pc + 5, hltS 5 (by decide)⟩, q3⟩ =
        .running ⟨⟨slotPC st.pc + 6, hltS 6 (by decide)⟩, q4⟩ :=
      step_apply ops prog hsup hw (d := 18) (l := 16) (r := ptr.val)
        (hltS 5 (by decide)) (hltS 6 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by omega))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 5 (by unfold slotStride; omega)) q3 _
        (eval_sub_step (d := 18) (l := 16) (r := ptr.val) ops hsup.2.2.1 q3
          (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide),
                rd_wr_ne _ _ (by omega) (by omega) (by decide),
                rd_wr_ne _ _ (by omega) (by omega) (by decide), hSim.hSysMax])
          (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega),
                rd_wr_ne _ _ (by omega) (by omega) (by omega),
                rd_wr_ne _ _ (by omega) (by omega) (by omega), hSim.hReg ptr])
          (by omega) (by omega))
    have hs6 : P.step sem ⟨⟨slotPC st.pc + 6, hltS 6 (by decide)⟩, q4⟩ =
        .running ⟨⟨slotPC (st.pc + 1), hltN⟩, q5⟩ := by
      have h := step_store ops prog hsup hw (p := 18) (s := src.val) (hltS 6 (by decide)) hltN
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by omega))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 6 (by unfold slotStride; omega)) q4
      rw [rd_wr_self] at h
      have hS : q4.read (BitVec.ofNat w src.val) = BitVec.ofNat w (st.reg src) := by
        simp only [q4, q3, q2, q1]
        repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
        exact hSim.hReg src
      rwa [hS] at h
    have hKeep : ∀ a, a < 2 ^ w → a ≠ 2 ^ w - 1 - st.reg ptr → a ≠ 18 → a ≠ 19 →
        q5.read (BitVec.ofNat w a) = pt.read (BitVec.ofNat w a) := fun a ha hp h18 h19 => by
      simp only [q5, q4, q3, q2, q1]
      rw [rd_wr_ne _ _ (by omega) ha hp, rd_wr_ne _ _ (by omega) ha h18,
        rd_wr_ne _ _ (by omega) ha h19, rd_wr_ne _ _ (by omega) ha h18,
        rd_wr_ne _ _ (by omega) ha h19]
    refine ⟨6, q5, le_rfl, ?_,
      ⟨fun r => by rw [hKeep r.val (by omega) (by omega) (by omega) (by omega)]; exact hSim.hReg r,
       hSim.hRegLt,
       by rw [hKeep 16 (by omega) (by omega) (by decide) (by decide)]; exact hSim.hSysMax,
       by rw [hKeep 17 (by omega) (by omega) (by decide) (by decide)]; exact hSim.hSysBase,
       fun a ha => by
         rw [hKeep (2 ^ w - 1 - (20 + a)) (by omega) (by omega) (by omega) (by omega)]
         exact hSim.hMem a ha,
       fun i hi => by
         dsimp only
         by_cases hip : i = st.reg ptr
         · subst hip; simp [q5, rd_wr_self]
         · rw [Function.update_of_ne hip,
             hKeep (2 ^ w - 1 - i) (by omega) (by omega) (by omega) (by omega)]
           exact hSim.hTapeLo i hi,
       fun i h1 h2 => by
         dsimp only
         rw [Function.update_of_ne (by omega : i ≠ st.reg ptr),
           hKeep i (by omega) (by omega) (by omega) (by omega)]
         exact hSim.hTapeHi i h1 h2,
       fun i h1 h2 h3 => by
         rw [hKeep i (by omega) (by omega) (by omega) (by omega)]
         exact hSim.hMid i h1 h2 h3,
       hHdr1⟩⟩
    rw [run_step_cons P sem _ _ 5 hs0, run_step_cons P sem _ _ 4 hs1,
      run_step_cons P sem _ _ 3 hs2, run_step_cons P sem _ _ 2 hs3,
      run_step_cons P sem _ _ 1 hs5, run_step_cons P sem _ _ 0 hs6]; rfl
  · let q2 := q1.write (BitVec.ofNat w 18) (BitVec.ofNat w 0)
    let q3 := q2.write (BitVec.ofNat w 19) (BitVec.ofNat w 0)
    let q4 := q3.write (BitVec.ofNat w (st.reg ptr)) (BitVec.ofNat w (st.reg src))
    have hs1 : P.step sem ⟨⟨slotPC st.pc + 1, hltS 1 (by decide)⟩, q1⟩ =
        .running ⟨⟨slotPC st.pc + 2, hltS 2 (by decide)⟩, q2⟩ :=
      step_apply ops prog hsup hw (d := 18) (l := ptr.val) (r := 19)
        (hltS 1 (by decide)) (hltS 2 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 1 (by unfold slotStride; omega)) q1 _
        (by have h := eval_lt_step (d := 18) (l := ptr.val) (r := 19) ops hsup.1 q1
              (by rw [rd_wr_ne _ _ (by omega) (by omega) (by omega), hSim.hReg ptr])
              (by rw [rd_wr_self]) (by omega) (by omega)
            rwa [if_neg h20] at h)
    have hs2 : P.step sem ⟨⟨slotPC st.pc + 2, hltS 2 (by decide)⟩, q2⟩ =
        .running ⟨⟨slotPC st.pc + 3, hltS 3 (by decide)⟩, q3⟩ :=
      step_const ops prog hsup hw (hltS 2 (by decide)) (hltS 3 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 2 (by unfold slotStride; omega)) q2
    have hs3 : P.step sem ⟨⟨slotPC st.pc + 3, hltS 3 (by decide)⟩, q3⟩ =
        .running ⟨⟨slotPC st.pc + 4, hltS 4 (by decide)⟩, q3⟩ :=
      step_equal ops prog hsup hw (l := 18) (r := 19) (hltS 3 (by decide))
        (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 3 (by unfold slotStride; omega)) q3 true
        (by rw [rd_wr_ne _ _ (by omega) (by omega) (by decide), rd_wr_self, rd_wr_self]; simp)
        (hltS 4 (by decide))
    have hs4 : P.step sem ⟨⟨slotPC st.pc + 4, hltS 4 (by decide)⟩, q3⟩ =
        .running ⟨⟨slotPC (st.pc + 1), hltN⟩, q4⟩ := by
      have h := step_store ops prog hsup hw (p := ptr.val) (s := src.val) (hltS 4 (by decide)) hltN
        (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by omega))
        (by simpa [compileInstr] using
          get_ins_eq ops prog hsup hlt hins trivial 4 (by unfold slotStride; omega)) q3
      have hP : q3.read (BitVec.ofNat w ptr.val) = BitVec.ofNat w (st.reg ptr) := by
        simp only [q3, q2, q1]; repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
        exact hSim.hReg ptr
      have hS : q3.read (BitVec.ofNat w src.val) = BitVec.ofNat w (st.reg src) := by
        simp only [q3, q2, q1]; repeat (rw [rd_wr_ne _ _ (by omega) (by omega) (by omega)])
        exact hSim.hReg src
      rwa [hP, hS] at h
    have hKeep : ∀ a, a < 2 ^ w → a ≠ st.reg ptr → a ≠ 18 → a ≠ 19 →
        q4.read (BitVec.ofNat w a) = pt.read (BitVec.ofNat w a) := fun a ha hp h18 h19 => by
      simp only [q4, q3, q2, q1]
      rw [rd_wr_ne _ _ (by omega) ha hp, rd_wr_ne _ _ (by omega) ha h19,
        rd_wr_ne _ _ (by omega) ha h18, rd_wr_ne _ _ (by omega) ha h19]
    refine ⟨5, q4, by decide, ?_,
      ⟨fun r => by rw [hKeep r.val (by omega) (by omega) (by omega) (by omega)]; exact hSim.hReg r,
       hSim.hRegLt,
       by rw [hKeep 16 (by omega) (by omega) (by decide) (by decide)]; exact hSim.hSysMax,
       by rw [hKeep 17 (by omega) (by omega) (by decide) (by decide)]; exact hSim.hSysBase,
       fun a ha => by
         rw [hKeep (2 ^ w - 1 - (20 + a)) (by omega) (by omega) (by omega) (by omega)]
         exact hSim.hMem a ha,
       fun i hi => by
         dsimp only
         rw [Function.update_of_ne (by omega : i ≠ st.reg ptr),
           hKeep (2 ^ w - 1 - i) (by omega) (by omega) (by omega) (by omega)]
         exact hSim.hTapeLo i hi,
       fun i h1 h2 => by
         dsimp only
         by_cases hip : i = st.reg ptr
         · subst hip; simp [q4, rd_wr_self]
         · rw [Function.update_of_ne hip, hKeep i (by omega) hip (by omega) (by omega)]
           exact hSim.hTapeHi i h1 h2,
       fun i h1 h2 h3 => by
         rw [hKeep i (by omega) (by omega) (by omega) (by omega)]
         exact hSim.hMid i h1 h2 h3,
       hHdr1⟩⟩
    rw [run_step_cons P sem _ _ 4 hs0, run_step_cons P sem _ _ 3 hs1,
      run_step_cons P sem _ _ 2 hs2, run_step_cons P sem _ _ 1 hs3,
      run_step_cons P sem _ _ 0 hs4]; rfl

/-- Main lockstep simulation of `NatRun` on the compiled `w`-bit `wordRAM`. -/
private theorem natRun_sim (prog : NatProg) (hsup : prog.supported ops)
    {w W maxMem maxTape : ℕ} {mid : ℕ → BitVec w} (hw : natProgWidth prog ≤ w)
    (hW : W ≤ 2 ^ w) (hBound : maxTape + maxMem + 64 < 2 ^ w) :
    ∀ {st stf k} (hRun : NatRun prog W maxMem maxTape st stf k)
      (pt : Tape (BitVec w) (BitVec w)), SimInv w W maxMem maxTape mid st pt →
      ∃ steps ptFinal,
        steps ≤ 6 * k + 112 ∧
        ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
          (wordRAM w ops).semantics steps
          ⟨⟨slotPC st.pc, by
            have hlt : st.pc < prog.length := by
              cases hRun <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1
            unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
        .halted ⟨⟨epiloguePC prog.length + 24, by unfold totalPCs epilogueLen; omega⟩, ptFinal⟩ ∧
        (∀ i < maxTape, ptFinal.read (BitVec.ofNat w i) = BitVec.ofNat w (stf.tape i)) ∧
        (∀ i, maxTape ≤ i → 20 ≤ i → i + 20 + maxMem < 2 ^ w - 1 →
          ptFinal.read (BitVec.ofNat w i) = mid i) := by
  have h6 : 6 ≤ natProgWidth prog := natProgWidth_ge_six prog
  let P := (compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)
  let sem := (wordRAM w ops).semantics
  intro st stf k hRun
  induction hRun with
  | @halt st hget =>
      intro pt hSim
      have hlt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
      have hins : prog[st.pc] = .halt := (List.getElem?_eq_some_iff.mp hget).2
      have hs : P.step sem
          ⟨⟨slotPC st.pc, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
          .running ⟨⟨epiloguePC prog.length, by unfold totalPCs epilogueLen; omega⟩, pt⟩ :=
        step_equal ops prog hsup hw (l := 0) (r := 0)
          (nt := epiloguePC prog.length) (nf := epiloguePC prog.length)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (by simpa [compileInstr] using get_ins0_eq ops prog hsup hlt hins trivial)
          pt true (by simp) (by simp only [ite_true]; unfold totalPCs epilogueLen; omega)
      obtain ⟨ptF, hEp, hT, hM⟩ := epilogue_sound ops prog hsup hw hBound st pt hSim
      refine ⟨112, ptF, by omega, ?_, hT, hM⟩
      rw [run_step_cons P sem _ _ 111 hs]; exact hEp
  | @const dst val st stf k hget hval hNext ih =>
      intro pt hSim
      have hlt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
      have hins : prog[st.pc] = .const dst val := (List.getElem?_eq_some_iff.mp hget).2
      have hvW0 : val < 2 ^ natProgWidth prog :=
        const_lt_two_pow_width (hins ▸ List.getElem_mem hlt)
      have hlt1 : st.pc + 1 < prog.length := by
        cases hNext <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1
      let pt1 := pt.write (BitVec.ofNat w dst.val) (BitVec.ofNat w val)
      have hs : P.step sem
          ⟨⟨slotPC st.pc, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
          .running ⟨⟨slotPC (st.pc + 1),
            by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt1⟩ :=
        step_const ops prog hsup hw (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (small_lt_pow h6 (by omega)) hvW0
          (by simpa [compileInstr] using get_ins0_eq ops prog hsup hlt hins trivial) pt
      have hSim1 := simInv_setReg hSim hBound dst val hval (st.pc + 1) pt1 (rd_wr_self ..)
        (fun a ha hd _ _ => rd_wr_ne _ _ (by omega) ha hd)
      obtain ⟨s, ptF, hsb, hrun, hT, hM⟩ := ih pt1 hSim1
      refine ⟨s + 1, ptF, by omega, ?_, hT, hM⟩
      rw [run_step_cons P sem _ _ s hs]; exact hrun
  | @copy dst src st stf k hget hNext ih =>
      intro pt hSim
      have hlt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
      have hins : prog[st.pc] = .copy dst src := (List.getElem?_eq_some_iff.mp hget).2
      have hlt1 : st.pc + 1 < prog.length := by
        cases hNext <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1
      let pt1 := pt.write (BitVec.ofNat w dst.val) (BitVec.ofNat w (st.reg src))
      have hs : P.step sem
          ⟨⟨slotPC st.pc, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
          .running ⟨⟨slotPC (st.pc + 1),
            by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt1⟩ := by
        have h := step_copy ops prog hsup hw (d := dst.val) (s := src.val)
          (idx := slotPC st.pc) (nxt := slotPC (st.pc + 1))
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by omega))
          (by simpa [compileInstr] using get_ins0_eq ops prog hsup hlt hins trivial) pt
        rwa [hSim.hReg src] at h
      have hSim1 := simInv_setReg hSim hBound dst (st.reg src) (hSim.hRegLt src) (st.pc + 1) pt1
        (rd_wr_self ..) (fun a ha hd _ _ => rd_wr_ne _ _ (by omega) ha hd)
      obtain ⟨s, ptF, hsb, hrun, hT, hM⟩ := ih pt1 hSim1
      refine ⟨s + 1, ptF, by omega, ?_, hT, hM⟩
      rw [run_step_cons P sem _ _ s hs]; exact hrun
  | @bin op dst l r v st stf k hget hev hNext ih =>
      intro pt hSim
      have hlt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
      have hins : prog[st.pc] = .bin op dst l r := (List.getElem?_eq_some_iff.mp hget).2
      have hlt1 : st.pc + 1 < prog.length := by
        cases hNext <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1
      have hop : op.toWordOp ∈ ops := by
        have := hsup.2.2.2 _ (List.getElem_mem hlt); rw [hins] at this; exact this
      let pt1 := pt.write (BitVec.ofNat w dst.val) (BitVec.ofNat w v)
      have hs : P.step sem
          ⟨⟨slotPC st.pc, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
          .running ⟨⟨slotPC (st.pc + 1),
            by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt1⟩ :=
        step_apply ops prog hsup hw (d := dst.val) (l := l.val) (r := r.val)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by omega))
          (by simpa [compileInstr] using get_ins0_eq ops prog hsup hlt hins hop) pt _
          (eval_natBinOp_bv ops hop hW (hSim.hRegLt l) (hSim.hRegLt r) hev pt
            (hSim.hReg l) (hSim.hReg r))
      have hSim1 := simInv_setReg hSim hBound dst v (NatBinOp.eval_lt hev) (st.pc + 1) pt1
        (rd_wr_self ..) (fun a ha hd _ _ => rd_wr_ne _ _ (by omega) ha hd)
      obtain ⟨s, ptF, hsb, hrun, hT, hM⟩ := ih pt1 hSim1
      refine ⟨s + 1, ptF, by omega, ?_, hT, hM⟩
      rw [run_step_cons P sem _ _ s hs]; exact hrun
  | @loadMem dst ptr st stf k hget hptr hval hNext ih =>
      intro pt hSim
      have hlt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
      have hins : prog[st.pc] = .loadMem dst ptr := (List.getElem?_eq_some_iff.mp hget).2
      have hlt1 : st.pc + 1 < prog.length := by
        cases hNext <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1
      let addr := 2 ^ w - 1 - (20 + st.reg ptr)
      let pt1 := pt.write (BitVec.ofNat w 18) (BitVec.ofNat w addr)
      let pt2 := pt1.write (BitVec.ofNat w dst.val) (BitVec.ofNat w (st.mem (st.reg ptr)))
      have hs0 : P.step sem
          ⟨⟨slotPC st.pc, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
          .running ⟨⟨slotPC st.pc + 1,
            by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt1⟩ :=
        step_apply ops prog hsup hw (d := 18) (l := 17) (r := ptr.val)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by omega))
          (by simpa [compileInstr] using get_ins0_eq ops prog hsup hlt hins trivial) pt _
          (by rw [show addr = 2 ^ w - 21 - st.reg ptr by omega]
              exact eval_sub_step ops hsup.2.2.1 pt hSim.hSysBase (hSim.hReg ptr)
                (by omega) (by omega))
      have hs1 : P.step sem
          ⟨⟨slotPC st.pc + 1, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt1⟩ =
          .running ⟨⟨slotPC (st.pc + 1),
            by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt2⟩ := by
        have h := step_load ops prog hsup hw (d := dst.val) (p := 18)
          (idx := slotPC st.pc + 1) (nxt := slotPC (st.pc + 1))
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by decide))
          (by simpa [compileInstr] using
            get_ins_eq ops prog hsup hlt hins trivial 1 (by unfold slotStride; omega)) pt1
        rwa [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by omega),
          hSim.hMem (st.reg ptr) hptr] at h
      have hSim1 := simInv_setReg hSim hBound dst _ hval (st.pc + 1) pt2 (rd_wr_self ..)
        (fun a ha hd h18 _ => by
          rw [rd_wr_ne _ _ (by omega) ha hd, rd_wr_ne _ _ (by omega) ha h18])
      obtain ⟨s, ptF, hsb, hrun, hT, hM⟩ := ih pt2 hSim1
      refine ⟨s + 2, ptF, by omega, ?_, hT, hM⟩
      rw [run_step_cons P sem _ _ (s + 1) hs0, run_step_cons P sem _ _ s hs1]; exact hrun
  | @storeMem ptr src st stf k hget hptr hNext ih =>
      intro pt hSim
      have hlt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
      have hins : prog[st.pc] = .storeMem ptr src := (List.getElem?_eq_some_iff.mp hget).2
      have hlt1 : st.pc + 1 < prog.length := by
        cases hNext <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1
      let addr := 2 ^ w - 1 - (20 + st.reg ptr)
      let pt1 := pt.write (BitVec.ofNat w 18) (BitVec.ofNat w addr)
      let pt2 := pt1.write (BitVec.ofNat w addr) (BitVec.ofNat w (st.reg src))
      have hs0 : P.step sem
          ⟨⟨slotPC st.pc, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
          .running ⟨⟨slotPC st.pc + 1,
            by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt1⟩ :=
        step_apply ops prog hsup hw (d := 18) (l := 17) (r := ptr.val)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by omega))
          (by simpa [compileInstr] using get_ins0_eq ops prog hsup hlt hins trivial) pt _
          (by rw [show addr = 2 ^ w - 21 - st.reg ptr by omega]
              exact eval_sub_step ops hsup.2.2.1 pt hSim.hSysBase (hSim.hReg ptr)
                (by omega) (by omega))
      have hs1 : P.step sem
          ⟨⟨slotPC st.pc + 1, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt1⟩ =
          .running ⟨⟨slotPC (st.pc + 1),
            by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt2⟩ := by
        have h := step_store ops prog hsup hw (p := 18) (s := src.val)
          (idx := slotPC st.pc + 1) (nxt := slotPC (st.pc + 1))
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by omega))
          (by simpa [compileInstr] using
            get_ins_eq ops prog hsup hlt hins trivial 1 (by unfold slotStride; omega)) pt1
        rwa [rd_wr_self, rd_wr_ne _ _ (by omega) (by omega) (by omega), hSim.hReg src] at h
      have hKeep : ∀ a, a < 2 ^ w → a ≠ addr → a ≠ 18 →
          pt2.read (BitVec.ofNat w a) = pt.read (BitVec.ofNat w a) := fun a ha h1 h2 => by
        rw [rd_wr_ne _ _ (by omega) ha h1, rd_wr_ne _ _ (by omega) ha h2]
      have haddr : 20 ≤ addr ∧ addr < 2 ^ w - 20 := by dsimp only [addr]; omega
      let st1 : NatState :=
        { st with pc := st.pc + 1, mem := Function.update st.mem (st.reg ptr) (st.reg src) }
      have hSim1 : SimInv w W maxMem maxTape mid st1 pt2 :=
        ⟨fun r => by
           have := r.isLt
           rw [hKeep r.val (by omega) (by omega) (by omega)]; exact hSim.hReg r,
         hSim.hRegLt,
         by rw [hKeep 16 (by omega) (by omega) (by decide)]; exact hSim.hSysMax,
         by rw [hKeep 17 (by omega) (by omega) (by decide)]; exact hSim.hSysBase,
         fun a ha => by
           dsimp only [st1]
           by_cases hpa : a = st.reg ptr
           · subst hpa; simp [pt2, addr, rd_wr_self]
           · rw [Function.update_of_ne hpa,
               hKeep (2 ^ w - 1 - (20 + a)) (by omega) (by dsimp only [addr]; omega) (by omega)]
             exact hSim.hMem a ha,
         fun i hi => by
           rw [hKeep (2 ^ w - 1 - i) (by omega) (by omega) (by omega)]; exact hSim.hTapeLo i hi,
         fun i h1 h2 => by
           rw [hKeep i (by omega) (by dsimp only [addr]; omega) (by omega)]
           exact hSim.hTapeHi i h1 h2,
         fun i h1 h2 h3 => by
           rw [hKeep i (by omega) (by dsimp only [addr]; omega) (by omega)]
           exact hSim.hMid i h1 h2 h3,
         hSim.hHdr⟩
      obtain ⟨s, ptF, hsb, hrun, hT, hM⟩ := ih pt2 hSim1
      refine ⟨s + 2, ptF, by omega, ?_, hT, hM⟩
      rw [run_step_cons P sem _ _ (s + 1) hs0, run_step_cons P sem _ _ s hs1]; exact hrun
  | @loadTape dst ptr st stf k hget hptr hval hNext ih =>
      intro pt hSim
      have hlt1 : st.pc + 1 < prog.length := by
        cases hNext <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1
      obtain ⟨s1, pt1, hs1, hrun1, hSim1⟩ :=
        sim_loadTape_step ops prog hsup hw hBound hSim hget hptr hval hlt1
      obtain ⟨s2, ptF, hs2, hrun2, hT, hM⟩ := ih pt1 hSim1
      refine ⟨s1 + s2, ptF, by omega, ?_, hT, hM⟩
      rw [run_add P sem _ _ s1 s2 hrun1]; exact hrun2
  | @storeTape ptr src st stf k hget hptr3 hptr hNext ih =>
      intro pt hSim
      have hlt1 : st.pc + 1 < prog.length := by
        cases hNext <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1
      obtain ⟨s1, pt1, hs1, hrun1, hSim1⟩ :=
        sim_storeTape_step ops prog hsup hw hBound hSim hget hptr3 hptr hlt1
      obtain ⟨s2, ptF, hs2, hrun2, hT, hM⟩ := ih pt1 hSim1
      refine ⟨s1 + s2, ptF, by omega, ?_, hT, hM⟩
      rw [run_add P sem _ _ s1 s2 hrun1]; exact hrun2
  | @branchTrue l r t f st stf k hget heq hNext ih =>
      intro pt hSim
      have hlt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
      have hins : prog[st.pc] = .branchEq l r t f := (List.getElem?_eq_some_iff.mp hget).2
      have hltT : t < prog.length := by cases hNext <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1
      have hs : P.step sem
          ⟨⟨slotPC st.pc, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
          .running ⟨⟨slotPC t, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ :=
        step_equal ops prog hsup hw (l := l.val) (r := r.val) (nt := slotPC t) (nf := slotPC f)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by omega))
          (by simpa [compileInstr] using get_ins0_eq ops prog hsup hlt hins trivial)
          pt true (by rw [hSim.hReg l, hSim.hReg r, heq]; simp)
          (by simp only [↓reduceIte]; unfold totalPCs epiloguePC slotPC slotStride; omega)
      obtain ⟨s, ptF, hsb, hrun, hT, hM⟩ := ih pt ⟨hSim.hReg, hSim.hRegLt, hSim.hSysMax,
        hSim.hSysBase, hSim.hMem, hSim.hTapeLo, hSim.hTapeHi, hSim.hMid, hSim.hHdr⟩
      refine ⟨s + 1, ptF, by omega, ?_, hT, hM⟩
      rw [run_step_cons P sem _ _ s hs]; exact hrun
  | @branchFalse l r t f st stf k hget hne hNext ih =>
      intro pt hSim
      have hlt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
      have hins : prog[st.pc] = .branchEq l r t f := (List.getElem?_eq_some_iff.mp hget).2
      have hltF : f < prog.length := by cases hNext <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1
      have hs : P.step sem
          ⟨⟨slotPC st.pc, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
          .running ⟨⟨slotPC f, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ :=
        step_equal ops prog hsup hw (l := l.val) (r := r.val) (nt := slotPC t) (nf := slotPC f)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (small_lt_pow h6 (by omega)) (small_lt_pow h6 (by omega))
          (by simpa [compileInstr] using get_ins0_eq ops prog hsup hlt hins trivial)
          pt false (by rw [hSim.hReg l, hSim.hReg r]
                       exact decide_eq_false (bv_ne_of_lt (lt_of_lt_of_le (hSim.hRegLt l) hW)
                         (lt_of_lt_of_le (hSim.hRegLt r) hW) hne))
          (by simp only [Bool.false_eq_true, ↓reduceIte]
              unfold totalPCs epiloguePC slotPC slotStride; omega)
      obtain ⟨s, ptF, hsb, hrun, hT, hM⟩ := ih pt ⟨hSim.hReg, hSim.hRegLt, hSim.hSysMax,
        hSim.hSysBase, hSim.hMem, hSim.hTapeLo, hSim.hTapeHi, hSim.hMid, hSim.hHdr⟩
      refine ⟨s + 1, ptF, by omega, ?_, hT, hM⟩
      rw [run_step_cons P sem _ _ s hs]; exact hrun
  | @jump target st stf k hget hNext ih =>
      intro pt hSim
      have hlt : st.pc < prog.length := (List.getElem?_eq_some_iff.mp hget).1
      have hins : prog[st.pc] = .jump target := (List.getElem?_eq_some_iff.mp hget).2
      have hltT : target < prog.length := by
        cases hNext <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1
      have hs : P.step sem
          ⟨⟨slotPC st.pc, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ =
          .running ⟨⟨slotPC target, by unfold totalPCs epiloguePC slotPC slotStride; omega⟩, pt⟩ :=
        step_equal ops prog hsup hw (l := 0) (r := 0) (nt := slotPC target) (nf := slotPC target)
          (by unfold totalPCs epiloguePC slotPC slotStride; omega)
          (small_lt_pow h6 (by decide)) (small_lt_pow h6 (by decide))
          (by simpa [compileInstr] using get_ins0_eq ops prog hsup hlt hins trivial)
          pt true (by simp)
          (by simp only [↓reduceIte]; unfold totalPCs epiloguePC slotPC slotStride; omega)
      obtain ⟨s, ptF, hsb, hrun, hT, hM⟩ := ih pt ⟨hSim.hReg, hSim.hRegLt, hSim.hSysMax,
        hSim.hSysBase, hSim.hMem, hSim.hTapeLo, hSim.hTapeHi, hSim.hMid, hSim.hHdr⟩
      refine ⟨s + 1, ptF, by omega, ?_, hT, hM⟩
      rw [run_step_cons P sem _ _ s hs]; exact hrun

/-- **Pass 3 Framed Soundness with Arbitrary Initial Memory (`compileProgram_sound_frame_mem`):**
Generalizes `compileProgram_sound_frame` to any initial memory function `initMem`. -/
theorem compileProgram_sound_frame_mem (prog : NatProg) (hsup : prog.supported ops)
    {w W maxMem maxTape k : ℕ} (hw : natProgWidth prog ≤ w)
    (hTape3 : 3 ≤ maxTape) (hW1 : 1 ≤ W) (hW : W ≤ 2 ^ w)
    (hBound : maxTape + maxMem + 64 < 2 ^ w)
    (initTape initMem : ℕ → ℕ) (hHdr : initTape 0 = 1 ∧ initTape 1 = w ∧ initTape 2 = 0)
    (pt0 : Tape (BitVec w) (BitVec w))
    (hPtTape : ∀ i < maxTape, pt0.read (BitVec.ofNat w i) = BitVec.ofNat w (initTape i))
    (hPtLo : ∀ i, maxTape ≤ i → i < 20 → pt0.read (BitVec.ofNat w i) = 0)
    (hPtMem : ∀ a < maxMem,
      pt0.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = BitVec.ofNat w (initMem a))
    {stf : NatState}
    (hRun : NatRun prog W maxMem maxTape
      ⟨0, fun _ => 0, initMem, fun i => if i < maxTape then initTape i else 0⟩ stf k) :
    ∃ steps ptFinal,
      steps ≤ 6 * k + 300 ∧
      ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
        (wordRAM w ops).semantics steps
        ⟨(compileProgram ops prog hsup).init, pt0⟩ =
      .halted ⟨⟨epiloguePC prog.length + 24, by unfold totalPCs epilogueLen; omega⟩, ptFinal⟩ ∧
      (∀ i < maxTape, ptFinal.read (BitVec.ofNat w i) = BitVec.ofNat w (stf.tape i)) ∧
      (∀ i, maxTape ≤ i → 20 ≤ i → i + 20 + maxMem < 2 ^ w - 1 →
        ptFinal.read (BitVec.ofNat w i) = pt0.read (BitVec.ofNat w i)) := by
  obtain ⟨pt1, hPro, hSim⟩ :=
    prologue_sound ops prog hsup hw hTape3 hBound hW1 initTape initMem hHdr pt0 hPtTape hPtLo hPtMem
  obtain ⟨s, ptF, hs, hSimRun, hT, hM⟩ := natRun_sim ops prog hsup hw hW hBound hRun pt1 hSim
  refine ⟨188 + s, ptF, by omega, ?_, hT, hM⟩
  change ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
    (wordRAM w ops).semantics (188 + s)
    ⟨⟨0, by unfold totalPCs epiloguePC prologueLen; omega⟩, pt0⟩ = _
  rw [run_add _ _ _ _ 188 s hPro]
  exact hSimRun

/-- **Pass 3 Framed Soundness Theorem (`compileProgram_sound_frame`):**
Same as `compileProgram_sound`, additionally preserving every cell strictly between the tape
region `[0, maxTape)` and the downward memory region `[2^w - 1 - (20 + maxMem), 2^w)`. -/
theorem compileProgram_sound_frame (prog : NatProg) (hsup : prog.supported ops)
    {w W maxMem maxTape k : ℕ} (hw : natProgWidth prog ≤ w)
    (hTape3 : 3 ≤ maxTape) (hW1 : 1 ≤ W) (hW : W ≤ 2 ^ w)
    (hBound : maxTape + maxMem + 64 < 2 ^ w)
    (initTape : ℕ → ℕ) (hHdr : initTape 0 = 1 ∧ initTape 1 = w ∧ initTape 2 = 0)
    (pt0 : Tape (BitVec w) (BitVec w))
    (hPtTape : ∀ i < maxTape, pt0.read (BitVec.ofNat w i) = BitVec.ofNat w (initTape i))
    (hPtLo : ∀ i, maxTape ≤ i → i < 20 → pt0.read (BitVec.ofNat w i) = 0)
    (hPtMem : ∀ a < maxMem, pt0.read (BitVec.ofNat w (2 ^ w - 1 - (20 + a))) = 0)
    {stf : NatState}
    (hRun : NatRun prog W maxMem maxTape
      ⟨0, fun _ => 0, fun _ => 0, fun i => if i < maxTape then initTape i else 0⟩ stf k) :
    ∃ steps ptFinal,
      steps ≤ 6 * k + 300 ∧
      ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
        (wordRAM w ops).semantics steps
        ⟨(compileProgram ops prog hsup).init, pt0⟩ =
      .halted ⟨⟨epiloguePC prog.length + 24, by unfold totalPCs epilogueLen; omega⟩, ptFinal⟩ ∧
      (∀ i < maxTape, ptFinal.read (BitVec.ofNat w i) = BitVec.ofNat w (stf.tape i)) ∧
      (∀ i, maxTape ≤ i → 20 ≤ i → i + 20 + maxMem < 2 ^ w - 1 →
        ptFinal.read (BitVec.ofNat w i) = pt0.read (BitVec.ofNat w i)) :=
  compileProgram_sound_frame_mem ops prog hsup hw hTape3 hW1 hW hBound initTape (fun _ => 0)
    hHdr pt0 hPtTape hPtLo hPtMem hRun

/-- **Pass 3 Soundness Theorem (`compileProgram_sound`):**
Any `NatRun` starting at PC `0` with initial tape matching `initTape` (and `0` above `maxTape`)
executes on the compiled `w`-bit `wordRAM` in `≤ 6 * k + 300` steps and halts with exact final
tape on `[0, maxTape)`. -/
theorem compileProgram_sound (prog : NatProg) (hsup : prog.supported ops)
    {w W maxMem maxTape k : ℕ} (hw : natProgWidth prog ≤ w)
    (hTape3 : 3 ≤ maxTape) (hW1 : 1 ≤ W) (hW : W ≤ 2 ^ w)
    (hBound : maxTape + maxMem + 64 < 2 ^ w)
    (initTape : ℕ → ℕ) (hHdr : initTape 0 = 1 ∧ initTape 1 = w ∧ initTape 2 = 0)
    (pt0 : Tape (BitVec w) (BitVec w))
    (hPtTape : ∀ i < maxTape, pt0.read (BitVec.ofNat w i) = BitVec.ofNat w (initTape i))
    (hPtHi : ∀ i, maxTape ≤ i → i < 2 ^ w → pt0.read (BitVec.ofNat w i) = 0)
    {stf : NatState}
    (hRun : NatRun prog W maxMem maxTape
      ⟨0, fun _ => 0, fun _ => 0, fun i => if i < maxTape then initTape i else 0⟩ stf k) :
    ∃ steps ptFinal,
      steps ≤ 6 * k + 300 ∧
      ((compileProgram ops prog hsup).map (WordRAM.liftInstruction hw)).run
        (wordRAM w ops).semantics steps
        ⟨(compileProgram ops prog hsup).init, pt0⟩ =
      .halted ⟨⟨epiloguePC prog.length + 24, by unfold totalPCs epilogueLen; omega⟩, ptFinal⟩ ∧
      (∀ i < maxTape, ptFinal.read (BitVec.ofNat w i) = BitVec.ofNat w (stf.tape i)) := by
  have h6 : 6 ≤ natProgWidth prog := natProgWidth_ge_six prog
  have hpow : 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans h6 hw)
  obtain ⟨steps, ptFinal, hs, hrun, hT, _⟩ :=
    compileProgram_sound_frame ops prog hsup hw hTape3 hW1 hW hBound initTape hHdr pt0
      hPtTape (fun i h1 h2 => hPtHi i h1 (by omega))
      (fun a ha => hPtHi (2 ^ w - 1 - (20 + a)) (by omega) (by omega)) hRun
  exact ⟨steps, ptFinal, hs, hrun, hT⟩

end Compile

end Formalgo.Lib.IR
