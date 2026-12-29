import Formalgo.Lib.IR.BlockMach

/-!
# Pass 1: Structured `AlgoIR` to Stack-Frame CFG Machine (`Formalgo/Lib/IR/Pass1Frame`)

LLM-generated; not checked by a human.

Compiles structured `AlgoIR.Prog` into the flat stack-frame CFG machine `BlockProg`
(`Formalgo.Lib.IR.BlockMach`) with a single uniform call-frame size `F := progFrameSize prog`:
- Locals of `main` and every procedure live in slots `< progBaseLocals prog`.
- Expression-evaluation temporaries and call-argument staging slots live in
  `[progBaseLocals prog, progFrameSize prog)`, leaving all local variables untouched while
  evaluating subexpressions.
- Every call frame (`initFrame` and every `BlockInstr.callFrame`) has the exact same size
  `progFrameSize prog`, simplifying downstream lowering in Pass 2.

Main exports:
- `progFrameSize`, `compileBlock`, `compileBlockStepFactor`
- `BlockInstr.wfFrame`, `compileBlock_wfFrame`
- `compileBlock_usesMulDiv`
- `BlockInstr.wfTargets`, `compileBlock_retTable_lt`, `compileBlock_targets_lt`
- `compileBlock_sound`
-/

namespace Formalgo.Lib.IR

/-! ## Section 1: Static Frame Sizing, Code Lengths, and Step Bounds -/

private theorem foldl_max_ge_init {α : Type*} (f : α → ℕ) (xs : List α) (init : ℕ) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons a rest ih => exact le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_ge_mem {α : Type*} (f : α → ℕ) (xs : List α) (init : ℕ)
    {a : α} (ha : a ∈ xs) :
    f a ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => cases ha
  | cons b rest ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_trans (Nat.le_max_right _ _) (foldl_max_ge_init f rest _)
      · exact ih _ ha

private theorem list_getD_eq_getElem {α : Type*} (xs : List α) (i : ℕ) (d : α)
    (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, hi]

/-- Number of temporary frame slots needed to evaluate `e` starting at slot `tmp`. -/
def Expr.scratchSlots : Expr → ℕ
  | .lit _ | .var _ => 1
  | .bin _ e₁ e₂ => max e₁.scratchSlots (1 + e₂.scratchSlots)

/-- Number of temporary frame slots needed to evaluate `es` into consecutive slots. -/
def exprsScratchSlots : List Expr → ℕ
  | [] => 0
  | e :: rest => max e.scratchSlots (1 + exprsScratchSlots rest)

/-- Number of temporary frame slots needed above `baseLocals` to execute `s`. -/
def Stmt.scratchSlots : Stmt → ℕ
  | .skip | .readIn _ => 0
  | .seq s₁ s₂ => max s₁.scratchSlots s₂.scratchSlots
  | .setVar _ e | .lenOf _ e | .writeOut e => e.scratchSlots
  | .alloc _ e₁ e₂ | .load _ e₁ e₂ => max e₁.scratchSlots (1 + e₂.scratchSlots)
  | .store e₁ e₂ e₃ =>
      max e₁.scratchSlots (max (1 + e₂.scratchSlots) (2 + e₃.scratchSlots))
  | .ifThenElse c t f => max c.scratchSlots (max t.scratchSlots f.scratchSlots)
  | .whileLoop c b => max c.scratchSlots b.scratchSlots
  | .call _ _ args => exprsScratchSlots args
  | .withArena b => b.scratchSlots

theorem Expr.scratchSlots_pos (e : Expr) : 1 ≤ e.scratchSlots := by
  cases e with
  | lit _ | var _ => simp [Expr.scratchSlots]
  | bin _ _ _ => simp [Expr.scratchSlots]; omega

theorem exprsScratchSlots_ge_length (es : List Expr) : es.length ≤ exprsScratchSlots es := by
  induction es with
  | nil => simp [exprsScratchSlots]
  | cons e rest ih =>
      simp only [List.length_cons, exprsScratchSlots]
      omega

/-- Maximum number of local variable slots across `main` and every procedure in `prog`. -/
def progBaseLocals (prog : Prog) : ℕ :=
  max prog.mainLocals (prog.procs.foldl (fun acc pr => max acc pr.numLocals) 0)

/-- Maximum number of scratch slots across `main` and every procedure body in `prog`. -/
def progScratchSlots (prog : Prog) : ℕ :=
  max prog.main.scratchSlots
    (prog.procs.foldl (fun acc pr => max acc pr.body.scratchSlots) 0)

/-- Uniform compile-time call-frame size (`≥ 1`) used for `main` and all procedures. -/
def progFrameSize (prog : Prog) : ℕ :=
  max 1 (progBaseLocals prog + progScratchSlots prog)

theorem progBaseLocals_ge_main (prog : Prog) : prog.mainLocals ≤ progBaseLocals prog :=
  Nat.le_max_left _ _

theorem progBaseLocals_ge_proc (prog : Prog) {pr : Proc} (hpr : pr ∈ prog.procs) :
    pr.numLocals ≤ progBaseLocals prog :=
  le_trans (foldl_max_ge_mem Proc.numLocals prog.procs 0 hpr) (Nat.le_max_right _ _)

theorem progScratchSlots_ge_main (prog : Prog) :
    prog.main.scratchSlots ≤ progScratchSlots prog :=
  Nat.le_max_left _ _

theorem progScratchSlots_ge_proc (prog : Prog) {pr : Proc} (hpr : pr ∈ prog.procs) :
    pr.body.scratchSlots ≤ progScratchSlots prog :=
  le_trans (foldl_max_ge_mem (fun p => p.body.scratchSlots) prog.procs 0 hpr)
    (Nat.le_max_right _ _)

theorem progFrameSize_pos (prog : Prog) : 1 ≤ progFrameSize prog :=
  Nat.le_max_left _ _

theorem progBaseLocals_add_scratch_le_frameSize (prog : Prog) :
    progBaseLocals prog + progScratchSlots prog ≤ progFrameSize prog :=
  Nat.le_max_right _ _

/-- Exact number of `BlockInstr`s emitted for an expression. -/
def Expr.codeLen : Expr → ℕ
  | .lit _ | .var _ => 1
  | .bin _ e₁ e₂ => e₁.codeLen + e₂.codeLen + 1

/-- Exact number of `BlockInstr`s emitted for a list of expressions. -/
def exprsCodeLen : List Expr → ℕ
  | [] => 0
  | e :: rest => e.codeLen + exprsCodeLen rest

/-- Exact number of `BlockInstr`s emitted for a statement. -/
def Stmt.codeLen : Stmt → ℕ
  | .skip => 0
  | .seq s₁ s₂ => s₁.codeLen + s₂.codeLen
  | .setVar _ e => e.codeLen + 1
  | .alloc _ e₁ e₂ => e₁.codeLen + e₂.codeLen + 1
  | .load _ e₁ e₂ => e₁.codeLen + e₂.codeLen + 1
  | .store e₁ e₂ e₃ => e₁.codeLen + e₂.codeLen + e₃.codeLen + 1
  | .lenOf _ e => e.codeLen + 1
  | .ifThenElse c t f => c.codeLen + 1 + t.codeLen + 1 + f.codeLen
  | .whileLoop c b => c.codeLen + 1 + b.codeLen + 1
  | .call _ _ args => exprsCodeLen args + 2
  | .withArena b => 1 + b.codeLen + 1
  | .readIn _ => 1
  | .writeOut e => e.codeLen + 1

/-- Static per-`Exec`-step overhead bound for a statement. -/
def Stmt.maxStepOverhead : Stmt → ℕ
  | .skip => 0
  | .seq s₁ s₂ => max s₁.maxStepOverhead s₂.maxStepOverhead
  | .setVar _ e => e.codeLen + 1
  | .alloc _ e₁ e₂ => e₁.codeLen + e₂.codeLen + 1
  | .load _ e₁ e₂ => e₁.codeLen + e₂.codeLen + 1
  | .store e₁ e₂ e₃ => e₁.codeLen + e₂.codeLen + e₃.codeLen + 1
  | .lenOf _ e => e.codeLen + 1
  | .ifThenElse c t f => max (c.codeLen + 2) (max t.maxStepOverhead f.maxStepOverhead)
  | .whileLoop c b => max (c.codeLen + 2) b.maxStepOverhead
  | .call _ _ args => exprsCodeLen args + 3
  | .withArena b => max 2 b.maxStepOverhead
  | .readIn _ => 1
  | .writeOut e => e.codeLen + 1

/-- Static multiplicative step overhead factor of `compileBlock prog`. -/
def compileBlockStepFactor (prog : Prog) : ℕ :=
  max 1 (max prog.main.maxStepOverhead
    (prog.procs.foldl (fun acc pr => max acc pr.body.maxStepOverhead) 0))

theorem compileBlockStepFactor_pos (prog : Prog) : 1 ≤ compileBlockStepFactor prog :=
  Nat.le_max_left _ _

theorem compileBlockStepFactor_ge_main (prog : Prog) :
    prog.main.maxStepOverhead ≤ compileBlockStepFactor prog :=
  le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem compileBlockStepFactor_ge_proc (prog : Prog) {pr : Proc} (hpr : pr ∈ prog.procs) :
    pr.body.maxStepOverhead ≤ compileBlockStepFactor prog :=
  le_trans (foldl_max_ge_mem (fun p => p.body.maxStepOverhead) prog.procs 0 hpr)
    (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-! ## Section 2: Compiler -/

/-- Compile a pure expression `e`, storing its value into frame slot `tmp` and using only
scratch slots `≥ tmp`. -/
def compileExpr (e : Expr) (tmp : ℕ) : List BlockInstr :=
  match e with
  | .lit n => [.setConst tmp n]
  | .var x => [.copy tmp x]
  | .bin op e₁ e₂ =>
      compileExpr e₁ tmp ++ compileExpr e₂ (tmp + 1) ++ [.bin op tmp tmp (tmp + 1)]

/-- Compile a list of expressions into consecutive frame slots `base, base + 1, ...`. -/
def compileExprs (es : List Expr) (base : ℕ) : List BlockInstr :=
  match es with
  | [] => []
  | e :: rest => compileExpr e base ++ compileExprs rest (base + 1)

/-- Entry PCs of a list of procedures laid out consecutively starting at `pc`. -/
def procEntryPCsAux (pc : ℕ) : List Proc → List ℕ
  | [] => []
  | pr :: rest => pc :: procEntryPCsAux (pc + pr.body.codeLen + 1) rest

/-- Entry PCs of `prog.procs` in the compiled `BlockProg`. -/
def procEntryPCs (prog : Prog) : List ℕ :=
  procEntryPCsAux (prog.main.codeLen + 1) prog.procs

/-- Static read-only compilation environment shared across `main` and all procedures. -/
structure CompileEnv where
  baseLocals : ℕ
  frameSize : ℕ
  procParams : List (List Var)
  procEntries : List ℕ
  deriving DecidableEq, Repr

/-- Compile a structured statement starting at absolute `pc`, threading `retTable`. -/
def compileStmt (env : CompileEnv) (s : Stmt) (pc : ℕ) (rt : List ℕ) :
    List BlockInstr × List ℕ :=
  match s with
  | .skip => ([], rt)
  | .seq s₁ s₂ =>
      let (c₁, rt₁) := compileStmt env s₁ pc rt
      let (c₂, rt₂) := compileStmt env s₂ (pc + c₁.length) rt₁
      (c₁ ++ c₂, rt₂)
  | .setVar dst e =>
      (compileExpr e env.baseLocals ++ [.copy dst env.baseLocals], rt)
  | .alloc dst lenE initE =>
      (compileExpr lenE env.baseLocals ++
       compileExpr initE (env.baseLocals + 1) ++
       [.alloc dst env.baseLocals (env.baseLocals + 1)], rt)
  | .load dst blkE idxE =>
      (compileExpr blkE env.baseLocals ++
       compileExpr idxE (env.baseLocals + 1) ++
       [.load dst env.baseLocals (env.baseLocals + 1)], rt)
  | .store blkE idxE valE =>
      (compileExpr blkE env.baseLocals ++
       compileExpr idxE (env.baseLocals + 1) ++
       compileExpr valE (env.baseLocals + 2) ++
       [.store env.baseLocals (env.baseLocals + 1) (env.baseLocals + 2)], rt)
  | .lenOf dst blkE =>
      (compileExpr blkE env.baseLocals ++ [.lenOf dst env.baseLocals], rt)
  | .ifThenElse c t f =>
      let cCode := compileExpr c env.baseLocals
      let tStart := pc + cCode.length + 1
      let (tCode, rt₁) := compileStmt env t tStart rt
      let fStart := tStart + tCode.length + 1
      let (fCode, rt₂) := compileStmt env f fStart rt₁
      let exitPC := fStart + fCode.length
      (cCode ++ [.branchNZ env.baseLocals tStart fStart] ++ tCode ++ [.jump exitPC] ++ fCode, rt₂)
  | .whileLoop c body =>
      let cCode := compileExpr c env.baseLocals
      let bodyStart := pc + cCode.length + 1
      let (bCode, rt₁) := compileStmt env body bodyStart rt
      let exitPC := bodyStart + bCode.length + 1
      (cCode ++ [.branchNZ env.baseLocals bodyStart exitPC] ++ bCode ++ [.jump pc], rt₁)
  | .call rets fn args =>
      let aCode := compileExprs args env.baseLocals
      let afterPC := pc + aCode.length + 1
      let retSite := rt.length
      let argSlots := (List.range args.length).map (env.baseLocals + ·)
      let params := env.procParams.getD fn []
      let calleePC := env.procEntries.getD fn 0
      (aCode ++ [.callFrame argSlots params env.frameSize retSite calleePC, .recvRets rets],
       rt ++ [afterPC])
  | .withArena body =>
      let (bCode, rt₁) := compileStmt env body (pc + 1) rt
      ([.enterArena] ++ bCode ++ [.exitArena], rt₁)
  | .readIn dst =>
      ([.readIn dst], rt)
  | .writeOut valE =>
      (compileExpr valE env.baseLocals ++ [.writeOut env.baseLocals], rt)

/-- Compile a list of procedures laid out consecutively starting at `pc`. -/
def compileProcs (env : CompileEnv) (procs : List Proc) (pc : ℕ) (rt : List ℕ) :
    List BlockInstr × List ℕ :=
  match procs with
  | [] => ([], rt)
  | pr :: rest =>
      let (bCode, rt₁) := compileStmt env pr.body pc rt
      let prCode := bCode ++ [.retFrame pr.returns]
      let (restCode, rt₂) := compileProcs env rest (pc + prCode.length) rt₁
      (prCode ++ restCode, rt₂)

/-- Build the static `CompileEnv` for `prog`. -/
def mkCompileEnv (prog : Prog) : CompileEnv :=
  { baseLocals := progBaseLocals prog
    frameSize := progFrameSize prog
    procParams := prog.procs.map Proc.params
    procEntries := procEntryPCs prog }

/-- Pass 1 compiler: compiles a structured `AlgoIR.Prog` into a flat `BlockProg`. -/
def compileBlock (prog : Prog) : BlockProg :=
  let env := mkCompileEnv prog
  let (mainCode, rt₁) := compileStmt env prog.main 0 []
  let mainSeg := mainCode ++ [.halt]
  let (procsCode, rt₂) := compileProcs env prog.procs mainSeg.length rt₁
  { code := mainSeg ++ procsCode
    initFrame := progFrameSize prog
    retTable := rt₂ }

/-! ## Section 3: Length, Prefix, and Code-Embedding Lemmas -/

theorem compileExpr_length (e : Expr) (tmp : ℕ) :
    (compileExpr e tmp).length = e.codeLen := by
  induction e generalizing tmp with
  | lit _ => rfl
  | var _ => rfl
  | bin op e₁ e₂ ih₁ ih₂ =>
      simp only [compileExpr, Expr.codeLen, List.length_append, List.length_singleton, ih₁, ih₂]

theorem compileExprs_length (es : List Expr) (base : ℕ) :
    (compileExprs es base).length = exprsCodeLen es := by
  induction es generalizing base with
  | nil => rfl
  | cons e rest ih =>
      simp [compileExprs, exprsCodeLen, compileExpr_length, ih]

theorem compileStmt_length (env : CompileEnv) (s : Stmt) (pc : ℕ) (rt : List ℕ) :
    (compileStmt env s pc rt).1.length = s.codeLen := by
  induction s generalizing pc rt with
  | skip => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
      simp only [compileStmt, Stmt.codeLen, List.length_append, ih₁, ih₂]
  | setVar _ e =>
      simp [compileStmt, Stmt.codeLen, compileExpr_length]
  | alloc _ e₁ e₂ =>
      simp only [compileStmt, Stmt.codeLen, List.length_append, List.length_singleton,
        compileExpr_length]
  | load _ e₁ e₂ =>
      simp only [compileStmt, Stmt.codeLen, List.length_append, List.length_singleton,
        compileExpr_length]
  | store e₁ e₂ e₃ =>
      simp only [compileStmt, Stmt.codeLen, List.length_append, List.length_singleton,
        compileExpr_length]
  | lenOf _ e =>
      simp [compileStmt, Stmt.codeLen, compileExpr_length]
  | ifThenElse c t f iht ihf =>
      simp only [compileStmt, Stmt.codeLen, List.length_append, List.length_singleton,
        compileExpr_length, iht, ihf]
  | whileLoop c b ihb =>
      simp only [compileStmt, Stmt.codeLen, List.length_append, List.length_singleton,
        compileExpr_length, ihb]
  | call _ _ args =>
      simp [compileStmt, Stmt.codeLen, compileExprs_length]
  | withArena b ihb =>
      simp only [compileStmt, Stmt.codeLen, List.length_append, List.length_singleton, ihb]
  | readIn _ => rfl
  | writeOut e =>
      simp [compileStmt, Stmt.codeLen, compileExpr_length]

theorem compileStmt_retTable_prefix (env : CompileEnv) (s : Stmt) (pc : ℕ) (rt : List ℕ) :
    rt <+: (compileStmt env s pc rt).2 := by
  induction s generalizing pc rt with
  | skip | setVar _ _ | alloc _ _ _ | load _ _ _ | store _ _ _
  | lenOf _ _ | readIn _ | writeOut _ =>
      exact List.prefix_refl _
  | seq s₁ s₂ ih₁ ih₂ =>
      dsimp only [compileStmt]
      exact (ih₁ pc rt).trans (ih₂ _ _)
  | ifThenElse c t f iht ihf =>
      dsimp only [compileStmt]
      exact (iht _ rt).trans (ihf _ _)
  | whileLoop c b ihb =>
      dsimp only [compileStmt]
      exact ihb _ rt
  | call rets fn args =>
      dsimp only [compileStmt]
      exact List.prefix_append rt _
  | withArena b ihb =>
      dsimp only [compileStmt]
      exact ihb _ rt

theorem compileProcs_retTable_prefix (env : CompileEnv) (procs : List Proc) (pc : ℕ)
    (rt : List ℕ) :
    rt <+: (compileProcs env procs pc rt).2 := by
  induction procs generalizing pc rt with
  | nil => exact List.prefix_refl _
  | cons pr rest ih =>
      dsimp only [compileProcs]
      exact (compileStmt_retTable_prefix env pr.body pc rt).trans (ih _ _)

theorem procEntryPCsAux_length (pc : ℕ) (procs : List Proc) :
    (procEntryPCsAux pc procs).length = procs.length := by
  induction procs generalizing pc with
  | nil => rfl
  | cons pr rest ih => simp [procEntryPCsAux, ih]

theorem procEntryPCs_length (prog : Prog) : (procEntryPCs prog).length = prog.procs.length :=
  procEntryPCsAux_length _ _

theorem procEntryPCsAux_lt_end (env : CompileEnv) (pc : ℕ) (procs : List Proc) (rt : List ℕ)
    (fn : ℕ) (hfn : fn < procs.length) :
    (procEntryPCsAux pc procs)[fn]'(by rw [procEntryPCsAux_length]; exact hfn) <
      pc + (compileProcs env procs pc rt).1.length := by
  induction procs generalizing pc rt fn with
  | nil => cases hfn
  | cons pr rest ih =>
      dsimp only [procEntryPCsAux, compileProcs]
      cases fn with
      | zero =>
          simp only [List.getElem_cons_zero, List.length_append, List.length_singleton,
            compileStmt_length]
          omega
      | succ k =>
          have hk : k < rest.length := Nat.lt_of_succ_lt_succ hfn
          have hrec := ih (pc + pr.body.codeLen + 1) (compileStmt env pr.body pc rt).2 k hk
          simp only [List.getElem_cons_succ, List.length_append, List.length_singleton,
            compileStmt_length] at hrec ⊢
          have heq : pc + (pr.body.codeLen + 1) = pc + pr.body.codeLen + 1 := by omega
          rw [heq]
          omega

/-- `CodeAt code pc seg` holds when `seg` appears verbatim in `code` starting at `pc`. -/
def CodeAt (code : List BlockInstr) (pc : ℕ) (seg : List BlockInstr) : Prop :=
  ∀ i (hi : i < seg.length), code[pc + i]? = some seg[i]

theorem CodeAt.refl (seg : List BlockInstr) : CodeAt seg 0 seg := by
  intro i hi
  simp [hi]

theorem CodeAt.head {code : List BlockInstr} {pc : ℕ} {ins : BlockInstr} {seg : List BlockInstr}
    (h : CodeAt code pc (ins :: seg)) :
    code[pc]? = some ins := by
  have h0 := h 0 (by simp)
  simpa using h0

theorem CodeAt.singleton {code : List BlockInstr} {pc : ℕ} {ins : BlockInstr}
    (h : CodeAt code pc [ins]) :
    code[pc]? = some ins :=
  h.head

theorem CodeAt.append_left {code : List BlockInstr} {pc : ℕ} {seg₁ seg₂ : List BlockInstr}
    (h : CodeAt code pc (seg₁ ++ seg₂)) :
    CodeAt code pc seg₁ := by
  intro i hi
  have hlt : i < (seg₁ ++ seg₂).length := by simp; omega
  have hi' := h i hlt
  rw [List.getElem_append_left hi] at hi'
  exact hi'

theorem CodeAt.append_right {code : List BlockInstr} {pc : ℕ} {seg₁ seg₂ : List BlockInstr}
    (h : CodeAt code pc (seg₁ ++ seg₂)) :
    CodeAt code (pc + seg₁.length) seg₂ := by
  intro i hi
  have hlt : seg₁.length + i < (seg₁ ++ seg₂).length := by simp; omega
  have hi' := h (seg₁.length + i) hlt
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at hi'
  have hsub : seg₁.length + i - seg₁.length = i := by omega
  have hadd : pc + (seg₁.length + i) = pc + seg₁.length + i := by omega
  simpa [hsub, hadd] using hi'

theorem prefix_getElem?_eq {α : Type*} {xs ys : List α} (h : xs <+: ys)
    {i : ℕ} (hi : i < xs.length) :
    ys[i]? = some xs[i] := by
  rcases h with ⟨suf, rfl⟩
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem compileProcs_lookup (env : CompileEnv) (fullCode : List BlockInstr) (fullRT : List ℕ)
    (procs : List Proc) (pc : ℕ) (rt : List ℕ)
    (hcode : CodeAt fullCode pc (compileProcs env procs pc rt).1)
    (hrt : (compileProcs env procs pc rt).2 <+: fullRT)
    (fn : ℕ) (hfn : fn < procs.length) :
    ∃ rt_before,
      let pr := procs[fn]
      let entryPC := (procEntryPCsAux pc procs)[fn]'(by rw [procEntryPCsAux_length]; exact hfn)
      CodeAt fullCode entryPC (compileStmt env pr.body entryPC rt_before).1 ∧
      fullCode[entryPC + pr.body.codeLen]? = some (.retFrame pr.returns) ∧
      (compileStmt env pr.body entryPC rt_before).2 <+: fullRT := by
  induction procs generalizing pc rt fn with
  | nil => cases hfn
  | cons pr rest ih =>
      dsimp only [compileProcs] at hcode hrt
      have hprCode := hcode.append_left
      have hrestCode := hcode.append_right
      cases fn with
      | zero =>
          refine ⟨rt, ?_, ?_, ?_⟩
          · exact hprCode.append_left
          · have hret := hprCode.append_right.singleton
            rw [compileStmt_length] at hret
            exact hret
          · exact (compileProcs_retTable_prefix env rest _ _).trans hrt
      | succ k =>
          have hk : k < rest.length := Nat.lt_of_succ_lt_succ hfn
          have hlen : ((compileStmt env pr.body pc rt).1 ++
              [BlockInstr.retFrame pr.returns]).length = pr.body.codeLen + 1 := by
            simp [compileStmt_length]
          have hpc : pc +
              ((compileStmt env pr.body pc rt).1 ++ [BlockInstr.retFrame pr.returns]).length =
              pc + pr.body.codeLen + 1 := by
            rw [hlen]; omega
          rw [hpc] at hrestCode
          have hrt' : (compileProcs env rest (pc + pr.body.codeLen + 1)
              (compileStmt env pr.body pc rt).2).2 <+: fullRT := by
            rw [← hpc]
            exact hrt
          exact ih (pc + pr.body.codeLen + 1) (compileStmt env pr.body pc rt).2 hrestCode hrt' k hk

/-! ## Section 4: Static Well-Formedness Properties -/

/-- Every local slot referenced by `ins` is `< F`, and every `callFrame` uses uniform size `F`. -/
def BlockInstr.wfFrame (F : ℕ) : BlockInstr → Prop
  | .setConst dst _ => dst < F
  | .copy dst src => dst < F ∧ src < F
  | .bin _ dst l r => dst < F ∧ l < F ∧ r < F
  | .alloc dst lenS initS => dst < F ∧ lenS < F ∧ initS < F
  | .load dst blkS idxS => dst < F ∧ blkS < F ∧ idxS < F
  | .store blkS idxS valS => blkS < F ∧ idxS < F ∧ valS < F
  | .lenOf dst blkS => dst < F ∧ blkS < F
  | .branchNZ condS _ _ => condS < F
  | .jump _ => True
  | .callFrame argSrcs argDsts calleeFrame _ _ =>
      calleeFrame = F ∧ (∀ s ∈ argSrcs, s < F) ∧ (∀ d ∈ argDsts, d < F)
  | .retFrame retSrcs => ∀ s ∈ retSrcs, s < F
  | .recvRets dsts => ∀ d ∈ dsts, d < F
  | .enterArena | .exitArena | .halt => True
  | .readIn dst => dst < F
  | .writeOut src => src < F

theorem compileExpr_wfFrame {baseLocals F : ℕ} {e : Expr} {tmp : ℕ}
    (hvar : e.maxVar ≤ baseLocals)
    (hbase : baseLocals ≤ tmp)
    (htmp : tmp + e.scratchSlots ≤ F) :
    ∀ ins ∈ compileExpr e tmp, ins.wfFrame F := by
  induction e generalizing tmp with
  | lit n =>
      intro ins hins
      simp only [compileExpr, List.mem_singleton] at hins
      subst hins
      simp only [BlockInstr.wfFrame]
      simp only [Expr.scratchSlots] at htmp
      omega
  | var x =>
      intro ins hins
      simp only [compileExpr, List.mem_singleton] at hins
      subst hins
      simp only [BlockInstr.wfFrame]
      simp only [Expr.maxVar] at hvar
      simp only [Expr.scratchSlots] at htmp
      omega
  | bin op e₁ e₂ ih₁ ih₂ =>
      simp only [Expr.maxVar, Nat.max_le] at hvar
      simp only [Expr.scratchSlots] at htmp
      intro ins hins
      simp only [compileExpr, List.mem_append, List.mem_singleton] at hins
      rcases hins with (h | h) | rfl
      · exact ih₁ hvar.1 hbase (by omega) ins h
      · exact ih₂ hvar.2 (by omega) (by omega) ins h
      · have hpos := e₂.scratchSlots_pos
        simp only [BlockInstr.wfFrame]
        omega

theorem compileExprs_wfFrame {baseLocals F : ℕ} {es : List Expr} {base : ℕ}
    (hvar : ∀ e ∈ es, e.maxVar ≤ baseLocals)
    (hbase : baseLocals ≤ base)
    (htmp : base + exprsScratchSlots es ≤ F) :
    ∀ ins ∈ compileExprs es base, ins.wfFrame F := by
  induction es generalizing base with
  | nil =>
      intro ins hins
      cases hins
  | cons e rest ih =>
      simp only [exprsScratchSlots] at htmp
      intro ins hins
      simp only [compileExprs, List.mem_append] at hins
      rcases hins with h | h
      · exact compileExpr_wfFrame (hvar e List.mem_cons_self) hbase (by omega) ins h
      · exact ih (fun e' he' => hvar e' (List.mem_cons_of_mem _ he'))
          (by omega) (by omega) ins h

theorem compileStmt_wfFrame {env : CompileEnv} {procs : List Proc} {s : Stmt}
    {pc : ℕ} {rt : List ℕ}
    (hparams : env.procParams = procs.map Proc.params)
    (hprocs : ∀ pr ∈ procs, pr.wfVars ∧ pr.numLocals ≤ env.baseLocals)
    (hbase : env.baseLocals ≤ env.frameSize)
    (hvar : s.maxVar ≤ env.baseLocals)
    (hscr : env.baseLocals + s.scratchSlots ≤ env.frameSize)
    (hcalls : s.wfCalls procs) :
    ∀ ins ∈ (compileStmt env s pc rt).1, ins.wfFrame env.frameSize := by
  induction s generalizing pc rt with
  | skip =>
      intro ins hins
      cases hins
  | seq s₁ s₂ ih₁ ih₂ =>
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      rcases hcalls with ⟨hc₁, hc₂⟩
      intro ins hins
      dsimp only [compileStmt] at hins
      rcases List.mem_append.mp hins with h | h
      · exact ih₁ hvar.1 (by omega) hc₁ ins h
      · exact ih₂ hvar.2 (by omega) hc₂ ins h
  | setVar dst e =>
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      intro ins hins
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      rcases hins with h | rfl
      · exact compileExpr_wfFrame hvar.2 le_rfl hscr ins h
      · have hpos := e.scratchSlots_pos
        simp only [BlockInstr.wfFrame]
        omega
  | alloc dst e₁ e₂ =>
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      intro ins hins
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      rcases hins with (h | h) | rfl
      · exact compileExpr_wfFrame hvar.2.1 le_rfl (by omega) ins h
      · exact compileExpr_wfFrame hvar.2.2 (by omega) (by omega) ins h
      · have hpos := e₂.scratchSlots_pos
        simp only [BlockInstr.wfFrame]
        omega
  | load dst e₁ e₂ =>
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      intro ins hins
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      rcases hins with (h | h) | rfl
      · exact compileExpr_wfFrame hvar.2.1 le_rfl (by omega) ins h
      · exact compileExpr_wfFrame hvar.2.2 (by omega) (by omega) ins h
      · have hpos := e₂.scratchSlots_pos
        simp only [BlockInstr.wfFrame]
        omega
  | store e₁ e₂ e₃ =>
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      intro ins hins
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      rcases hins with ((h | h) | h) | rfl
      · exact compileExpr_wfFrame hvar.1 le_rfl (by omega) ins h
      · exact compileExpr_wfFrame hvar.2.1 (by omega) (by omega) ins h
      · exact compileExpr_wfFrame hvar.2.2 (by omega) (by omega) ins h
      · have hpos := e₃.scratchSlots_pos
        simp only [BlockInstr.wfFrame]
        omega
  | lenOf dst e =>
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      intro ins hins
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      rcases hins with h | rfl
      · exact compileExpr_wfFrame hvar.2 le_rfl hscr ins h
      · have hpos := e.scratchSlots_pos
        simp only [BlockInstr.wfFrame]
        omega
  | ifThenElse c t f iht ihf =>
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      rcases hcalls with ⟨hct, hcf⟩
      intro ins hins
      dsimp only [compileStmt] at hins
      simp only [List.mem_append, List.mem_singleton] at hins
      rcases hins with (((h | rfl) | h) | rfl) | h
      · exact compileExpr_wfFrame hvar.1 le_rfl (by omega) ins h
      · have hpos := c.scratchSlots_pos
        simp only [BlockInstr.wfFrame]
        omega
      · exact iht hvar.2.1 (by omega) hct ins h
      · trivial
      · exact ihf hvar.2.2 (by omega) hcf ins h
  | whileLoop c b ihb =>
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      intro ins hins
      dsimp only [compileStmt] at hins
      simp only [List.mem_append, List.mem_singleton] at hins
      rcases hins with ((h | rfl) | h) | rfl
      · exact compileExpr_wfFrame hvar.1 le_rfl (by omega) ins h
      · have hpos := c.scratchSlots_pos
        simp only [BlockInstr.wfFrame]
        omega
      · exact ihb hvar.2 (by omega) hcalls ins h
      · trivial
  | call rets fn args =>
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      rcases hcalls with ⟨hfn, _, _⟩
      intro ins hins
      dsimp only [compileStmt] at hins
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hins
      rcases hins with h | rfl | rfl
      · apply compileExprs_wfFrame _ le_rfl hscr ins h
        intro e he
        exact le_trans (foldl_max_ge_mem Expr.maxVar args 0 he) hvar.2
      · refine ⟨rfl, ?_, ?_⟩
        · intro s hs
          simp only [List.mem_map, List.mem_range] at hs
          rcases hs with ⟨i, hi, rfl⟩
          have hlen := exprsScratchSlots_ge_length args
          omega
        · intro d hd
          rw [hparams] at hd
          have hfn' : fn < (procs.map Proc.params).length := by simp [hfn]
          rw [list_getD_eq_getElem _ _ _ hfn', List.getElem_map] at hd
          have hpr := hprocs procs[fn] (List.getElem_mem hfn)
          have hlt : (d : ℕ) < procs[fn].numLocals := hpr.1.2.1 d hd
          have hloc := hpr.2
          omega
      · intro d hd
        have hlt := foldl_max_ge_mem (fun v => v + 1) rets 0 hd
        omega
  | withArena b ihb =>
      simp only [Stmt.maxVar] at hvar
      simp only [Stmt.scratchSlots] at hscr
      intro ins hins
      dsimp only [compileStmt] at hins
      simp only [List.mem_append, List.mem_singleton] at hins
      rcases hins with (rfl | h) | rfl
      · trivial
      · exact ihb hvar hscr hcalls ins h
      · trivial
  | readIn dst =>
      simp only [Stmt.maxVar] at hvar
      intro ins hins
      simp only [compileStmt, List.mem_singleton] at hins
      subst hins
      simp only [BlockInstr.wfFrame]
      omega
  | writeOut e =>
      simp only [Stmt.maxVar] at hvar
      simp only [Stmt.scratchSlots] at hscr
      intro ins hins
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      rcases hins with h | rfl
      · exact compileExpr_wfFrame hvar le_rfl hscr ins h
      · have hpos := e.scratchSlots_pos
        simp only [BlockInstr.wfFrame]
        omega

theorem compileProcs_wfFrame {env : CompileEnv} {allProcs procs : List Proc}
    {pc : ℕ} {rt : List ℕ}
    (hparams : env.procParams = allProcs.map Proc.params)
    (hall : ∀ pr ∈ allProcs, pr.wfVars ∧ pr.numLocals ≤ env.baseLocals)
    (hsub : ∀ pr ∈ procs,
      pr.wfVars ∧ pr.numLocals ≤ env.baseLocals ∧
      env.baseLocals + pr.body.scratchSlots ≤ env.frameSize ∧
      pr.body.wfCalls allProcs)
    (hbase : env.baseLocals ≤ env.frameSize) :
    ∀ ins ∈ (compileProcs env procs pc rt).1, ins.wfFrame env.frameSize := by
  induction procs generalizing pc rt with
  | nil =>
      intro ins hins
      cases hins
  | cons pr rest ih =>
      have hpr := hsub pr List.mem_cons_self
      intro ins hins
      dsimp only [compileProcs] at hins
      simp only [List.mem_append, List.mem_singleton] at hins
      rcases hins with (h | rfl) | h
      · exact compileStmt_wfFrame hparams hall hbase
          (le_trans hpr.1.1 hpr.2.1) hpr.2.2.1 hpr.2.2.2 ins h
      · intro s hs
        have hlt : (s : ℕ) < pr.numLocals := hpr.1.2.2 s hs
        have hloc := hpr.2.1
        omega
      · exact ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) ins h

/-- Every instruction in `compileBlock prog` respects uniform frame size `progFrameSize prog`. -/
theorem compileBlock_wfFrame (prog : Prog) (hwf : prog.wf) :
    (compileBlock prog).initFrame = progFrameSize prog ∧
    1 ≤ progFrameSize prog ∧
    ∀ ins ∈ (compileBlock prog).code, ins.wfFrame (progFrameSize prog) := by
  refine ⟨rfl, progFrameSize_pos prog, ?_⟩
  rcases hwf with ⟨hmainVar, hmainCalls, hprocsWf⟩
  have hbase : progBaseLocals prog ≤ progFrameSize prog := by
    have := progBaseLocals_add_scratch_le_frameSize prog; omega
  have hall : ∀ pr ∈ prog.procs, pr.wfVars ∧ pr.numLocals ≤ progBaseLocals prog := fun pr hpr =>
    ⟨(hprocsWf pr hpr).1, progBaseLocals_ge_proc prog hpr⟩
  intro ins hins
  dsimp only [compileBlock] at hins
  simp only [List.mem_append, List.mem_singleton] at hins
  rcases hins with (h | rfl) | h
  · exact compileStmt_wfFrame rfl hall hbase
      (le_trans hmainVar (progBaseLocals_ge_main prog))
      (le_trans (Nat.add_le_add_left (progScratchSlots_ge_main prog) _)
        (progBaseLocals_add_scratch_le_frameSize prog))
      hmainCalls ins h
  · trivial
  · refine compileProcs_wfFrame rfl hall ?_ hbase ins h
    intro pr hpr
    exact ⟨(hprocsWf pr hpr).1, progBaseLocals_ge_proc prog hpr,
      le_trans (Nat.add_le_add_left (progScratchSlots_ge_proc prog hpr) _)
        (progBaseLocals_add_scratch_le_frameSize prog),
      (hprocsWf pr hpr).2⟩

private theorem compileExpr_usesMulDiv {e : Expr} {tmp : ℕ}
    (h : e.usesMulDiv = false) :
    (compileExpr e tmp).any BlockInstr.usesMulDiv = false := by
  induction e generalizing tmp with
  | lit _ => rfl
  | var _ => rfl
  | bin op e₁ e₂ ih₁ ih₂ =>
      cases op with
      | mul | div =>
          simp [Expr.usesMulDiv] at h
      | add | sub | less | eq | ne | le | and | or =>
          simp only [Expr.usesMulDiv, Bool.or_eq_false_iff] at h
          simp [compileExpr, BlockInstr.usesMulDiv, ih₁ h.1, ih₂ h.2]

private theorem compileExprs_usesMulDiv {es : List Expr} {base : ℕ}
    (h : es.any Expr.usesMulDiv = false) :
    (compileExprs es base).any BlockInstr.usesMulDiv = false := by
  induction es generalizing base with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [compileExprs, List.any_append, compileExpr_usesMulDiv h.1, ih h.2, Bool.or_false]

private theorem compileStmt_usesMulDiv {env : CompileEnv} {s : Stmt} {pc : ℕ} {rt : List ℕ}
    (h : s.usesMulDiv = false) :
    (compileStmt env s pc rt).1.any BlockInstr.usesMulDiv = false := by
  induction s generalizing pc rt with
  | skip => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
      simp only [Stmt.usesMulDiv, Bool.or_eq_false_iff] at h
      simp only [compileStmt, List.any_append, ih₁ h.1, ih₂ h.2, Bool.or_false]
  | setVar _ e =>
      simp only [Stmt.usesMulDiv] at h
      simp [compileStmt, compileExpr_usesMulDiv h, BlockInstr.usesMulDiv]
  | alloc _ e₁ e₂ =>
      simp only [Stmt.usesMulDiv, Bool.or_eq_false_iff] at h
      simp [compileStmt, compileExpr_usesMulDiv h.1, compileExpr_usesMulDiv h.2,
        BlockInstr.usesMulDiv]
  | load _ e₁ e₂ =>
      simp only [Stmt.usesMulDiv, Bool.or_eq_false_iff] at h
      simp [compileStmt, compileExpr_usesMulDiv h.1, compileExpr_usesMulDiv h.2,
        BlockInstr.usesMulDiv]
  | store e₁ e₂ e₃ =>
      simp only [Stmt.usesMulDiv, Bool.or_eq_false_iff] at h
      simp [compileStmt, compileExpr_usesMulDiv h.1.1, compileExpr_usesMulDiv h.1.2,
        compileExpr_usesMulDiv h.2, BlockInstr.usesMulDiv]
  | lenOf _ e =>
      simp only [Stmt.usesMulDiv] at h
      simp [compileStmt, compileExpr_usesMulDiv h, BlockInstr.usesMulDiv]
  | ifThenElse c t f iht ihf =>
      simp only [Stmt.usesMulDiv, Bool.or_eq_false_iff] at h
      simp [compileStmt, compileExpr_usesMulDiv h.1.1, iht h.1.2, ihf h.2, BlockInstr.usesMulDiv]
  | whileLoop c b ihb =>
      simp only [Stmt.usesMulDiv, Bool.or_eq_false_iff] at h
      simp [compileStmt, compileExpr_usesMulDiv h.1, ihb h.2, BlockInstr.usesMulDiv]
  | call _ _ args =>
      simp only [Stmt.usesMulDiv] at h
      simp [compileStmt, compileExprs_usesMulDiv h, BlockInstr.usesMulDiv]
  | withArena b ihb =>
      simp only [Stmt.usesMulDiv] at h
      simp [compileStmt, ihb h, BlockInstr.usesMulDiv]
  | readIn _ => rfl
  | writeOut e =>
      simp only [Stmt.usesMulDiv] at h
      simp [compileStmt, compileExpr_usesMulDiv h, BlockInstr.usesMulDiv]

private theorem compileProcs_usesMulDiv {env : CompileEnv} {procs : List Proc}
    {pc : ℕ} {rt : List ℕ}
    (h : procs.any (fun pr => pr.body.usesMulDiv) = false) :
    (compileProcs env procs pc rt).1.any BlockInstr.usesMulDiv = false := by
  induction procs generalizing pc rt with
  | nil => rfl
  | cons pr rest ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp [compileProcs, compileStmt_usesMulDiv h.1, ih h.2, BlockInstr.usesMulDiv]

/-- Pass 1 preserves the mul/div-free property of `AlgoIR` programs. -/
theorem compileBlock_usesMulDiv (prog : Prog) (h : prog.usesMulDiv = false) :
    (compileBlock prog).usesMulDiv = false := by
  simp only [Prog.usesMulDiv, Bool.or_eq_false_iff] at h
  simp [BlockProg.usesMulDiv, compileBlock, compileStmt_usesMulDiv h.1,
    compileProcs_usesMulDiv h.2, BlockInstr.usesMulDiv]

/-- Every jump/branch/call target in `ins` is `< codeLen` and every `retSite` is
`< retTableLen`. -/
def BlockInstr.wfTargets (codeLen retTableLen : ℕ) : BlockInstr → Prop
  | .branchNZ _ t f => t < codeLen ∧ f < codeLen
  | .jump target => target < codeLen
  | .callFrame _ _ _ retSite calleePC => retSite < retTableLen ∧ calleePC < codeLen
  | _ => True

private theorem compileExpr_wfTargets (codeLen retTableLen : ℕ) (e : Expr) (tmp : ℕ) :
    ∀ ins ∈ compileExpr e tmp, ins.wfTargets codeLen retTableLen := by
  induction e generalizing tmp with
  | lit _ | var _ =>
      intro ins hins
      simp only [compileExpr, List.mem_singleton] at hins
      subst hins; trivial
  | bin _ e₁ e₂ ih₁ ih₂ =>
      intro ins hins
      simp only [compileExpr, List.mem_append, List.mem_singleton] at hins
      rcases hins with (h | h) | rfl
      · exact ih₁ tmp ins h
      · exact ih₂ (tmp + 1) ins h
      · trivial

private theorem compileExprs_wfTargets (codeLen retTableLen : ℕ) (es : List Expr) (base : ℕ) :
    ∀ ins ∈ compileExprs es base, ins.wfTargets codeLen retTableLen := by
  induction es generalizing base with
  | nil => intro ins hins; cases hins
  | cons e rest ih =>
      intro ins hins
      simp only [compileExprs, List.mem_append] at hins
      rcases hins with h | h
      · exact compileExpr_wfTargets codeLen retTableLen e base ins h
      · exact ih (base + 1) ins h

private theorem compileStmt_retTable_lt {env : CompileEnv} {s : Stmt} {pc : ℕ} {rt : List ℕ}
    {codeLen : ℕ}
    (hrt : ∀ x ∈ rt, x < codeLen)
    (hbound : pc + s.codeLen ≤ codeLen) :
    ∀ x ∈ (compileStmt env s pc rt).2, x < codeLen := by
  induction s generalizing pc rt with
  | skip | setVar _ _ | alloc _ _ _ | load _ _ _ | store _ _ _
  | lenOf _ _ | readIn _ | writeOut _ =>
      exact hrt
  | seq s₁ s₂ ih₁ ih₂ =>
      simp only [Stmt.codeLen] at hbound
      dsimp only [compileStmt]
      have hrt₁ := ih₁ (pc := pc) hrt (by omega)
      rw [compileStmt_length]
      exact ih₂ (pc := pc + s₁.codeLen) hrt₁ (by omega)
  | ifThenElse c t f iht ihf =>
      simp only [Stmt.codeLen] at hbound
      dsimp only [compileStmt]
      rw [compileExpr_length]
      have hrt₁ := iht (pc := pc + c.codeLen + 1) hrt (by omega)
      rw [compileStmt_length]
      exact ihf (pc := pc + c.codeLen + 1 + t.codeLen + 1) hrt₁ (by omega)
  | whileLoop c b ihb =>
      simp only [Stmt.codeLen] at hbound
      dsimp only [compileStmt]
      rw [compileExpr_length]
      exact ihb (pc := pc + c.codeLen + 1) hrt (by omega)
  | call _ _ args =>
      simp only [Stmt.codeLen] at hbound
      dsimp only [compileStmt]
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact hrt x h
      · rw [compileExprs_length]; omega
  | withArena b ihb =>
      simp only [Stmt.codeLen] at hbound
      dsimp only [compileStmt]
      exact ihb (pc := pc + 1) hrt (by omega)

private theorem compileProcs_retTable_lt {env : CompileEnv} {procs : List Proc}
    {pc : ℕ} {rt : List ℕ} {codeLen : ℕ}
    (hrt : ∀ x ∈ rt, x < codeLen)
    (hbound : pc + (compileProcs env procs pc rt).1.length ≤ codeLen) :
    ∀ x ∈ (compileProcs env procs pc rt).2, x < codeLen := by
  induction procs generalizing pc rt with
  | nil => exact hrt
  | cons pr rest ih =>
      dsimp only [compileProcs] at hbound ⊢
      simp only [List.length_append, List.length_singleton, compileStmt_length] at hbound
      have hrt₁ := compileStmt_retTable_lt (env := env) (s := pr.body) (pc := pc) hrt (by omega)
      have hlen : pc + ((compileStmt env pr.body pc rt).1 ++
          [BlockInstr.retFrame pr.returns]).length = pc + pr.body.codeLen + 1 := by
        simp [compileStmt_length]; omega
      have hlen' : pc + (pr.body.codeLen + 1) = pc + pr.body.codeLen + 1 := by omega
      rw [hlen'] at hbound
      rw [hlen]
      apply ih hrt₁
      omega

/-- Every return-site PC stored in `(compileBlock prog).retTable` is `< code.length`. -/
theorem compileBlock_retTable_lt (prog : Prog) :
    ∀ pc ∈ (compileBlock prog).retTable, pc < (compileBlock prog).code.length := by
  dsimp only [compileBlock]
  have hrt₁ : ∀ x ∈ (compileStmt (mkCompileEnv prog) prog.main 0 []).2,
      x < (((compileStmt (mkCompileEnv prog) prog.main 0 []).1 ++ [BlockInstr.halt]) ++
        (compileProcs (mkCompileEnv prog) prog.procs
          ((compileStmt (mkCompileEnv prog) prog.main 0 []).1 ++ [BlockInstr.halt]).length
          (compileStmt (mkCompileEnv prog) prog.main 0 []).2).1).length := by
    apply compileStmt_retTable_lt (by simp)
    simp [compileStmt_length]
  apply compileProcs_retTable_lt hrt₁
  simp; omega

private theorem compileStmt_wfTargets {env : CompileEnv} {procs : List Proc}
    {s : Stmt} {pc : ℕ} {rt : List ℕ} {codeLen retTableLen : ℕ}
    (hentries : ∀ fn, fn < procs.length → env.procEntries.getD fn 0 < codeLen)
    (hcalls : s.wfCalls procs)
    (hcode : pc + s.codeLen < codeLen)
    (hrtLen : (compileStmt env s pc rt).2.length ≤ retTableLen) :
    ∀ ins ∈ (compileStmt env s pc rt).1, ins.wfTargets codeLen retTableLen := by
  induction s generalizing pc rt with
  | skip => intro ins hins; cases hins
  | seq s₁ s₂ ih₁ ih₂ =>
      simp only [Stmt.codeLen] at hcode
      rcases hcalls with ⟨hc₁, hc₂⟩
      dsimp only [compileStmt] at hrtLen ⊢
      have hpre := compileStmt_retTable_prefix env s₂
        (pc + (compileStmt env s₁ pc rt).1.length) (compileStmt env s₁ pc rt).2
      have hrt₁ : (compileStmt env s₁ pc rt).2.length ≤ retTableLen :=
        le_trans hpre.length_le hrtLen
      intro ins hins
      rcases List.mem_append.mp hins with h | h
      · exact ih₁ hc₁ (by omega) hrt₁ ins h
      · rw [compileStmt_length] at h hrtLen
        exact ih₂ hc₂ (by omega) hrtLen ins h
  | setVar _ e =>
      intro ins hins
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      rcases hins with h | rfl
      · exact compileExpr_wfTargets codeLen retTableLen e env.baseLocals ins h
      · trivial
  | alloc _ e₁ e₂ | load _ e₁ e₂ =>
      intro ins hins
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      rcases hins with (h | h) | rfl
      · exact compileExpr_wfTargets codeLen retTableLen e₁ env.baseLocals ins h
      · exact compileExpr_wfTargets codeLen retTableLen e₂ (env.baseLocals + 1) ins h
      · trivial
  | store e₁ e₂ e₃ =>
      intro ins hins
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      rcases hins with ((h | h) | h) | rfl
      · exact compileExpr_wfTargets codeLen retTableLen e₁ env.baseLocals ins h
      · exact compileExpr_wfTargets codeLen retTableLen e₂ (env.baseLocals + 1) ins h
      · exact compileExpr_wfTargets codeLen retTableLen e₃ (env.baseLocals + 2) ins h
      · trivial
  | lenOf _ e | writeOut e =>
      intro ins hins
      simp only [compileStmt, List.mem_append, List.mem_singleton] at hins
      rcases hins with h | rfl
      · exact compileExpr_wfTargets codeLen retTableLen e env.baseLocals ins h
      · trivial
  | ifThenElse c t f iht ihf =>
      simp only [Stmt.codeLen] at hcode
      rcases hcalls with ⟨hct, hcf⟩
      dsimp only [compileStmt] at hrtLen ⊢
      have hpre := compileStmt_retTable_prefix env f
        (pc + (compileExpr c env.baseLocals).length + 1 +
          (compileStmt env t (pc + (compileExpr c env.baseLocals).length + 1) rt).1.length + 1)
        (compileStmt env t (pc + (compileExpr c env.baseLocals).length + 1) rt).2
      have hrt₁ := le_trans hpre.length_le hrtLen
      intro ins hins
      simp only [List.mem_append, List.mem_singleton] at hins
      rcases hins with (((h | rfl) | h) | rfl) | h
      · exact compileExpr_wfTargets codeLen retTableLen c env.baseLocals ins h
      · simp only [BlockInstr.wfTargets, compileExpr_length, compileStmt_length]
        omega
      · exact iht hct (by rw [compileExpr_length]; omega) hrt₁ ins h
      · simp only [BlockInstr.wfTargets, compileExpr_length, compileStmt_length]
        omega
      · exact ihf hcf (by rw [compileExpr_length, compileStmt_length]; omega) hrtLen ins h
  | whileLoop c b ihb =>
      simp only [Stmt.codeLen] at hcode
      dsimp only [compileStmt] at hrtLen ⊢
      intro ins hins
      simp only [List.mem_append, List.mem_singleton] at hins
      rcases hins with ((h | rfl) | h) | rfl
      · exact compileExpr_wfTargets codeLen retTableLen c env.baseLocals ins h
      · simp only [BlockInstr.wfTargets, compileExpr_length, compileStmt_length]
        omega
      · exact ihb hcalls (by rw [compileExpr_length]; omega) hrtLen ins h
      · simp only [BlockInstr.wfTargets]
        omega
  | call _ fn args =>
      rcases hcalls with ⟨hfn, _, _⟩
      dsimp only [compileStmt] at hrtLen ⊢
      simp only [List.length_append, List.length_singleton] at hrtLen
      intro ins hins
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hins
      rcases hins with h | rfl | rfl
      · exact compileExprs_wfTargets codeLen retTableLen args env.baseLocals ins h
      · exact ⟨by omega, hentries fn hfn⟩
      · trivial
  | withArena b ihb =>
      simp only [Stmt.codeLen] at hcode
      dsimp only [compileStmt] at hrtLen ⊢
      intro ins hins
      simp only [List.mem_append, List.mem_singleton] at hins
      rcases hins with (rfl | h) | rfl
      · trivial
      · exact ihb hcalls (by omega) hrtLen ins h
      · trivial
  | readIn _ =>
      intro ins hins
      simp only [compileStmt, List.mem_singleton] at hins
      subst hins; trivial

private theorem compileProcs_wfTargets {env : CompileEnv} {allProcs procs : List Proc}
    {pc : ℕ} {rt : List ℕ} {codeLen retTableLen : ℕ}
    (hentries : ∀ fn, fn < allProcs.length → env.procEntries.getD fn 0 < codeLen)
    (hcalls : ∀ pr ∈ procs, pr.body.wfCalls allProcs)
    (hbound : pc + (compileProcs env procs pc rt).1.length ≤ codeLen)
    (hrtLen : (compileProcs env procs pc rt).2.length ≤ retTableLen) :
    ∀ ins ∈ (compileProcs env procs pc rt).1, ins.wfTargets codeLen retTableLen := by
  induction procs generalizing pc rt with
  | nil => intro ins hins; cases hins
  | cons pr rest ih =>
      dsimp only [compileProcs] at hbound hrtLen ⊢
      have hpre := compileProcs_retTable_prefix env rest
        (pc + ((compileStmt env pr.body pc rt).1 ++ [BlockInstr.retFrame pr.returns]).length)
        (compileStmt env pr.body pc rt).2
      have hrt₁ := le_trans hpre.length_le hrtLen
      intro ins hins
      simp only [List.mem_append, List.mem_singleton] at hins
      rcases hins with (h | rfl) | h
      · refine compileStmt_wfTargets hentries (hcalls pr List.mem_cons_self) ?_ hrt₁ ins h
        simp only [List.length_append, List.length_singleton, compileStmt_length] at hbound
        omega
      · trivial
      · refine ih (fun p hp => hcalls p (List.mem_cons_of_mem _ hp)) ?_ hrtLen ins h
        simp only [List.length_append, List.length_singleton, compileStmt_length] at hbound ⊢
        omega

/-- Every branch, jump, call target, and return-site ID in `compileBlock prog` is in bounds. -/
theorem compileBlock_targets_lt (prog : Prog) (hwf : prog.wf) :
    ∀ ins ∈ (compileBlock prog).code,
      ins.wfTargets (compileBlock prog).code.length (compileBlock prog).retTable.length := by
  rcases hwf with ⟨_, hmainCalls, hprocsWf⟩
  dsimp only [compileBlock]
  set env := mkCompileEnv prog
  set mainRes := compileStmt env prog.main 0 []
  set mainSeg := mainRes.1 ++ [BlockInstr.halt]
  set procsRes := compileProcs env prog.procs mainSeg.length mainRes.2
  have hmainSegLen : mainSeg.length = prog.main.codeLen + 1 := by
    simp [mainSeg, mainRes, compileStmt_length]
  have hentries : ∀ fn, fn < prog.procs.length →
      env.procEntries.getD fn 0 < (mainSeg ++ procsRes.1).length := by
    intro fn hfn
    have hfn' : fn < env.procEntries.length := by
      simp [env, mkCompileEnv, procEntryPCs_length, hfn]
    rw [list_getD_eq_getElem _ _ _ hfn']
    have hlt := procEntryPCsAux_lt_end env (prog.main.codeLen + 1) prog.procs mainRes.2 fn hfn
    have hlen : (mainSeg ++ procsRes.1).length =
        prog.main.codeLen + 1 +
        (compileProcs env prog.procs (prog.main.codeLen + 1) mainRes.2).1.length := by
      simp only [List.length_append, hmainSegLen, procsRes]
    rw [hlen]
    exact hlt
  have hpre : mainRes.2.length ≤ procsRes.2.length :=
    (compileProcs_retTable_prefix env prog.procs mainSeg.length mainRes.2).length_le
  intro ins hins
  dsimp only [mainSeg] at hins
  simp only [List.mem_append, List.mem_singleton] at hins
  rcases hins with (h | rfl) | h
  · refine compileStmt_wfTargets hentries hmainCalls ?_ hpre ins h
    simp [mainSeg, mainRes, compileStmt_length]
  · trivial
  · refine compileProcs_wfTargets hentries (fun pr hpr => (hprocsWf pr hpr).2) ?_ le_rfl ins h
    simp [procsRes]

/-! ## Section 5: Frame & `BlockState` Helper Lemmas -/

private theorem array_getD_replicate (n x : ℕ) :
    (Array.replicate n 0).getD x 0 = 0 := by
  by_cases h : x < n <;> simp [Array.getD, h]

private theorem array_getD_set_self (a : Array ℕ) (i v : ℕ) (hi : i < a.size) :
    (a.set i v hi).getD i 0 = v := by
  simp [Array.getD, hi]

private theorem array_getD_set_ne (a : Array ℕ) {i j : ℕ} (v : ℕ) (hi : i < a.size) (hne : j ≠ i) :
    (a.set i v hi).getD j 0 = a.getD j 0 := by
  by_cases hj : j < a.size
  · simp [Array.getD, hj, Array.getElem_set_ne hi hj (Ne.symm hne)]
  · simp [Array.getD, hj]

private theorem setLocals_frame {pc : ℕ} {fr : Array ℕ} {rs : Option ℕ}
    {rest : List (Array ℕ × Option ℕ)} {rv marks : List ℕ} {heap : FullHeap}
    {inS outS : List ℕ} {xs vs : List ℕ} {baseLocals F : ℕ} {env : Env}
    (hfr_sz : fr.size = F)
    (hbase : baseLocals ≤ F)
    (hxs : ∀ x ∈ xs, x < baseLocals)
    (hagree : ∀ y < baseLocals, fr.getD y 0 = env y) :
    ∃ fr' : Array ℕ,
      BlockState.setLocals ⟨pc, (fr, rs) :: rest, rv, marks, heap, inS, outS⟩ xs vs =
        ⟨pc, (fr', rs) :: rest, rv, marks, heap, inS, outS⟩ ∧
      fr'.size = F ∧
      (∀ y < baseLocals, fr'.getD y 0 = (env.setMany xs vs) y) := by
  induction xs generalizing vs fr env with
  | nil =>
      exact ⟨fr, rfl, hfr_sz, hagree⟩
  | cons x xs ih =>
      cases vs with
      | nil =>
          exact ⟨fr, rfl, hfr_sz, hagree⟩
      | cons v vs =>
          have hx_base : x < baseLocals := hxs x List.mem_cons_self
          have hx_sz : x < fr.size := by omega
          have hstep : BlockState.setLocal
              ⟨pc, (fr, rs) :: rest, rv, marks, heap, inS, outS⟩ x v =
              ⟨pc, (fr.set x v hx_sz, rs) :: rest, rv, marks, heap, inS, outS⟩ := by
            simp [BlockState.setLocal, hx_sz]
          simp only [BlockState.setLocals, Env.setMany, hstep]
          refine ih (by simp [hfr_sz])
            (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) ?_
          intro y hy
          by_cases hyx : y = x
          · subst hyx
            rw [array_getD_set_self, Env.set_self]
          · rw [array_getD_set_ne _ _ _ hyx, Env.set_ne _ _ hyx]
            exact hagree y hy

/-! ## Section 6: Soundness Proof -/

private theorem compileExpr_sound {bp : BlockProg} {W baseLocals F : ℕ}
    {e : Expr} {env : Env} {v : ℕ}
    {pc tmp : ℕ} {fr : Array ℕ} {rs : Option ℕ} {rest : List (Array ℕ × Option ℕ)}
    {marks : List ℕ} {heap : FullHeap} {inS outS : List ℕ}
    {B : ℕ} {Post : BlockState → Prop}
    (hcode : CodeAt bp.code pc (compileExpr e tmp))
    (heval : evalExpr W env e = some v)
    (hvar : e.maxVar ≤ baseLocals)
    (htmp_lo : baseLocals ≤ tmp)
    (htmp_hi : tmp + e.scratchSlots ≤ F)
    (hfr_sz : fr.size = F)
    (hagree : ∀ x < baseLocals, fr.getD x 0 = env x)
    (hcont : ∀ fr' : Array ℕ,
      fr'.size = F →
      (∀ x < tmp, fr'.getD x 0 = fr.getD x 0) →
      fr'.getD tmp 0 = v →
      ∃ bf k_cont,
        BlockRun bp W
          ⟨pc + e.codeLen, (fr', rs) :: rest, [], marks, heap, inS, outS⟩ bf k_cont ∧
        k_cont ≤ B ∧ Post bf) :
    ∃ bf k_total,
      BlockRun bp W
        ⟨pc, (fr, rs) :: rest, [], marks, heap, inS, outS⟩ bf k_total ∧
      k_total ≤ B + e.codeLen ∧ Post bf := by
  induction e generalizing v pc tmp fr B with
  | lit n =>
      simp only [evalExpr] at heval
      split_ifs at heval with hn
      injection heval with hv; subst hv
      simp only [Expr.scratchSlots] at htmp_hi
      have htmp_sz : tmp < fr.size := by omega
      have hins : bp.code[pc]? = some (.setConst tmp n) := hcode.singleton
      obtain ⟨bf, k_cont, hrun, hk, hpost⟩ := hcont (fr.set tmp n htmp_sz)
        (by simp [hfr_sz])
        (fun x hx => array_getD_set_ne _ _ _ (by omega))
        (array_getD_set_self _ _ _ _)
      refine ⟨bf, k_cont + 1, ?_, by simp [Expr.codeLen]; omega, hpost⟩
      apply BlockRun.setConst hins hn
      simpa [BlockState.setLocal, htmp_sz, Expr.codeLen] using hrun
  | var x =>
      simp only [evalExpr] at heval
      split_ifs at heval with hx
      injection heval with hv; subst hv
      simp only [Expr.maxVar] at hvar
      simp only [Expr.scratchSlots] at htmp_hi
      have htmp_sz : tmp < fr.size := by omega
      have hins : bp.code[pc]? = some (.copy tmp x) := hcode.singleton
      have hget : fr.getD x 0 = env x := hagree x (by omega)
      obtain ⟨bf, k_cont, hrun, hk, hpost⟩ := hcont (fr.set tmp (env x) htmp_sz)
        (by simp [hfr_sz])
        (fun y hy => array_getD_set_ne _ _ _ (by omega))
        (array_getD_set_self _ _ _ _)
      refine ⟨bf, k_cont + 1, ?_, by simp [Expr.codeLen]; omega, hpost⟩
      apply BlockRun.copy hins
      simpa [BlockState.setLocal, BlockState.getLocal, htmp_sz, hget, Expr.codeLen] using hrun
  | bin op e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at heval
      rcases heval with ⟨v₁, hv₁, v₂, hv₂, hop⟩
      simp only [Expr.maxVar, Nat.max_le] at hvar
      simp only [Expr.scratchSlots] at htmp_hi
      have hc₁₂ := hcode.append_left
      have hc₁ := hc₁₂.append_left
      have hc₂ := hc₁₂.append_right
      rw [compileExpr_length] at hc₂
      have hbin := hcode.append_right.singleton
      simp only [List.length_append, compileExpr_length] at hbin
      have hstep₁ := ih₁ hc₁ hv₁ hvar.1 htmp_lo (by omega) hfr_sz hagree
        (B := B + 1 + e₂.codeLen) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_tmp => by
          have hagree₁ : ∀ x < baseLocals, fr₁.getD x 0 = env x := fun x hx => by
            rw [hfr₁_lt x (by omega)]; exact hagree x hx
          exact ih₂ hc₂ hv₂ hvar.2 (by omega) (by omega) hfr₁_sz hagree₁
            (B := B + 1) (fun fr₂ hfr₂_sz hfr₂_lt hfr₂_tmp1 => by
              have hpos₂ := e₂.scratchSlots_pos
              have htmp_sz : tmp < fr₂.size := by omega
              have hget₁ : fr₂.getD tmp 0 = v₁ := by
                rw [hfr₂_lt tmp (by omega)]; exact hfr₁_tmp
              obtain ⟨bf, k_cont, hrun, hk, hpost⟩ := hcont (fr₂.set tmp v htmp_sz)
                (by simp [hfr₂_sz])
                (fun x hx => by
                  rw [array_getD_set_ne _ _ _ (by omega), hfr₂_lt x (by omega), hfr₁_lt x hx])
                (array_getD_set_self _ _ _ _)
              refine ⟨bf, k_cont + 1, ?_, by omega, hpost⟩
              have hbin' : bp.code[pc + e₁.codeLen + e₂.codeLen]? =
                  some (.bin op tmp tmp (tmp + 1)) := by
                simpa [Nat.add_assoc] using hbin
              apply BlockRun.bin hbin' (v := v)
              · simp [BlockState.getLocal, hget₁, hfr₂_tmp1, hop]
              · have hpc : pc + e₁.codeLen + e₂.codeLen + 1 = pc + (Expr.bin op e₁ e₂).codeLen := by
                  simp [Expr.codeLen]; omega
                simpa [BlockState.setLocal, htmp_sz, hpc] using hrun))
      rcases hstep₁ with ⟨bf, k_total, hrun, hk, hpost⟩
      exact ⟨bf, k_total, hrun, by simp [Expr.codeLen]; omega, hpost⟩

private theorem compileExprs_sound {bp : BlockProg} {W baseLocals F : ℕ}
    {es : List Expr} {env : Env} {vs : List ℕ}
    {pc base : ℕ} {fr : Array ℕ} {rs : Option ℕ} {rest : List (Array ℕ × Option ℕ)}
    {marks : List ℕ} {heap : FullHeap} {inS outS : List ℕ}
    {B : ℕ} {Post : BlockState → Prop}
    (hcode : CodeAt bp.code pc (compileExprs es base))
    (heval : evalExprs W env es = some vs)
    (hvar : ∀ e ∈ es, e.maxVar ≤ baseLocals)
    (hbase_lo : baseLocals ≤ base)
    (hbase_hi : base + exprsScratchSlots es ≤ F)
    (hfr_sz : fr.size = F)
    (hagree : ∀ x < baseLocals, fr.getD x 0 = env x)
    (hcont : ∀ fr' : Array ℕ,
      fr'.size = F →
      (∀ x < base, fr'.getD x 0 = fr.getD x 0) →
      ((List.range es.length).map (fun i => fr'.getD (base + i) 0) = vs) →
      ∃ bf k_cont,
        BlockRun bp W
          ⟨pc + exprsCodeLen es, (fr', rs) :: rest, [], marks, heap, inS, outS⟩ bf k_cont ∧
        k_cont ≤ B ∧ Post bf) :
    ∃ bf k_total,
      BlockRun bp W
        ⟨pc, (fr, rs) :: rest, [], marks, heap, inS, outS⟩ bf k_total ∧
      k_total ≤ B + exprsCodeLen es ∧ Post bf := by
  induction es generalizing vs pc base fr B with
  | nil =>
      simp only [evalExprs, Option.some.injEq] at heval
      subst heval
      simpa [exprsCodeLen] using hcont fr hfr_sz (fun _ _ => rfl) rfl
  | cons e restEs ih =>
      simp only [evalExprs, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at heval
      rcases heval with ⟨v, hv, restVs, hrestVs, rfl⟩
      simp only [exprsScratchSlots] at hbase_hi
      have hc₁ := hcode.append_left
      have hc₂ := hcode.append_right
      rw [compileExpr_length] at hc₂
      have hres := compileExpr_sound hc₁ hv (hvar e List.mem_cons_self) hbase_lo (by omega)
        hfr_sz hagree (B := B + exprsCodeLen restEs) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_base => by
          have hagree₁ : ∀ x < baseLocals, fr₁.getD x 0 = env x := fun x hx => by
            rw [hfr₁_lt x (by omega)]; exact hagree x hx
          exact ih hc₂ hrestVs (fun e' he' => hvar e' (List.mem_cons_of_mem _ he'))
            (by omega) (by omega) hfr₁_sz hagree₁ (B := B)
            (fun fr₂ hfr₂_sz hfr₂_lt hfr₂_vals => by
              have hvals : (List.range (restEs.length + 1)).map
                  (fun i => fr₂.getD (base + i) 0) = v :: restVs := by
                rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                congr 1
                · simp only [Nat.add_zero]
                  rw [hfr₂_lt base (by omega)]; exact hfr₁_base
                · rw [← hfr₂_vals]
                  apply List.map_congr_left
                  intro i _
                  simp only [Function.comp_apply]
                  have heq : base + (i + 1) = base + 1 + i := by omega
                  rw [heq]
              have hpc : pc + e.codeLen + exprsCodeLen restEs =
                  pc + exprsCodeLen (e :: restEs) := by
                simp [exprsCodeLen]; omega
              rw [hpc]
              exact hcont fr₂ hfr₂_sz
                (fun x hx => by rw [hfr₂_lt x (by omega), hfr₁_lt x hx])
                hvals))
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      exact ⟨bf, k_total, hrun, by simp [exprsCodeLen]; omega, hpost⟩

private theorem compileStmt_sound {prog : Prog} {W : ℕ} {s : Stmt}
    {st₀ st₁ : State} {k : ℕ}
    (hwf : prog.wf)
    (hExec : Exec prog.procs W s st₀ st₁ k) :
    ∀ {pc : ℕ} {rt : List ℕ} {fr : Array ℕ} {rs : Option ℕ}
      {rest : List (Array ℕ × Option ℕ)} {marks : List ℕ}
      {B : ℕ} {Post : BlockState → Prop},
      CodeAt (compileBlock prog).code pc (compileStmt (mkCompileEnv prog) s pc rt).1 →
      (compileStmt (mkCompileEnv prog) s pc rt).2 <+: (compileBlock prog).retTable →
      s.maxVar ≤ progBaseLocals prog →
      progBaseLocals prog + s.scratchSlots ≤ progFrameSize prog →
      s.wfCalls prog.procs →
      s.maxStepOverhead ≤ compileBlockStepFactor prog →
      fr.size = progFrameSize prog →
      (∀ x < progBaseLocals prog, fr.getD x 0 = st₀.env x) →
      (∀ fr' : Array ℕ,
        fr'.size = progFrameSize prog →
        (∀ x < progBaseLocals prog, fr'.getD x 0 = st₁.env x) →
        ∃ bf k_cont,
          BlockRun (compileBlock prog) W
            ⟨pc + s.codeLen, (fr', rs) :: rest, [], marks,
              st₁.heap, st₁.inStream, st₁.outStream⟩
            bf k_cont ∧
          k_cont ≤ B ∧ Post bf) →
      ∃ bf k_total,
        BlockRun (compileBlock prog) W
          ⟨pc, (fr, rs) :: rest, [], marks, st₀.heap, st₀.inStream, st₀.outStream⟩
          bf k_total ∧
        k_total ≤ compileBlockStepFactor prog * k + B ∧ Post bf := by
  set bp := compileBlock prog
  set env := mkCompileEnv prog
  set base := progBaseLocals prog
  set F := progFrameSize prog
  set C := compileBlockStepFactor prog
  have henv_base : env.baseLocals = base := rfl
  have henv_F : env.frameSize = F := rfl
  have hC_pos : 1 ≤ C := compileBlockStepFactor_pos prog
  have hbase_F : base ≤ F := by
    have := progBaseLocals_add_scratch_le_frameSize prog; omega
  induction hExec with
  | skip st =>
      intro pc rt fr rs rest marks B Post _ _ _ _ _ _ hfr_sz hagree hcont
      obtain ⟨bf, k_cont, hrun, hk, hpost⟩ := hcont fr hfr_sz hagree
      exact ⟨bf, k_cont, by simpa [Stmt.codeLen] using hrun, by omega, hpost⟩
  | @seq s₁ s₂ st₀ st₁ st₂ k₁ k₂ _ _ ih₁ ih₂ =>
      intro pc rt fr rs rest marks B Post hcode hrt hvar hscr hcalls hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      rcases hcalls with ⟨hc₁, hc₂⟩
      simp only [Stmt.maxStepOverhead] at hovh
      dsimp only [compileStmt] at hcode hrt
      have hcode₁ := hcode.append_left
      have hcode₂ := hcode.append_right
      rw [compileStmt_length] at hcode₂
      have hrt₁ := (compileStmt_retTable_prefix env s₂ _ _).trans hrt
      have hrt₂ : (compileStmt env s₂ (pc + s₁.codeLen) (compileStmt env s₁ pc rt).2).2 <+:
          bp.retTable := by
        simpa [compileStmt_length] using hrt
      have hres := ih₁ hcode₁ hrt₁ hvar.1 (by omega) hc₁ (by omega) hfr_sz hagree
        (B := C * k₂ + B) (Post := Post) (fun fr₁ hfr₁_sz hagree₁ => by
          have hcont' : ∀ fr' : Array ℕ,
              fr'.size = F →
              (∀ x < base, fr'.getD x 0 = st₂.env x) →
              ∃ bf k_cont,
                BlockRun bp W
                  ⟨pc + s₁.codeLen + s₂.codeLen, (fr', rs) :: rest, [], marks,
                    st₂.heap, st₂.inStream, st₂.outStream⟩ bf k_cont ∧
                k_cont ≤ B ∧ Post bf := fun fr' hfr' hag' => by
            have hpc : pc + s₁.codeLen + s₂.codeLen = pc + (Stmt.seq s₁ s₂).codeLen := by
              simp [Stmt.codeLen]; omega
            rw [hpc]
            exact hcont fr' hfr' hag'
          exact ih₂ hcode₂ hrt₂ hvar.2 (by omega) hc₂ (by omega) hfr₁_sz hagree₁ hcont')
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      refine ⟨bf, k_total, hrun, ?_, hpost⟩
      have hmul : C * (k₁ + k₂) = C * k₁ + C * k₂ := Nat.mul_add C k₁ k₂
      omega
  | @setVar dst e v st he =>
      intro pc rt fr rs rest marks B Post hcode _ hvar hscr _ hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      simp only [Stmt.maxStepOverhead] at hovh
      dsimp only [compileStmt] at hcode
      simp only [henv_base] at hcode
      have hcE := hcode.append_left
      have hcopy := hcode.append_right.singleton
      rw [compileExpr_length] at hcopy
      have hres := compileExpr_sound hcE he hvar.2 le_rfl hscr hfr_sz hagree
        (B := B + 1) (Post := Post) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_base => by
          have hdst_sz : dst < fr₁.size :=
            lt_of_lt_of_le (Nat.lt_of_succ_le hvar.1) (hfr₁_sz ▸ hbase_F)
          obtain ⟨bf, k_cont, hrun, hk, hpost⟩ := hcont (fr₁.set dst v hdst_sz)
            (by simp [hfr₁_sz])
            (fun y hy => by
              dsimp only
              by_cases hyd : y = dst
              · subst hyd; rw [array_getD_set_self, Env.set_self]
              · rw [array_getD_set_ne _ _ _ hyd, Env.set_ne _ _ hyd, hfr₁_lt y hy]
                exact hagree y hy)
          refine ⟨bf, k_cont + 1, ?_, by omega, hpost⟩
          have hpc : pc + e.codeLen + 1 = pc + (Stmt.setVar dst e).codeLen := by
            simp [Stmt.codeLen]; omega
          exact BlockRun.copy hcopy (by
            simpa [BlockState.setLocal, BlockState.getLocal, hdst_sz, hfr₁_base, hpc] using hrun))
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      exact ⟨bf, k_total, hrun, by omega, hpost⟩
  | @alloc dst lenE initE len init st hlen hinit hheap =>
      intro pc rt fr rs rest marks B Post hcode _ hvar hscr _ hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      simp only [Stmt.maxStepOverhead] at hovh
      dsimp only [compileStmt] at hcode
      simp only [henv_base] at hcode
      have hc₁₂ := hcode.append_left
      have hc₁ := hc₁₂.append_left
      have hc₂ := hc₁₂.append_right
      rw [compileExpr_length] at hc₂
      have halloc := hcode.append_right.singleton
      simp only [List.length_append, compileExpr_length] at halloc
      have hres := compileExpr_sound hc₁ hlen hvar.2.1 le_rfl (by omega) hfr_sz hagree
        (rs := rs) (rest := rest) (marks := marks) (heap := st.heap)
        (inS := st.inStream) (outS := st.outStream)
        (B := B + len + 1 + initE.codeLen) (Post := Post) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_len => by
          have hagree₁ : ∀ x < base, fr₁.getD x 0 = st.env x := fun x hx => by
            rw [hfr₁_lt x hx]; exact hagree x hx
          exact compileExpr_sound hc₂ hinit hvar.2.2 (by omega) (by omega) hfr₁_sz hagree₁
            (rs := rs) (rest := rest) (marks := marks) (heap := st.heap)
            (inS := st.inStream) (outS := st.outStream)
            (B := B + len + 1) (Post := Post) (fun fr₂ hfr₂_sz hfr₂_lt hfr₂_init => by
              have hdst_sz : dst < fr₂.size :=
                lt_of_lt_of_le (Nat.lt_of_succ_le hvar.1) (hfr₂_sz ▸ hbase_F)
              have hget_len : fr₂.getD base 0 = len := by
                rw [hfr₂_lt base (by omega)]; exact hfr₁_len
              obtain ⟨bf, k_cont, hrun, hk, hpost⟩ := hcont (fr₂.set dst st.heap.length hdst_sz)
                (by simp [hfr₂_sz])
                (fun y hy => by
                  dsimp only
                  by_cases hyd : y = dst
                  · subst hyd; rw [array_getD_set_self, Env.set_self]
                  · rw [array_getD_set_ne _ _ _ hyd, Env.set_ne _ _ hyd,
                      hfr₂_lt y (by omega), hfr₁_lt y hy]
                    exact hagree y hy)
              refine ⟨bf, k_cont + len + 1, ?_, by omega, hpost⟩
              have halloc' : bp.code[pc + lenE.codeLen + initE.codeLen]? =
                  some (.alloc dst base (base + 1)) := by
                simpa [Nat.add_assoc] using halloc
              have hrun' := BlockRun.alloc halloc' hheap
                (st := ⟨pc + lenE.codeLen + initE.codeLen, (fr₂, rs) :: rest, [], marks,
                  st.heap, st.inStream, st.outStream⟩) (stf := bf) (k := k_cont)
              have hpc : pc + lenE.codeLen + initE.codeLen + 1 =
                  pc + (Stmt.alloc dst lenE initE).codeLen := by
                simp [Stmt.codeLen]; omega
              have hgetL : BlockState.getLocal
                  ⟨pc + lenE.codeLen + initE.codeLen, (fr₂, rs) :: rest, [], marks,
                    st.heap, st.inStream, st.outStream⟩ base = len := hget_len
              have hgetI : BlockState.getLocal
                  ⟨pc + lenE.codeLen + initE.codeLen, (fr₂, rs) :: rest, [], marks,
                    st.heap, st.inStream, st.outStream⟩ (base + 1) = init := hfr₂_init
              rw [hgetL] at hrun'
              apply hrun'
              simpa [BlockState.setLocal, hdst_sz, hgetL, hgetI, hpc] using hrun))
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      refine ⟨bf, k_total, hrun, ?_, hpost⟩
      have hlen_le : len ≤ C * len := Nat.le_mul_of_pos_left len hC_pos
      have hmul : C * (len + 1) = C * len + C := Nat.mul_succ C len
      omega
  | @load dst blkE idxE b idx a st hblk hidx hheap haidx hval =>
      intro pc rt fr rs rest marks B Post hcode _ hvar hscr _ hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      simp only [Stmt.maxStepOverhead] at hovh
      dsimp only [compileStmt] at hcode
      simp only [henv_base] at hcode
      have hc₁₂ := hcode.append_left
      have hc₁ := hc₁₂.append_left
      have hc₂ := hc₁₂.append_right
      rw [compileExpr_length] at hc₂
      have hload := hcode.append_right.singleton
      simp only [List.length_append, compileExpr_length] at hload
      have hres := compileExpr_sound hc₁ hblk hvar.2.1 le_rfl (by omega) hfr_sz hagree
        (B := B + 1 + idxE.codeLen) (Post := Post) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_blk => by
          have hagree₁ : ∀ x < base, fr₁.getD x 0 = st.env x := fun x hx => by
            rw [hfr₁_lt x hx]; exact hagree x hx
          exact compileExpr_sound hc₂ hidx hvar.2.2 (by omega) (by omega) hfr₁_sz hagree₁
            (B := B + 1) (Post := Post) (fun fr₂ hfr₂_sz hfr₂_lt hfr₂_idx => by
              have hdst_sz : dst < fr₂.size :=
                lt_of_lt_of_le (Nat.lt_of_succ_le hvar.1) (hfr₂_sz ▸ hbase_F)
              have hget_blk : fr₂.getD base 0 = b := by
                rw [hfr₂_lt base (by omega)]; exact hfr₁_blk
              obtain ⟨bf, k_cont, hrun, hk, hpost⟩ := hcont (fr₂.set dst a[idx] hdst_sz)
                (by simp [hfr₂_sz])
                (fun y hy => by
                  dsimp only
                  by_cases hyd : y = dst
                  · subst hyd; rw [array_getD_set_self, Env.set_self]
                  · rw [array_getD_set_ne _ _ _ hyd, Env.set_ne _ _ hyd,
                      hfr₂_lt y (by omega), hfr₁_lt y hy]
                    exact hagree y hy)
              refine ⟨bf, k_cont + 1, ?_, by omega, hpost⟩
              have hload' : bp.code[pc + blkE.codeLen + idxE.codeLen]? =
                  some (.load dst base (base + 1)) := by
                simpa [Nat.add_assoc] using hload
              have hpc : pc + blkE.codeLen + idxE.codeLen + 1 =
                  pc + (Stmt.load dst blkE idxE).codeLen := by
                simp [Stmt.codeLen]; omega
              apply BlockRun.load hload' (a := a)
                (by simpa [BlockState.getLocal, hget_blk] using hheap)
                (by simpa [BlockState.getLocal, hfr₂_idx] using haidx)
                (by simpa [BlockState.getLocal, hfr₂_idx] using hval)
              simpa [BlockState.setLocal, BlockState.getLocal, hdst_sz, hfr₂_idx, hpc] using hrun))
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      exact ⟨bf, k_total, hrun, by omega, hpost⟩
  | @store blkE idxE valE b idx v a st hblk hidx hval hheap haidx =>
      intro pc rt fr rs rest marks B Post hcode _ hvar hscr _ hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      simp only [Stmt.maxStepOverhead] at hovh
      dsimp only [compileStmt] at hcode
      simp only [henv_base] at hcode
      have hc₁₂₃ := hcode.append_left
      have hc₁₂ := hc₁₂₃.append_left
      have hc₁ := hc₁₂.append_left
      have hc₂ := hc₁₂.append_right
      rw [compileExpr_length] at hc₂
      have hc₃ := hc₁₂₃.append_right
      simp only [List.length_append, compileExpr_length] at hc₃
      have hstore := hcode.append_right.singleton
      simp only [List.length_append, compileExpr_length] at hstore
      have hres := compileExpr_sound hc₁ hblk hvar.1 le_rfl (by omega) hfr_sz hagree
        (B := B + 1 + valE.codeLen + idxE.codeLen) (Post := Post)
        (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_blk => by
          have hagree₁ : ∀ x < base, fr₁.getD x 0 = st.env x := fun x hx => by
            rw [hfr₁_lt x hx]; exact hagree x hx
          exact compileExpr_sound hc₂ hidx hvar.2.1 (by omega) (by omega) hfr₁_sz hagree₁
            (B := B + 1 + valE.codeLen) (Post := Post)
            (fun fr₂ hfr₂_sz hfr₂_lt hfr₂_idx => by
              have hagree₂ : ∀ x < base, fr₂.getD x 0 = st.env x := fun x hx => by
                rw [hfr₂_lt x (by omega)]; exact hagree₁ x hx
              have hc₃' : CodeAt bp.code (pc + blkE.codeLen + idxE.codeLen)
                  (compileExpr valE (base + 2)) := by
                simpa [Nat.add_assoc] using hc₃
              exact compileExpr_sound hc₃' hval hvar.2.2 (by omega) (by omega) hfr₂_sz hagree₂
                (B := B + 1) (Post := Post) (fun fr₃ hfr₃_sz hfr₃_lt hfr₃_val => by
                  have hget_blk : fr₃.getD base 0 = b := by
                    rw [hfr₃_lt base (by omega), hfr₂_lt base (by omega)]; exact hfr₁_blk
                  have hget_idx : fr₃.getD (base + 1) 0 = idx := by
                    rw [hfr₃_lt (base + 1) (by omega)]; exact hfr₂_idx
                  obtain ⟨bf, k_cont, hrun, hk, hpost⟩ := hcont fr₃ hfr₃_sz
                    (fun y hy => by rw [hfr₃_lt y (by omega)]; exact hagree₂ y hy)
                  refine ⟨bf, k_cont + 1, ?_, by omega, hpost⟩
                  have hstore' : bp.code[pc + blkE.codeLen + idxE.codeLen + valE.codeLen]? =
                      some (.store base (base + 1) (base + 2)) := by
                    simpa [Nat.add_assoc] using hstore
                  have hpc : pc + blkE.codeLen + idxE.codeLen + valE.codeLen + 1 =
                      pc + (Stmt.store blkE idxE valE).codeLen := by
                    simp [Stmt.codeLen]; omega
                  apply BlockRun.store hstore' (a := a)
                    (by simpa [BlockState.getLocal, hget_blk] using hheap)
                    (by simpa [BlockState.getLocal, hget_idx] using haidx)
                  simpa [BlockState.getLocal, hget_blk, hget_idx, hfr₃_val, hpc] using hrun)))
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      exact ⟨bf, k_total, hrun, by omega, hpost⟩
  | @lenOf dst blkE b a st hblk hheap hsz =>
      intro pc rt fr rs rest marks B Post hcode _ hvar hscr _ hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      simp only [Stmt.maxStepOverhead] at hovh
      dsimp only [compileStmt] at hcode
      simp only [henv_base] at hcode
      have hcE := hcode.append_left
      have hlenOf := hcode.append_right.singleton
      rw [compileExpr_length] at hlenOf
      have hres := compileExpr_sound hcE hblk hvar.2 le_rfl hscr hfr_sz hagree
        (B := B + 1) (Post := Post) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_blk => by
          have hdst_sz : dst < fr₁.size :=
            lt_of_lt_of_le (Nat.lt_of_succ_le hvar.1) (hfr₁_sz ▸ hbase_F)
          obtain ⟨bf, k_cont, hrun, hk, hpost⟩ := hcont (fr₁.set dst a.size hdst_sz)
            (by simp [hfr₁_sz])
            (fun y hy => by
              dsimp only
              by_cases hyd : y = dst
              · subst hyd; rw [array_getD_set_self, Env.set_self]
              · rw [array_getD_set_ne _ _ _ hyd, Env.set_ne _ _ hyd, hfr₁_lt y hy]
                exact hagree y hy)
          refine ⟨bf, k_cont + 1, ?_, by omega, hpost⟩
          have hpc : pc + blkE.codeLen + 1 = pc + (Stmt.lenOf dst blkE).codeLen := by
            simp [Stmt.codeLen]; omega
          apply BlockRun.lenOf hlenOf (a := a)
          · simpa [BlockState.getLocal, hfr₁_blk] using hheap
          · exact hsz
          · simpa [BlockState.setLocal, hdst_sz, hpc] using hrun)
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      exact ⟨bf, k_total, hrun, by omega, hpost⟩
  | @ifTrue c t f v st₀ st₁ k' hcond hv _ iht =>
      intro pc rt fr rs rest marks B Post hcode hrt hvar hscr hcalls hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      rcases hcalls with ⟨hct, _⟩
      simp only [Stmt.maxStepOverhead] at hovh
      dsimp only [compileStmt] at hcode hrt
      simp only [henv_base] at hcode hrt
      have h1234 := hcode.append_left
      have h123 := h1234.append_left
      have h12 := h123.append_left
      have hcC := h12.append_left
      have hbr := h12.append_right.singleton
      rw [compileExpr_length] at hbr
      have hcT := h123.append_right
      simp only [List.length_append, List.length_singleton, compileExpr_length] at hcT
      have hjmp := h1234.append_right.singleton
      simp only [List.length_append, List.length_singleton, compileExpr_length,
        compileStmt_length] at hjmp
      have hrtT : (compileStmt env t (pc + c.codeLen + 1) rt).2 <+: bp.retTable := by
        have hpre := compileStmt_retTable_prefix env f
          (pc + (compileExpr c base).length + 1 +
            (compileStmt env t (pc + (compileExpr c base).length + 1) rt).1.length + 1)
          (compileStmt env t (pc + (compileExpr c base).length + 1) rt).2
        have h := hpre.trans hrt
        simpa [compileExpr_length] using h
      have hres := compileExpr_sound hcC hcond hvar.1 le_rfl (by omega) hfr_sz hagree
        (B := C * k' + B + 2) (Post := Post) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_c => by
          have hagree₁ : ∀ x < base, fr₁.getD x 0 = st₀.env x := fun x hx => by
            rw [hfr₁_lt x hx]; exact hagree x hx
          have hcT' : CodeAt bp.code (pc + c.codeLen + 1)
              (compileStmt env t (pc + c.codeLen + 1) rt).1 := by
            simpa [Nat.add_assoc, compileExpr_length] using hcT
          obtain ⟨bf, k_t, hrunT, hkT, hpost⟩ :=
            iht hcT' hrtT hvar.2.1 (by omega) hct (by omega) hfr₁_sz hagree₁
              (B := B + 1) (Post := Post) (fun fr₂ hfr₂_sz hagree₂ => by
                obtain ⟨bf, k_cont, hrunEnd, hkEnd, hpost⟩ := hcont fr₂ hfr₂_sz hagree₂
                refine ⟨bf, k_cont + 1, ?_, by omega, hpost⟩
                have hjmp' : bp.code[pc + c.codeLen + 1 + t.codeLen]? =
                    some (.jump (pc + (Stmt.ifThenElse c t f).codeLen)) := by
                  have hpc1 : pc + (c.codeLen + 1 + t.codeLen) =
                      pc + c.codeLen + 1 + t.codeLen := by omega
                  have hpc2 : pc + c.codeLen + 1 + t.codeLen + 1 + f.codeLen =
                      pc + (Stmt.ifThenElse c t f).codeLen := by
                    simp [Stmt.codeLen]; omega
                  simpa [hpc1, hpc2] using hjmp
                exact BlockRun.jump hjmp' hrunEnd)
          refine ⟨bf, k_t + 1, ?_, by omega, hpost⟩
          have hbr' : bp.code[pc + c.codeLen]? =
              some (.branchNZ base (pc + c.codeLen + 1) (pc + c.codeLen + 1 + t.codeLen + 1)) := by
            simpa [compileExpr_length, compileStmt_length] using hbr
          exact BlockRun.branchTrue hbr' (by simpa [BlockState.getLocal, hfr₁_c] using hv) hrunT)
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      refine ⟨bf, k_total, hrun, ?_, hpost⟩
      have hmul : C * (k' + 1) = C * k' + C := Nat.mul_succ C k'
      omega
  | @ifFalse c t f st₀ st₁ k' hcond _ ihf =>
      intro pc rt fr rs rest marks B Post hcode hrt hvar hscr hcalls hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      rcases hcalls with ⟨_, hcf⟩
      simp only [Stmt.maxStepOverhead] at hovh
      dsimp only [compileStmt] at hcode hrt
      simp only [henv_base] at hcode hrt
      have h1234 := hcode.append_left
      have h123 := h1234.append_left
      have h12 := h123.append_left
      have hcC := h12.append_left
      have hbr := h12.append_right.singleton
      rw [compileExpr_length] at hbr
      have hcF := hcode.append_right
      simp only [List.length_append, List.length_singleton, compileExpr_length,
        compileStmt_length] at hcF
      set fStart := pc + c.codeLen + 1 + t.codeLen + 1
      have hrtF : (compileStmt env f fStart
          (compileStmt env t (pc + c.codeLen + 1) rt).2).2 <+: bp.retTable := by
        simpa [fStart, compileExpr_length, compileStmt_length] using hrt
      have hres := compileExpr_sound hcC hcond hvar.1 le_rfl (by omega) hfr_sz hagree
        (B := C * k' + B + 1) (Post := Post) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_c => by
          have hagree₁ : ∀ x < base, fr₁.getD x 0 = st₀.env x := fun x hx => by
            rw [hfr₁_lt x hx]; exact hagree x hx
          have hcF' : CodeAt bp.code fStart
              (compileStmt env f fStart (compileStmt env t (pc + c.codeLen + 1) rt).2).1 := by
            have hpc : pc + (c.codeLen + 1 + t.codeLen + 1) = fStart := by omega
            simpa [hpc, fStart, compileExpr_length, compileStmt_length] using hcF
          obtain ⟨bf, k_f, hrunF, hkF, hpost⟩ :=
            ihf hcF' hrtF hvar.2.2 (by omega) hcf (by omega) hfr₁_sz hagree₁
              (B := B) (Post := Post) (fun fr₂ hfr₂_sz hagree₂ => by
                have hpc : fStart + f.codeLen = pc + (Stmt.ifThenElse c t f).codeLen := by
                  simp [fStart, Stmt.codeLen]; omega
                rw [hpc]
                exact hcont fr₂ hfr₂_sz hagree₂)
          refine ⟨bf, k_f + 1, ?_, by omega, hpost⟩
          have hbr' : bp.code[pc + c.codeLen]? =
              some (.branchNZ base (pc + c.codeLen + 1) fStart) := by
            simpa [fStart, compileExpr_length, compileStmt_length] using hbr
          exact BlockRun.branchFalse hbr' hfr₁_c hrunF)
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      refine ⟨bf, k_total, hrun, ?_, hpost⟩
      have hmul : C * (k' + 1) = C * k' + C := Nat.mul_succ C k'
      omega
  | @whileFalse c body st hcond =>
      intro pc rt fr rs rest marks B Post hcode _ hvar hscr _ hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      simp only [Stmt.maxStepOverhead] at hovh
      dsimp only [compileStmt] at hcode
      simp only [henv_base] at hcode
      have hcC := hcode.append_left.append_left.append_left
      have hbr := hcode.append_left.append_left.append_right.singleton
      rw [compileExpr_length] at hbr
      have hres := compileExpr_sound hcC hcond hvar.1 le_rfl (by omega) hfr_sz hagree
        (B := B + 1) (Post := Post) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_c => by
          obtain ⟨bf, k_cont, hrunEnd, hkEnd, hpost⟩ := hcont fr₁ hfr₁_sz
            (fun y hy => by rw [hfr₁_lt y hy]; exact hagree y hy)
          refine ⟨bf, k_cont + 1, ?_, by omega, hpost⟩
          have hbr' : bp.code[pc + c.codeLen]? =
              some (.branchNZ base (pc + c.codeLen + 1)
                (pc + (Stmt.whileLoop c body).codeLen)) := by
            rw [compileStmt_length] at hbr
            have hpc : pc + c.codeLen + 1 + body.codeLen + 1 =
                pc + (Stmt.whileLoop c body).codeLen := by
              simp [Stmt.codeLen]; omega
            simpa [hpc] using hbr
          exact BlockRun.branchFalse hbr' hfr₁_c hrunEnd)
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      exact ⟨bf, k_total, hrun, by omega, hpost⟩
  | @whileTrue c body v st₀ st₁ st₂ k₁ k₂ hcond hv _ _ ihBody ihLoop =>
      intro pc rt fr rs rest marks B Post hcode hrt hvar hscr hcalls hovh hfr_sz hagree hcont
      have hvarOrig := hvar
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      simp only [Stmt.maxStepOverhead] at hovh
      have hcodeOrig := hcode
      have hrtOrig := hrt
      dsimp only [compileStmt] at hcode hrt
      simp only [henv_base] at hcode hrt
      have h123 := hcode.append_left
      have h12 := h123.append_left
      have hcC := h12.append_left
      have hbr := h12.append_right.singleton
      rw [compileExpr_length] at hbr
      have hcB := h123.append_right
      simp only [List.length_append, List.length_singleton, compileExpr_length] at hcB
      have hjmp := hcode.append_right.singleton
      simp only [List.length_append, List.length_singleton, compileExpr_length,
        compileStmt_length] at hjmp
      have hrtB : (compileStmt env body (pc + c.codeLen + 1) rt).2 <+: bp.retTable := by
        simpa [compileExpr_length] using hrt
      have hres := compileExpr_sound hcC hcond hvar.1 le_rfl (by omega) hfr_sz hagree
        (B := C * k₁ + C * k₂ + B + 2) (Post := Post) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_c => by
          have hagree₁ : ∀ x < base, fr₁.getD x 0 = st₀.env x := fun x hx => by
            rw [hfr₁_lt x hx]; exact hagree x hx
          have hcB' : CodeAt bp.code (pc + c.codeLen + 1)
              (compileStmt env body (pc + c.codeLen + 1) rt).1 := by
            simpa [Nat.add_assoc, compileExpr_length] using hcB
          obtain ⟨bf, k_b, hrunB, hkB, hpost⟩ :=
            ihBody hcB' hrtB hvar.2 (by omega) hcalls (by omega) hfr₁_sz hagree₁
              (B := C * k₂ + B + 1) (Post := Post) (fun fr₂ hfr₂_sz hagree₂ => by
                obtain ⟨bf, k_l, hrunL, hkL, hpost⟩ :=
                  ihLoop hcodeOrig hrtOrig hvarOrig
                    (by simp [Stmt.scratchSlots]; omega) hcalls
                    (by simp [Stmt.maxStepOverhead]; omega)
                    hfr₂_sz hagree₂ hcont
                refine ⟨bf, k_l + 1, ?_, by omega, hpost⟩
                have hjmp' : bp.code[pc + c.codeLen + 1 + body.codeLen]? = some (.jump pc) := by
                  have hpc : pc + (c.codeLen + 1 + body.codeLen) =
                      pc + c.codeLen + 1 + body.codeLen := by omega
                  simpa [hpc] using hjmp
                exact BlockRun.jump hjmp' hrunL)
          refine ⟨bf, k_b + 1, ?_, by omega, hpost⟩
          have hbr' : bp.code[pc + c.codeLen]? =
              some (.branchNZ base (pc + c.codeLen + 1)
                (pc + (Stmt.whileLoop c body).codeLen)) := by
            rw [compileStmt_length] at hbr
            have hpc : pc + c.codeLen + 1 + body.codeLen + 1 =
                pc + (Stmt.whileLoop c body).codeLen := by
              simp [Stmt.codeLen]; omega
            simpa [hpc] using hbr
          exact BlockRun.branchTrue hbr' (by simpa [BlockState.getLocal, hfr₁_c] using hv) hrunB)
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      refine ⟨bf, k_total, hrun, ?_, hpost⟩
      have hmul : C * (1 + k₁ + k₂) = C + C * k₁ + C * k₂ := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
  | @call rets fn args argVals pr st₀ st₁ k' hproc hargs hargLen hretLen _ hretW ihCallee =>
      intro pc rt fr rs rest marks B Post hcode hrt hvar hscr hcalls hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar, Nat.max_le] at hvar
      simp only [Stmt.scratchSlots] at hscr
      simp only [Stmt.maxStepOverhead] at hovh
      have hfn : fn < prog.procs.length := (List.getElem?_eq_some_iff.mp hproc).1
      have hpr_eq : prog.procs[fn] = pr := (List.getElem?_eq_some_iff.mp hproc).2
      have hpr_mem : pr ∈ prog.procs := hpr_eq ▸ List.getElem_mem hfn
      have hpr_wf := hwf.2.2 pr hpr_mem
      have hpr_base : pr.numLocals ≤ base := progBaseLocals_ge_proc prog hpr_mem
      have hpr_scr : base + pr.body.scratchSlots ≤ F :=
        le_trans (Nat.add_le_add_left (progScratchSlots_ge_proc prog hpr_mem) _)
          (progBaseLocals_add_scratch_le_frameSize prog)
      have hpr_ovh : pr.body.maxStepOverhead ≤ C := compileBlockStepFactor_ge_proc prog hpr_mem
      dsimp only [compileStmt] at hcode hrt
      simp only [henv_base, henv_F] at hcode hrt
      have hcArgs := hcode.append_left
      have hcallRecv := hcode.append_right
      rw [compileExprs_length] at hcallRecv
      have hcallIns : bp.code[pc + exprsCodeLen args]? =
          some (.callFrame ((List.range args.length).map (base + ·))
            (env.procParams.getD fn []) F rt.length (env.procEntries.getD fn 0)) :=
        hcallRecv.head
      have hrecvIns : bp.code[pc + exprsCodeLen args + 1]? = some (.recvRets rets) := by
        have h := hcallRecv 1 (by simp)
        simpa [Nat.add_assoc] using h
      have hparams_eq : env.procParams.getD fn [] = pr.params := by
        have hfn' : fn < env.procParams.length := by simp [env, mkCompileEnv, hfn]
        rw [list_getD_eq_getElem _ _ _ hfn']
        simp [env, mkCompileEnv, hpr_eq]
      set entryPC := (procEntryPCsAux (prog.main.codeLen + 1) prog.procs)[fn]'(by
        rw [procEntryPCsAux_length]; exact hfn)
      have hentry_eq : env.procEntries.getD fn 0 = entryPC := by
        have hfn' : fn < env.procEntries.length := by
          simp [env, mkCompileEnv, procEntryPCs_length, hfn]
        rw [list_getD_eq_getElem _ _ _ hfn']
        rfl
      have hretSite : bp.retTable[rt.length]? = some (pc + exprsCodeLen args + 1) := by
        have h := prefix_getElem?_eq hrt (i := rt.length) (by simp)
        simpa [compileExprs_length] using h
      have hmainSegLen : ((compileStmt env prog.main 0 []).1 ++ [BlockInstr.halt]).length =
          prog.main.codeLen + 1 := by
        simp [compileStmt_length]
      have hbp_procs : CodeAt bp.code (prog.main.codeLen + 1)
          (compileProcs env prog.procs (prog.main.codeLen + 1)
            (compileStmt env prog.main 0 []).2).1 := by
        have h := (CodeAt.refl bp.code).append_right
        dsimp only [bp, compileBlock] at h ⊢
        rw [hmainSegLen] at h ⊢
        simpa [Nat.zero_add] using h
      have hbp_rt : (compileProcs env prog.procs (prog.main.codeLen + 1)
          (compileStmt env prog.main 0 []).2).2 <+: bp.retTable := by
        dsimp only [bp, compileBlock]
        rw [hmainSegLen]
        exact List.prefix_refl _
      obtain ⟨rt_callee, hcCallee, hretFrameIns, hrtCallee⟩ :=
        compileProcs_lookup env bp.code bp.retTable prog.procs
          (prog.main.codeLen + 1) (compileStmt env prog.main 0 []).2
          hbp_procs hbp_rt fn hfn
      simp only [hpr_eq] at hcCallee hretFrameIns hrtCallee
      have hargsVar : ∀ e ∈ args, e.maxVar ≤ base := fun e he =>
        le_trans (foldl_max_ge_mem Expr.maxVar args 0 he) hvar.2
      have hres := compileExprs_sound hcArgs hargs hargsVar le_rfl hscr hfr_sz hagree
        (B := C * k' + B + 3) (Post := Post) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_vals => by
          have hagree₁ : ∀ x < base, fr₁.getD x 0 = st₀.env x := fun x hx => by
            rw [hfr₁_lt x hx]; exact hagree x hx
          have hmapArgs : ((List.range args.length).map (base + ·)).map
              (BlockState.getLocal ⟨pc + exprsCodeLen args, (fr₁, rs) :: rest, [], marks,
                st₀.heap, st₀.inStream, st₀.outStream⟩) = argVals := by
            rw [List.map_map]
            exact hfr₁_vals
          obtain ⟨fr_cal, hcal_eq, hfr_cal_sz, hagree_cal⟩ :=
            setLocals_frame
              (pc := pc + exprsCodeLen args) (fr := Array.replicate F 0) (rs := some rt.length)
              (rest := (fr₁, rs) :: rest) (rv := []) (marks := marks)
              (heap := st₀.heap) (inS := st₀.inStream) (outS := st₀.outStream)
              (xs := pr.params) (vs := argVals) (baseLocals := base) (F := F) (env := Env.empty)
              Array.size_replicate hbase_F
              (fun v hv => lt_of_lt_of_le (hpr_wf.1.2.1 v hv) hpr_base)
              (fun y _ => array_getD_replicate F y)
          obtain ⟨bf, k_cal, hrunCal, hkCal, hpost⟩ :=
            ihCallee hcCallee hrtCallee (le_trans hpr_wf.1.1 hpr_base) hpr_scr hpr_wf.2
              hpr_ovh hfr_cal_sz hagree_cal (B := B + 2) (Post := Post)
              (fun fr_cal_end hfr_end_sz hagree_end => by
                have hretMap : pr.returns.map (fun x => fr_cal_end.getD x 0) =
                    pr.returns.map st₁.env := by
                  apply List.map_congr_left
                  intro r hr
                  exact hagree_end r (lt_of_lt_of_le (hpr_wf.1.2.2 r hr) hpr_base)
                have hretW' : ∀ v ∈ pr.returns.map (fun x => fr_cal_end.getD x 0), v < W := by
                  rw [hretMap]
                  intro v hv
                  rcases List.mem_map.mp hv with ⟨r, hr, rfl⟩
                  exact hretW r hr
                obtain ⟨fr_after, hafter_eq, hfr_after_sz, hagree_after⟩ :=
                  setLocals_frame
                    (pc := pc + exprsCodeLen args + 1) (fr := fr₁) (rs := rs) (rest := rest)
                    (rv := pr.returns.map st₁.env) (marks := marks)
                    (heap := st₁.heap) (inS := st₁.inStream) (outS := st₁.outStream)
                    (xs := rets) (vs := pr.returns.map st₁.env)
                    (baseLocals := base) (F := F) (env := st₀.env)
                    hfr₁_sz hbase_F
                    (fun v hv =>
                      lt_of_lt_of_le (foldl_max_ge_mem (fun x => x + 1) rets 0 hv) hvar.1)
                    hagree₁
                obtain ⟨bf, k_cont, hrunEnd, hkEnd, hpost⟩ :=
                  hcont fr_after hfr_after_sz hagree_after
                refine ⟨bf, k_cont + 2, ?_, by omega, hpost⟩
                have hpc : pc + exprsCodeLen args + 1 + 1 =
                    pc + (Stmt.call rets fn args).codeLen := by
                  simp [Stmt.codeLen]; omega
                refine BlockRun.retFrame hretFrameIns rfl hretSite hretW' ?_
                rw [hretMap]
                refine BlockRun.recvRets hrecvIns ?_
                rw [hafter_eq, hpc]
                exact hrunEnd)
          refine ⟨bf, k_cal + 1, ?_, by omega, hpost⟩
          rw [hparams_eq, hentry_eq] at hcallIns
          apply BlockRun.callFrame hcallIns
          rw [hmapArgs, hcal_eq]
          exact hrunCal)
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      refine ⟨bf, k_total, hrun, ?_, hpost⟩
      have hmul : C * (k' + 1) = C * k' + C := Nat.mul_succ C k'
      omega
  | @withArena body st₀ st₁ k' _ ih =>
      intro pc rt fr rs rest marks B Post hcode hrt hvar hscr hcalls hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar] at hvar
      simp only [Stmt.scratchSlots] at hscr
      simp only [Stmt.maxStepOverhead] at hovh
      dsimp only [compileStmt] at hcode hrt
      have h12 := hcode.append_left
      have henter := h12.append_left.singleton
      have hcB := h12.append_right
      simp only [List.length_singleton] at hcB
      have hexit := hcode.append_right.singleton
      simp only [List.length_append, List.length_singleton, compileStmt_length] at hexit
      obtain ⟨bf, k_b, hrunB, hkB, hpost⟩ :=
        ih hcB hrt hvar hscr hcalls (by omega) hfr_sz hagree
          (marks := st₀.heap.length :: marks) (B := B + 1) (Post := Post)
          (fun fr₁ hfr₁_sz hagree₁ => by
            obtain ⟨bf, k_cont, hrunEnd, hkEnd, hpost⟩ := hcont fr₁ hfr₁_sz hagree₁
            refine ⟨bf, k_cont + 1, ?_, by omega, hpost⟩
            have hexit' : bp.code[pc + 1 + body.codeLen]? = some .exitArena := by
              simpa [Nat.add_assoc] using hexit
            have hpc : pc + 1 + body.codeLen + 1 = pc + (Stmt.withArena body).codeLen := by
              simp [Stmt.codeLen]; omega
            refine BlockRun.exitArena hexit' rfl ?_
            rw [hpc]
            exact hrunEnd)
      refine ⟨bf, k_b + 1, BlockRun.enterArena henter hrunB, ?_, hpost⟩
      have hmul : C * (k' + 1) = C * k' + C := Nat.mul_succ C k'
      omega
  | @readIn dst x restIn st hin hx =>
      intro pc rt fr rs rest marks B Post hcode _ hvar _ _ hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar] at hvar
      simp only [Stmt.maxStepOverhead] at hovh
      have hread : bp.code[pc]? = some (.readIn dst) := hcode.singleton
      have hdst_sz : dst < fr.size :=
        lt_of_lt_of_le (Nat.lt_of_succ_le hvar) (hfr_sz ▸ hbase_F)
      obtain ⟨bf, k_cont, hrun, hk, hpost⟩ := hcont (fr.set dst x hdst_sz)
        (by simp [hfr_sz])
        (fun y hy => by
          dsimp only
          by_cases hyd : y = dst
          · subst hyd; rw [array_getD_set_self, Env.set_self]
          · rw [array_getD_set_ne _ _ _ hyd, Env.set_ne _ _ hyd]
            exact hagree y hy)
      refine ⟨bf, k_cont + 1, ?_, by omega, hpost⟩
      apply BlockRun.readIn hread hin hx
      simpa [BlockState.setLocal, hdst_sz, Stmt.codeLen] using hrun
  | @writeOut valE v st hval =>
      intro pc rt fr rs rest marks B Post hcode _ hvar hscr _ hovh hfr_sz hagree hcont
      simp only [Stmt.maxVar] at hvar
      simp only [Stmt.scratchSlots] at hscr
      simp only [Stmt.maxStepOverhead] at hovh
      dsimp only [compileStmt] at hcode
      simp only [henv_base] at hcode
      have hcE := hcode.append_left
      have hwr := hcode.append_right.singleton
      rw [compileExpr_length] at hwr
      have hres := compileExpr_sound hcE hval hvar le_rfl hscr hfr_sz hagree
        (B := B + 1) (Post := Post) (fun fr₁ hfr₁_sz hfr₁_lt hfr₁_val => by
          obtain ⟨bf, k_cont, hrun, hk, hpost⟩ := hcont fr₁ hfr₁_sz
            (fun y hy => by rw [hfr₁_lt y hy]; exact hagree y hy)
          refine ⟨bf, k_cont + 1, ?_, by omega, hpost⟩
          have hpc : pc + valE.codeLen + 1 = pc + (Stmt.writeOut valE).codeLen := by
            simp [Stmt.codeLen]; omega
          exact BlockRun.writeOut hwr
            (by simpa [BlockState.getLocal, hfr₁_val, hpc] using hrun))
      rcases hres with ⟨bf, k_total, hrun, hk, hpost⟩
      exact ⟨bf, k_total, hrun, by omega, hpost⟩

/-- Main soundness theorem of Pass 1: every terminating `AlgoIR` execution is faithfully
simulated by `compileBlock prog` with linear step overhead `compileBlockStepFactor prog * k + 1`
and exact preservation of final heap, input stream, and output stream. -/
theorem compileBlock_sound {prog : Prog} {W : ℕ} {st₁ : State} {k : ℕ}
    {inS : List ℕ}
    (hwf : prog.wf)
    (hExec : Exec prog.procs W prog.main ⟨Env.empty, [], inS, []⟩ st₁ k) :
    ∃ (bf : BlockState) (k' : ℕ),
      BlockRun (compileBlock prog) W
        ⟨0, [(Array.replicate (compileBlock prog).initFrame 0, none)], [], [], [], inS, []⟩
        bf k' ∧
      k' ≤ compileBlockStepFactor prog * k + 1 ∧
      bf.heap = st₁.heap ∧
      bf.inStream = st₁.inStream ∧
      bf.outStream = st₁.outStream := by
  have hcodeAll := CodeAt.refl (compileBlock prog).code
  have hmainSeg : CodeAt (compileBlock prog).code 0
      ((compileStmt (mkCompileEnv prog) prog.main 0 []).1 ++ [BlockInstr.halt]) :=
    hcodeAll.append_left
  have hmainCode := hmainSeg.append_left
  have hhalt : (compileBlock prog).code[prog.main.codeLen]? = some .halt := by
    have h := hmainSeg.append_right.singleton
    simpa [compileStmt_length] using h
  have hrtMain : (compileStmt (mkCompileEnv prog) prog.main 0 []).2 <+:
      (compileBlock prog).retTable :=
    compileProcs_retTable_prefix _ _ _ _
  have hres := compileStmt_sound hwf hExec hmainCode hrtMain
    (le_trans hwf.1 (progBaseLocals_ge_main prog))
    (le_trans (Nat.add_le_add_left (progScratchSlots_ge_main prog) _)
      (progBaseLocals_add_scratch_le_frameSize prog))
    hwf.2.1
    (compileBlockStepFactor_ge_main prog)
    (rs := none) (rest := []) (marks := [])
    Array.size_replicate
    (fun x _ => array_getD_replicate _ x)
    (B := 1)
    (Post := fun bf =>
      bf.heap = st₁.heap ∧ bf.inStream = st₁.inStream ∧ bf.outStream = st₁.outStream)
    (fun fr' _ _ =>
      ⟨⟨prog.main.codeLen, [(fr', none)], [], [], st₁.heap, st₁.inStream, st₁.outStream⟩,
       1, by simpa [Nat.zero_add] using BlockRun.halt _ hhalt, le_rfl, rfl, rfl, rfl⟩)
  rcases hres with ⟨bf, k', hrun, hk, hheap, hin, hout⟩
  exact ⟨bf, k', hrun, hk, hheap, hin, hout⟩

end Formalgo.Lib.IR
