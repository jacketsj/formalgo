import BlockFlow.Word.BlockStep.Region.Gather.Source
import BlockFlow.Word.Exit.Passes
import Engine.CallRange
import Engine.PlanAllocation

/-! The gather as counted plans. -/

namespace BlockFlow.Word.BlockStep.Region.Gather

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode reduce reducePlan)
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTable (sliceStart sliceCount)
open BlockFlow.Word.BlockStep
open BlockFlow.Word.Exit.Pass (foldPlan)

/-- Call `a` on arguments read from the state, keeping the state. -/
def call {X A B : Type} {h : A → B} (a : Algorithm h) (g : X → A) :
    Algorithm (fun x => (h (g x), x)) :=
  (a.first X).prepare (fun x => (g x, x))

/-- One doubling, saturating at `cap`. Subtraction from the cap keeps the
loop's values bounded by its input. -/
def dbl (cap s : ℕ) : ℕ := cap - (cap - s - s)

def capPow (x : ℕ × ℕ) : ℕ := (List.range x.2).foldl (fun s _ => dbl x.1 s) 1

def powPlan : Algorithm capPow :=
  (((foldPlan (fun x : ℕ × ℕ => x.2) (fun x s _ => dbl x.1 s)).prepare
    (fun x => (x, 1))).map Prod.snd).congr (fun _ => rfl)

theorem capPow_eq (cap e : ℕ) (h : 2 ^ e ≤ cap) : capPow (cap, e) = 2 ^ e := by
  unfold capPow
  dsimp only
  induction e with
  | zero => rfl
  | succ e ih =>
    have he : 2 ^ e ≤ cap := (Nat.pow_le_pow_right (by decide) (Nat.le_succ e)).trans h
    rw [List.range_succ, List.foldl_append, ih he]
    simp only [List.foldl_cons, List.foldl_nil, dbl]
    rw [Nat.pow_succ] at h ⊢
    omega

def clogPlan : Algorithm clogW :=
  (Algorithm.branch (fun k : ℕ => k ≤ 1) (Algorithm.act (fun _ => 0))
    ((Engine.Library.log2.prepare (fun k : ℕ => k - 1)).map (fun l => l + 1))).congr
    (fun _ => rfl)

/-! ## The regularizer -/

abbrev HIn := ℕ × ℕ × Parts

/-- `H` with its denominator `m * D` and `D`. -/
def hqFull (x : HIn) : Parts × ℕ × ℕ :=
  ((hq x.1 x.2.1 x.2.2).1, (hq x.1 x.2.1 x.2.2).2, 2 ^ hE x.2.1 x.2.2)

/-- `clog` of `⌈|x| + 1⌉`, and its own `clog`. -/
abbrev HA := ℕ × HIn
abbrev HB := ℕ × HA
abbrev HC := ℕ × HB

def hFinish (y : HC) : Parts × ℕ × ℕ :=
  let D := y.1
  let cc := y.2.1
  let x := y.2.2.2
  let m := x.2.1
  let v := x.2.2
  let e := y.2.2.1 - 1
  let N := if cc ≤ x.1 then absP v + m + e * (m * D) - m * D else 0
  (sgn v N, m * D, D)

def hArg (y : HB) : ℕ × ℕ := (hK y.2.2.2.1 y.2.2.2.2 + 1, y.2.1 - 1)

def hChain (x : HIn) : Parts × ℕ × ℕ :=
  let c := clogW (hK x.2.1 x.2.2)
  let cc := clogW c
  hFinish (capPow (hArg (cc, c, x)), cc, c, x)

theorem hChain_eq (x : HIn) : hChain x = hqFull x := by
  have h : capPow (hK x.2.1 x.2.2 + 1, clogW (hK x.2.1 x.2.2) - 1) = 2 ^ hE x.2.1 x.2.2 :=
    capPow_eq _ _ (two_pow_hE _ _)
  unfold hChain hArg
  dsimp only
  rw [h]
  rfl

def hPlan : Algorithm hqFull :=
  ((((call clogPlan (fun x : HIn => hK x.2.1 x.2.2)).thenDo
    (call clogPlan (fun y : HA => y.1))).thenDo
    (call powPlan hArg)).map hFinish).congr hChain_eq

/-! ## The predicted price -/

/-- `f`, `n`, `m`, `mu`, and `G`, `V`, `Dt`, `W`. -/
abbrev QIn := ℕ × ℕ × ℕ × Parts × Parts × Parts × Parts × ℕ

def qPred (x : QIn) : PredIn := ⟨x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩

def pricePred (x : QIn) : Parts := predP x.1 x.2.1 x.2.2.1 x.2.2.2.1 (qPred x)

abbrev QA := (Parts × ℕ × ℕ) × QIn
/-- `Y`, `Yd`, `b`, the loop count, `f`, `n` and the cap of the power. -/
abbrev QB := Parts × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Split `qArg` into tiny actions so no action nests `FixedGrid.normalize` deeply. -/
abbrev Q0 := ℕ × ℕ × Parts × Parts × Parts × Parts × ℕ × ℕ × ℕ × ℕ
abbrev Q1 := Parts × Parts × Parts × Parts × Parts × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Q2 := Parts × Parts × Parts × ℕ × ℕ × ℕ × ℕ
abbrev Q3 := Parts × Parts × ℕ × ℕ × ℕ × ℕ
abbrev Q4 := Parts × ℕ × ℕ × ℕ × ℕ

def qArg0 (y : QA) : Q0 :=
  let x := y.2
  let p := qPred x
  let m := x.2.2.1
  let B := predB m p
  let H := y.1.1
  let mD := y.1.2.1
  let D := y.1.2.2
  (B, 200 * B * mD, scale (200 * B) H, scale mD p.G, scale D p.Dt, rawMul x.2.2.2.1 H,
    m, x.1, x.2.1, 8 * D)

def qArg1 (z : Q0) : Q1 :=
  let Yd := z.2.1
  let sH := z.2.2.1
  let sG := z.2.2.2.1
  let sDt := z.2.2.2.2.1
  let uH := z.2.2.2.2.2.1
  let m := z.2.2.2.2.2.2.1
  let f := z.2.2.2.2.2.2.2.1
  let n := z.2.2.2.2.2.2.2.2.1
  let cap := z.2.2.2.2.2.2.2.2.2
  (FixedGrid.sub sH (Yd, 0), FixedGrid.add sH (Yd, 0), sH, FixedGrid.add sG sDt, uH,
    m, Yd, f, n, cap)

def qArg2 (z : Q1) : Q2 :=
  let lo := z.1
  let hi := z.2.1
  let sH := z.2.2.1
  let gDt := z.2.2.2.1
  let uH := z.2.2.2.2.1
  let m := z.2.2.2.2.2.1
  let Yd := z.2.2.2.2.2.2.1
  let f := z.2.2.2.2.2.2.2.1
  let n := z.2.2.2.2.2.2.2.2.1
  let cap := z.2.2.2.2.2.2.2.2.2
  (lo, hi, FixedGrid.sub sH (scale m (FixedGrid.add gDt uH)), Yd, f, n, cap)

def qArg3 (z : Q2) : Q3 :=
  (z.1, minP z.2.1 z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2)

def qArg4 (z : Q3) : Q4 :=
  (maxP z.1 z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2)

def qArg5 (z : Q4) : QB :=
  let Y := z.1
  let Yd := z.2.1
  (Y, Yd, absP Y, invE (absP Y) Yd, z.2.2.1, z.2.2.2.1, z.2.2.2.2)

def qArg (y : QA) : QB :=
  let x := y.2
  let p := qPred x
  let m := x.2.2.1
  let B := predB m p
  let Y := predY m B x.2.2.2.1 p.G p.Dt y.1.1 y.1.2.1 y.1.2.2
  let Yd := 200 * B * y.1.2.1
  (Y, Yd, absP Y, invE (absP Y) Yd, x.1, x.2.1, 8 * y.1.2.2)

theorem qArg_split (y : QA) : qArg5 (qArg4 (qArg3 (qArg2 (qArg1 (qArg0 y))))) = qArg y := rfl

abbrev QC := ℕ × QB
abbrev QD := ℕ × QC

def qFinish (y : QD) : Parts :=
  let E := y.1
  let ck := y.2.1
  let q := y.2.2
  let Y := q.1
  let Yd := q.2.1
  let b := q.2.2.1
  let e := q.2.2.2.1
  let I := if ck ≤ q.2.2.2.2.1 then E * (b + Yd - e * Yd) - Yd else 0
  floorP q.2.2.2.2.2.1 I Yd Y

def qMid (x : QIn) : QB := qArg (hqFull (x.1, x.2.2.1, x.2.2.2.2.2.1), x)

def qK (q : QB) : ℕ := (q.2.2.1 + q.2.1 - 1) / q.2.1

def qPow (y : QC) : ℕ × ℕ := (y.2.2.2.2.2.2.2, y.2.2.2.2.1)

def qChain (x : QIn) : Parts :=
  let q := qMid x
  let c := clogW (qK q)
  qFinish (capPow (qPow (c, q)), c, q)

theorem qChain_eq (x : QIn) : qChain x = pricePred x := by
  have hm : (qPred x).V = x.2.2.2.2.2.1 := rfl
  have h : capPow (qPow (clogW (qK (qMid x)), qMid x)) =
      2 ^ invE (absP (predY' x.1 x.2.2.1 x.2.2.2.1 (qPred x))) (predYd x.1 x.2.2.1 (qPred x)) :=
    capPow_eq _ _ (two_pow_invE _ _ _ _)
  unfold qChain
  dsimp only
  rw [h]
  have hv : x.2.2.2.2.2.1 = (qPred x).V := rfl
  simp only [qFinish, qK, qMid, qArg, hqFull, pricePred, predP, predY', predYd, invNum, hv]

def qPlan : Algorithm pricePred :=
  (((((call hPlan (fun x : QIn => (x.1, x.2.2.1, x.2.2.2.2.2.1))).map qArg).thenDo
    (call clogPlan qK)).thenDo (call powPlan qPow)).map qFinish).congr qChain_eq

/-! ## Precomputed slice constants

Loop lengths must be fields of the state, so the slice constants are computed
once: `n`, `m`, `f`, `len`, member start, `ncols`, header start, `nends`,
`nrows`, row start. -/

abbrev Env := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

namespace Env
variable (e : Env)
def n : ℕ := e.1
def m : ℕ := e.2.1
def fuel : ℕ := e.2.2.1
def len : ℕ := e.2.2.2.1
def mStart : ℕ := e.2.2.2.2.1
def ncols : ℕ := e.2.2.2.2.2.1
def hStart : ℕ := e.2.2.2.2.2.2.1
def nends : ℕ := e.2.2.2.2.2.2.2.1
def nrows : ℕ := e.2.2.2.2.2.2.2.2.1
def rStart : ℕ := e.2.2.2.2.2.2.2.2.2
end Env

def envOf (x : In) : Env :=
  (x.n, x.m, x.fuel, x.len, sliceStart x.1.2.2.1 x.block, x.ncols,
    sliceStart x.headers.1 x.block, x.nends, x.nrows, sliceStart x.rows.1 x.block)

/-- The constants and the data. -/
abbrev Wk := Env × In

def wk (x : In) : Wk := (envOf x, x)

namespace Wk
variable (w : Wk)
def member (j : ℕ) : CtxMember := Storage.read w.2.1.2.2.2 (w.1.mStart + j)
def primal (a : ℕ) : Parts := nz w.1.n (Storage.read w.2.state.1.1 a)
def header (c : ℕ) : ℕ × ℕ := Storage.read w.2.headers.2 (w.1.hStart + c)
def lend (c : ℕ) : ℕ :=
  if c < w.1.nends then Storage.read w.2.static.1.2.2.1 (w.1.hStart + c) else 0
def colStart (c : ℕ) : ℕ := if c = 0 then 0 else w.lend (c - 1)
def colCount (c : ℕ) : ℕ := min (w.lend c - w.colStart c) (w.1.nrows - w.colStart c)
def row (cs k : ℕ) : Incident.Row := Storage.read w.2.rows.2 (w.1.rStart + cs + k)
def mass (c : ℕ) : ℕ :=
  nzn w.1.n (w.header c).2 *
    (w.1.m + absP (nz w.1.n (Storage.read w.2.state.1.2.1 (w.header c).1).1))
def scatter (P : Parts) (bank : List Parts) (row : Incident.Row) : List Parts :=
  bank.set row.2.1
    (FixedGrid.add (Storage.read bank row.2.1) (rawMul (nz w.1.n row.2.2) P))
def colStep (s : ℕ × List Parts) (c : ℕ) : ℕ × List Parts :=
  (s.1 + w.mass c,
    (List.range (w.colCount c)).foldl
      (fun b k => w.scatter (w.2.price c) b (w.row (w.colStart c) k)) s.2)
end Wk

theorem colStep_wk (x : In) : (wk x).colStep = x.colStep := rfl

theorem primal_wk (x : In) (j : ℕ) :
    (wk x).primal ((wk x).member j).1 = x.primal (x.member j).1 := rfl

/-! ## The primal sum -/

def primalStep (w : Wk) (s j : ℕ) : ℕ := s + absP (w.primal (w.member j).1)

def sumPlan : Algorithm (fun x : Wk × ℕ =>
    (x.1, (List.range x.1.1.len).foldl (primalStep x.1) x.2)) :=
  foldPlan (fun w : Wk => w.1.len) primalStep

def primalPlan : Algorithm (fun w : Wk => (w, (List.range w.1.len).foldl (primalStep w) 0)) :=
  (sumPlan.prepare (fun w => (w, 0))).congr (fun _ => rfl)

/-! ## The columns -/

abbrev ColIn := Wk × (ℕ × List Parts) × ℕ

def qOf (y : ColIn) : QIn :=
  let w := y.1
  let j := (w.header y.2.2).1
  let col := Storage.read w.2.prices.2.2 j
  let z := Storage.read w.2.state.1.2.1 j
  (w.1.fuel, w.1.n, w.1.m, w.2.mu, nz w.1.n col.1, nz w.1.n z.1, nz w.1.n z.2.1,
    nzn w.1.n z.2.2)

/-- The row loop's read-only frame: data, column start and count, price, new
mass sum. -/
abbrev RowEnv := Wk × (ℕ × ℕ) × Parts × ℕ

def rowStart (y : Parts × ColIn) : RowEnv × List Parts :=
  ((y.2.1, (y.2.1.colStart y.2.2.2, y.2.1.colCount y.2.2.2), y.1,
    y.2.2.1.1 + y.2.1.mass y.2.2.2), y.2.2.1.2)

def rowStep (e : RowEnv) (b : List Parts) (k : ℕ) : List Parts :=
  e.1.scatter e.2.2.1 b (e.1.row e.2.1.1 k)

def rowsF (z : RowEnv × List Parts) : RowEnv × List Parts :=
  (z.1, (List.range z.1.2.1.2).foldl (rowStep z.1) z.2)

def rowsPlan : Algorithm rowsF :=
  (foldPlan (fun e : RowEnv => e.2.1.2) rowStep).congr (fun _ => rfl)

def colEnd (z : RowEnv × List Parts) : ℕ × List Parts := (z.1.2.2.2, z.2)

def colStart (y : ColIn) : RowEnv × List Parts := rowStart (pricePred (qOf y), y)

theorem colChain_gen (y : ColIn) (P : Parts) : colEnd (rowsF (rowStart (P, y))) =
    (y.2.1.1 + y.1.mass y.2.2, (List.range (y.1.colCount y.2.2)).foldl
      (fun b k => y.1.scatter P b (y.1.row (y.1.colStart y.2.2) k)) y.2.1.2) := rfl

theorem colChain_eq (y : ColIn) (h : pricePred (qOf y) = y.1.2.price y.2.2) :
    colEnd (rowsF (colStart y)) = y.1.colStep y.2.1 y.2.2 := by
  unfold colStart
  rw [colChain_gen, h]
  simp only [Wk.colStep]

/-- The prediction agrees with the source one when the constants are right. -/
def Good (w : Wk) : Prop := w.1 = envOf w.2

theorem price_qOf (y : ColIn) (h : Good y.1) : pricePred (qOf y) = y.1.2.price y.2.2 := by
  obtain ⟨⟨e, x⟩, s, c⟩ := y
  change e = envOf x at h
  subst h
  have h' : qPred (qOf ((envOf x, x), s, c)) =
      predIn x.n x.prices x.state (x.header c).1 := by
    unfold qPred qOf predIn
    rfl
  change pricePred (qOf ((envOf x, x), s, c)) = x.price c
  simp only [pricePred, In.price, h']
  rfl

/-- The column body as the plan computes it. -/
def colBody (y : ColIn) : ℕ × List Parts := colEnd (rowsF (colStart y))

def colPlan0 : Algorithm colStart :=
  ((call qPlan qOf).map rowStart).congr (fun y => by unfold colStart; rfl)

def colPlan : Algorithm colBody :=
  (colPlan0.thenDo rowsPlan).map colEnd

def colsPlan : Algorithm (fun x : Wk × (ℕ × List Parts) =>
    (x.1, (List.range x.1.1.ncols).foldl (fun s c => colBody (x.1, s, c)) x.2)) :=
  Algorithm.rangeCalls (fun w : Wk => w.1.ncols) (fun w s c => colBody (w, s, c)) colPlan

theorem colsBody_eq (x : In) :
    (fun s c => colBody (wk x, s, c)) = x.colStep := by
  funext s c
  exact colChain_eq (wk x, s, c) (price_qOf (wk x, s, c) rfl)

/-! ## The rate -/

abbrev R0 := Wk × ℕ
abbrev R1 := R0 × List Parts

def bankPlan : Algorithm (fun y : R0 => (y, List.replicate y.1.1.len ((0, 0) : Parts))) :=
  Algorithm.appendRowsDefault Parts (fun y : R0 => y.1.1.len)

def colsStart (z : R1) : (Wk × (ℕ × List Parts)) × ℕ := ((z.1.1, (0, z.2)), z.1.2)

def colsF (y : R0) : Wk × (ℕ × List Parts) × ℕ :=
  (y.1, (List.range y.1.1.ncols).foldl (fun s c => colBody (y.1, s, c))
    (0, List.replicate y.1.1.len (0, 0)), y.2)

def colsEnd (w : (Wk × (ℕ × List Parts)) × ℕ) : Wk × (ℕ × List Parts) × ℕ :=
  (w.1.1, w.1.2, w.2)

/-- After the column loop: data, mass sum and row sums, primal sum. -/
def colsAll : Algorithm colsF :=
  (((bankPlan.map colsStart).thenDo (colsPlan.first ℕ)).map colsEnd).congr (fun _ => rfl)

/-- Data, `Rn` and the row sums. -/
abbrev Mid := Wk × ℕ × List Parts

def rateArg (y : Wk × (ℕ × List Parts) × ℕ) : Ratio × Mid :=
  let w := y.1
  let Rn := w.2.rateN y.2.2 y.2.1.1
  (((Rn, 0), w.1.m * w.1.m), (w, Rn, y.2.1.2))

def rateF (y : Wk × (ℕ × List Parts) × ℕ) : Ratio × Mid :=
  (reduce (rateArg y).1, (rateArg y).2)

def ratePlan : Algorithm rateF :=
  ((reducePlan.first Mid).prepare rateArg).congr (fun _ => rfl)

/-! ## The members -/

abbrev MemIn := Mid × List Member × ℕ

def hOf (y : MemIn) : HIn :=
  (y.1.1.1.fuel, y.1.1.1.m, y.1.1.primal (y.1.1.member y.2.2).1)

abbrev MA := (Parts × ℕ × ℕ) × MemIn

abbrev MA1 := (Parts × Parts × Parts × ℕ) × MemIn

def ratioOf1 (y : MA) : MA1 :=
  let w := y.2.1.1
  let Rn := y.2.1.2.1
  let H := y.1.1
  ((scale Rn H, scale y.1.2.2 (Storage.read y.2.1.2.2 y.2.2.2), rawMul w.2.mu H,
    y.1.2.1 * Rn), y.2)

def ratioOf2 (y : MA1) : Ratio × MemIn :=
  let w := y.2.1.1
  ((FixedGrid.add y.1.1 (scale w.1.m (FixedGrid.sub y.1.2.1 y.1.2.2.1)), y.1.2.2.2), y.2)

def ratioOf (y : MA) : Ratio × MemIn :=
  let w := y.2.1.1
  let Rn := y.2.1.2.1
  let H := y.1.1
  ((FixedGrid.add (scale Rn H)
      (scale w.1.m (FixedGrid.sub (scale y.1.2.2 (Storage.read y.2.1.2.2 y.2.2.2))
        (rawMul w.2.mu H))), y.1.2.1 * Rn), y.2)

theorem ratioOf_split (y : MA) : ratioOf2 (ratioOf1 y) = ratioOf y := rfl

def putMember (y : Ratio × MemIn) : List Member :=
  let c := y.2.1.1.member y.2.2.2
  y.2.2.1.set y.2.2.2 (c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2, y.1)

def memberBody (y : MemIn) : List Member :=
  putMember (reduce (ratioOf (hqFull (hOf y), y)).1, (ratioOf (hqFull (hOf y), y)).2)

def memberPlan : Algorithm memberBody :=
  ((((call hPlan hOf).map ratioOf).thenDo (reducePlan.first MemIn)).map putMember).congr
    (fun _ => rfl)

def membersPlan : Algorithm (fun x : Mid × List Member =>
    (x.1, (List.range x.1.1.1.len).foldl (fun s j => memberBody (x.1, s, j)) x.2)) :=
  Algorithm.rangeCalls (fun e : Mid => e.1.1.len) (fun e s j => memberBody (e, s, j))
    memberPlan

theorem membersBody_eq (x : In) (Rn : ℕ) (bank : List Parts) :
    (fun s j => memberBody ((wk x, Rn, bank), s, j)) =
      fun s j => s.set j (x.out Rn bank j) := rfl

/-! ## Assembly -/

def outStart (y : Ratio × Mid) : Mid × Ratio := (y.2, y.1)

def allocPlan : Algorithm (fun y : Mid × Ratio =>
    ((y.1, List.replicate y.1.1.1.len (default : Member)), y.2)) :=
  (Algorithm.appendRowsDefault Member (fun e : Mid => e.1.1.len)).first Ratio

def finish (y : (Mid × List Member) × Ratio) : In × Packet :=
  (y.1.1.1.2, (y.1.1.1.2.packetHeader y.2, y.1.2))

def envPlan : Algorithm wk := Algorithm.act wk

theorem fill_set (f : ℕ → Member) (n k : ℕ) (hk : k ≤ n) :
    (List.range k).foldl (fun s j => s.set j (f j)) (List.replicate n default) =
      (List.range k).map f ++ List.replicate (n - k) default := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [List.foldl_cons, List.foldl_nil, hsub, List.replicate_succ,
      List.set_append_right _ _ (by simp)]
    simp

/-- The composed source function of the plan. -/
def chain (x : In) : In × Packet :=
  let w := wk x
  let y := rateF (colsEnd ((w, (List.range w.1.ncols).foldl (fun s c => colBody (w, s, c))
    (0, List.replicate w.1.len (0, 0))), (List.range w.1.len).foldl (primalStep w) 0))
  let e := y.2
  finish ((e, (List.range e.1.1.len).foldl (fun s j => memberBody (e, s, j))
    (List.replicate e.1.1.len default)), y.1)

theorem chain_eq (x : In) : chain x = (x, x.packet) := by
  have hc : (List.range (wk x).1.ncols).foldl (fun s c => colBody (wk x, s, c))
      (0, List.replicate (wk x).1.len (0, 0)) = x.cols := by
    rw [colsBody_eq]
    rfl
  have hs : (List.range (wk x).1.len).foldl (primalStep (wk x)) 0 = x.primalSum := rfl
  have hr : rateF (colsEnd ((wk x, x.cols), x.primalSum)) =
      (reduce ((x.rateN x.primalSum x.cols.1, 0), x.m * x.m),
        (wk x, x.rateN x.primalSum x.cols.1, x.cols.2)) := rfl
  have h := fill_set (x.out (x.rateN x.primalSum x.cols.1) x.cols.2) x.len x.len le_rfl
  rw [Nat.sub_self, List.replicate_zero, List.append_nil] at h
  unfold chain
  dsimp only
  rw [hc, hs, hr]
  dsimp only
  rw [membersBody_eq]
  exact congrArg (fun l => (x, (x.packetHeader
    (reduce ((x.rateN x.primalSum x.cols.1, 0), x.m * x.m)), l))) h

def gatherPlan : Algorithm (fun x : In => (x, x.packet)) :=
  ((((((((envPlan.thenDo primalPlan).thenDo colsAll).thenDo ratePlan).map outStart).thenDo
    allocPlan).thenDo (membersPlan.first Ratio)).map finish)).congr chain_eq

end BlockFlow.Word.BlockStep.Region.Gather
