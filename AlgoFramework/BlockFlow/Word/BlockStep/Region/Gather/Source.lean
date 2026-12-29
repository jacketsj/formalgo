import BlockFlow.Word.BlockStep.Region.Gather.Math
import BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockSelect

/-! The gathered packet as indexed loops over the flat arrays: no slice of the
context or of the static table is copied. -/

namespace BlockFlow.Word.BlockStep.Region.Gather

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode reduce)
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTable (sliceStart sliceCount)
open BlockFlow.Word.BlockStep

/-- The static block data and the selected request. -/
abbrev In := BlockData × TickWords.Selected

namespace In

variable (x : In)

def block : ℕ := blockOf x.2

def state : Mutable := x.2.1.2.2

def static : TickWords.Static := x.2.2

def n : ℕ := x.static.2.2

def m : ℕ := max x.n 1

def fuel : ℕ := x.1.1.2.1.2.1

def prices : PriceTable := x.static.2.1

def mu : Parts := nz x.n x.prices.2.1

def head : BlockHead := Storage.read x.1.2.1 x.block

def len : ℕ := sliceCount x.1.2.2 x.block

def member (j : ℕ) : CtxMember := Storage.read x.1.2.2.2 (sliceStart x.1.2.2.1 x.block + j)

/-- The grid value numerator of the primal coordinate `a`. -/
def primal (a : ℕ) : Parts := nz x.n (Storage.read x.state.1.1 a)

def headers : GlobalBlockTable.HeaderSegment := x.static.1.2.1

def ncols : ℕ := sliceCount x.headers x.block

def header (c : ℕ) : ℕ × ℕ :=
  Storage.read x.headers.2 (sliceStart x.headers.1 x.block + c)

/-- Number of stored row ends of the block. -/
def nends : ℕ := sliceCount (x.headers.1, x.static.1.2.2.1) x.block

def rows : GlobalBlockTable.RowSegment := x.static.1.2.2.2

def nrows : ℕ := sliceCount x.rows x.block

def lend (c : ℕ) : ℕ :=
  if c < x.nends then Storage.read x.static.1.2.2.1 (sliceStart x.headers.1 x.block + c) else 0

def colStart (c : ℕ) : ℕ := if c = 0 then 0 else x.lend (c - 1)

def colCount (c : ℕ) : ℕ := min (x.lend c - x.colStart c) (x.nrows - x.colStart c)

def row (c k : ℕ) : Incident.Row :=
  Storage.read x.rows.2 (sliceStart x.rows.1 x.block + x.colStart c + k)

def column (c : ℕ) : Incident.Column :=
  ((x.header c).1, (x.header c).2, (List.range (x.colCount c)).map (x.row c))

/-! ## The passes -/

def price (c : ℕ) : Parts :=
  predP x.fuel x.n x.m x.mu (predIn x.n x.prices x.state (x.header c).1)

def mass (c : ℕ) : ℕ :=
  nzn x.n (x.header c).2 *
    (x.m + absP (nz x.n (Storage.read x.state.1.2.1 (x.header c).1).1))

/-- Add one row contribution to its member slot. -/
def scatter (P : Parts) (bank : List Parts) (row : Incident.Row) : List Parts :=
  bank.set row.2.1 (FixedGrid.add (Storage.read bank row.2.1) (rawMul (nz x.n row.2.2) P))

def colStep (s : ℕ × List Parts) (c : ℕ) : ℕ × List Parts :=
  (s.1 + x.mass c,
    (List.range (x.colCount c)).foldl (fun b k => x.scatter (x.price c) b (x.row c k)) s.2)

def bank0 : List Parts := List.replicate x.len (0, 0)

/-- The mass sum and the row sums. -/
def cols : ℕ × List Parts := (List.range x.ncols).foldl x.colStep (0, x.bank0)

def primalSum : ℕ :=
  (List.range x.len).foldl (fun s j => s + absP (x.primal (x.member j).1)) 0

/-- The block rate over `m ^ 2`. -/
def rateN (primalSum massSum : ℕ) : ℕ :=
  200 * (x.len * (x.m * x.m) + (primalSum + nzn x.n x.head.2.2.2) * x.m + massSum)

def out (Rn : ℕ) (bank : List Parts) (j : ℕ) : Member :=
  let c := x.member j
  (c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2,
    reduce (rhsRatio x.fuel x.m Rn x.mu (x.primal c.1) (Storage.read bank j)))

def packetHeader (rate : Ratio) : Header :=
  ((x.head.1, x.head.2.1), x.1.1.1,
    (x.1.1.2.1.1, x.fuel, x.head.2.2.1, x.1.1.2.1.2.2),
    (x.1.1.2.2.1.1, x.1.1.2.2.1.2, x.n),
    (x.1.1.2.2.2.1.1, x.1.1.2.2.2.1.2.1, x.1.1.2.2.2.1.2.2, rate), x.1.1.2.2.2.2)

/-- The packet as the word program builds it. -/
def packet : Packet :=
  let t := x.cols
  let Rn := x.rateN x.primalSum t.1
  (x.packetHeader (reduce ((Rn, 0), x.m * x.m)),
    (List.range x.len).map (x.out Rn t.2))

end In

/-! ## Equality with `gather` -/

open In

theorem slice_cells {A : Type} [Inhabited A] (z : List ℕ × List A) (i : ℕ) :
    Segments.slice z i =
      (List.range (sliceCount z i)).map (fun j => Storage.read z.2 (sliceStart z.1 i + j)) := by
  rw [Segments.slice_eq_items]
  change (List.range (Segments.rowLength z i)).map (fun j => Segments.entry z i j default) = _
  apply List.map_congr_left
  intro j hj
  unfold Segments.entry
  rw [if_pos (List.mem_range.mp hj)]
  rfl

theorem read_range {A : Type} [Inhabited A] (f : ℕ → A) (c j : ℕ) :
    Storage.read ((List.range c).map f) j = if j < c then f j else default := by
  unfold Storage.read Coordinates.read
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [List.getElem?_eq_none (by simpa using h)]
    rfl

theorem getD_eq_read {A : Type} [Inhabited A] (xs : List A) (j : ℕ) :
    xs.getD j default = Storage.read xs j := by
  unfold Storage.read Coordinates.read
  simp [List.getD_eq_getElem?_getD]

variable (x : In)

theorem column_eq {c : ℕ} (hc : c < x.ncols) :
    (let loc := GlobalBlockTable.output (x.static.1, x.block)
     ((loc.2.1.getD c default).1, (loc.2.1.getD c default).2,
       Segments.slice (loc.2.2.1, loc.2.2.2) c)) = x.column c := by
  have hh : (Segments.slice x.headers x.block).getD c default = x.header c := by
    rw [getD_eq_read, slice_cells, read_range, if_pos (show c < sliceCount _ _ from hc)]
    rfl
  have hends : ∀ d, Storage.read (Segments.slice (x.headers.1, x.static.1.2.2.1) x.block) d =
      x.lend d := by
    intro d
    rw [slice_cells, read_range]
    rfl
  have hlen : (Segments.slice x.rows x.block).length = x.nrows := by
    rw [slice_cells, List.length_map, List.length_range]
    rfl
  have hs : sliceStart (Segments.slice (x.headers.1, x.static.1.2.2.1) x.block) c =
      x.colStart c := by
    unfold sliceStart In.colStart
    split
    · rfl
    · exact hends _
  change (((Segments.slice x.headers x.block).getD c default).1,
    ((Segments.slice x.headers x.block).getD c default).2,
    Segments.slice (Segments.slice (x.headers.1, x.static.1.2.2.1) x.block,
      Segments.slice x.rows x.block) c) = _
  rw [hh]
  unfold In.column
  refine congrArg (fun l => ((x.header c).1, (x.header c).2, l)) ?_
  have hcount : sliceCount (Segments.slice (x.headers.1, x.static.1.2.2.1) x.block,
      Segments.slice x.rows x.block) c = x.colCount c := by
    unfold sliceCount In.colCount
    dsimp only
    rw [hs, hends, hlen]
  rw [slice_cells, hcount]
  apply List.map_congr_left
  intro k hk
  have hk' : k < x.colCount c := List.mem_range.mp hk
  have hlt : x.colStart c + k < sliceCount x.rows x.block := by
    change _ < x.nrows
    unfold In.colCount at hk'
    omega
  dsimp only
  rw [hs, slice_cells x.rows, read_range, if_pos hlt]
  unfold In.row
  rw [Nat.add_assoc]

theorem columnsAt_eq : columnsAt x.static x.block = (List.range x.ncols).map x.column := by
  have hn : (GlobalBlockTable.output (x.static.1, x.block)).2.1.length = x.ncols := by
    change (Segments.slice x.headers x.block).length = _
    rw [slice_cells, List.length_map, List.length_range]
    rfl
  unfold columnsAt
  dsimp only
  rw [hn]
  apply List.map_congr_left
  intro c hc
  exact column_eq x (List.mem_range.mp hc)

theorem members_eq : Segments.slice x.1.2.2 x.block = (List.range x.len).map x.member :=
  slice_cells _ _

/-! ### The scatter -/

theorem length_scatter (P : Parts) (bank : List Parts) (row : Incident.Row) :
    (x.scatter P bank row).length = bank.length := by
  simp [In.scatter]

theorem read_scatter (P : Parts) (bank : List Parts) (row : Incident.Row)
    (hb : bank.length = x.len) {j : ℕ} (hj : j < x.len) :
    rq (Storage.read (x.scatter P bank row) j) =
      rq (Storage.read bank j) + if row.2.1 = j then rq (nz x.n row.2.2) * rq P else 0 := by
  unfold In.scatter
  by_cases h : row.2.1 = j
  · subst h
    rw [if_pos rfl]
    have hl : row.2.1 < bank.length := by omega
    have : Storage.read (bank.set row.2.1
        (FixedGrid.add (Storage.read bank row.2.1) (rawMul (nz x.n row.2.2) P))) row.2.1 =
        FixedGrid.add (Storage.read bank row.2.1) (rawMul (nz x.n row.2.2) P) := by
      conv_lhs => unfold Storage.read Coordinates.read
      rw [List.getElem?_set_self hl]
      rfl
    rw [this, rq_add, rq_rawMul]
  · rw [if_neg h, add_zero]
    congr 1
    unfold Storage.read Coordinates.read
    rw [List.getElem?_set_ne h]

theorem read_scatters (P : Parts) (rows : List Incident.Row) (bank : List Parts)
    (hb : bank.length = x.len) :
    (rows.foldl (x.scatter P) bank).length = x.len ∧
      ∀ j < x.len, rq (Storage.read (rows.foldl (x.scatter P) bank) j) =
        rq (Storage.read bank j) +
          ((rows.filter fun row => row.2.1 = j).map
            fun row => rq (nz x.n row.2.2) * rq P).sum := by
  induction rows generalizing bank with
  | nil => exact ⟨hb, fun j _ => by simp⟩
  | cons row rows ih =>
    have hb' := (length_scatter x P bank row).trans hb
    obtain ⟨hl, hv⟩ := ih _ hb'
    refine ⟨hl, fun j hj => ?_⟩
    rw [List.foldl_cons, hv j hj, read_scatter x P bank row hb hj, List.filter_cons]
    by_cases h : row.2.1 = j
    · simp only [h, decide_true, if_true, List.map_cons, List.sum_cons]
      ring
    · simp only [h, decide_false, Bool.false_eq_true, if_false, add_zero]

/-- Row sum of member `j` in the columns listed by `cs`. -/
def rowSum (j c : ℕ) : ℚ :=
  ((((List.range (x.colCount c)).map (x.row c)).filter fun row => row.2.1 = j).map
    fun row => rq (nz x.n row.2.2) * rq (x.price c)).sum

theorem colStep_fold (cs : List ℕ) (s : ℕ × List Parts) (hb : s.2.length = x.len) :
    (cs.foldl x.colStep s).1 = s.1 + (cs.map x.mass).sum ∧
      (cs.foldl x.colStep s).2.length = x.len ∧
      ∀ j < x.len, rq (Storage.read (cs.foldl x.colStep s).2 j) =
        rq (Storage.read s.2 j) + (cs.map (rowSum x j)).sum := by
  induction cs generalizing s with
  | nil => exact ⟨by simp, hb, fun j _ => by simp⟩
  | cons c cs ih =>
    have hfold : (x.colStep s c).2 =
        ((List.range (x.colCount c)).map (x.row c)).foldl (x.scatter (x.price c)) s.2 := by
      rw [List.foldl_map]
      rfl
    obtain ⟨hl, hv⟩ := read_scatters x (x.price c)
      ((List.range (x.colCount c)).map (x.row c)) s.2 hb
    rw [← hfold] at hl hv
    obtain ⟨h1, h2, h3⟩ := ih (x.colStep s c) hl
    refine ⟨?_, h2, fun j hj => ?_⟩
    · rw [List.foldl_cons, h1, List.map_cons, List.sum_cons, ← Nat.add_assoc]
      rfl
    · rw [List.foldl_cons, h3 j hj, hv j hj, List.map_cons, List.sum_cons, rowSum]
      ring

theorem cols_mass : x.cols.1 = ((List.range x.ncols).map x.mass).sum := by
  have h := (colStep_fold x (List.range x.ncols) (0, x.bank0) (by simp [In.bank0])).1
  rw [Nat.zero_add] at h
  exact h

theorem cols_row {j : ℕ} (hj : j < x.len) :
    rq (Storage.read x.cols.2 j) = ((List.range x.ncols).map (rowSum x j)).sum := by
  have h := (colStep_fold x (List.range x.ncols) (0, x.bank0) (by simp [In.bank0])).2.2 j hj
  have h0 : Storage.read x.bank0 j = (0, 0) := by
    unfold Storage.read Coordinates.read In.bank0
    rw [List.getElem?_replicate]
    simp [hj]
  dsimp only at h
  rw [h0] at h
  simpa [rq, In.cols] using h

theorem foldl_add_sum (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun s j => s + f j) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem primalSum_eq :
    x.primalSum = ((List.range x.len).map fun j => absP (x.primal (x.member j).1)).sum := by
  unfold In.primalSum
  rw [foldl_add_sum, Nat.zero_add]

/-! ### Rates and right sides -/

theorem cast_sum_div (f : ℕ → ℕ) (g : ℕ → ℚ) (d : ℚ) (l : List ℕ)
    (h : ∀ j ∈ l, g j = (f j : ℚ) / d) : (l.map g).sum = ((l.map f).sum : ℚ) / d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_div,
      h a (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem mpos : 0 < x.m := by unfold In.m; omega

theorem rateQ_eq :
    rateQ x.n x.head.2.2.2 (Segments.slice x.1.2.2 x.block) (columnsAt x.static x.block)
        x.state = (x.rateN x.primalSum x.cols.1 : ℚ) / (x.m : ℚ) ^ 2 := by
  have hm : (0 : ℚ) < x.m := by exact_mod_cast mpos x
  have h1 : ((Segments.slice x.1.2.2 x.block).map
      fun c => |gridVal x.n (Storage.read x.state.1.1 c.1)|).sum =
      (x.primalSum : ℚ) / x.m := by
    rw [members_eq, List.map_map, primalSum_eq]
    refine cast_sum_div _ _ _ _ (fun j _ => ?_)
    rw [Function.comp_apply, gridVal_eq, abs_div, rq_abs]
    rw [abs_of_pos (show (0 : ℚ) < (max x.n 1 : ℕ) from hm)]
    rfl
  have h2 : ((columnsAt x.static x.block).map fun col => (col.2.1 : ℚ) / x.n *
      (1 + |gridVal x.n (Storage.read x.state.1.2.1 col.1).1|)).sum =
      (x.cols.1 : ℚ) / (x.m : ℚ) ^ 2 := by
    rw [columnsAt_eq, List.map_map, cols_mass]
    refine cast_sum_div _ _ _ _ (fun c _ => ?_)
    rw [Function.comp_apply, div_grid, gridVal_eq, abs_div, rq_abs]
    rw [abs_of_pos (show (0 : ℚ) < (max x.n 1 : ℕ) from hm)]
    change (nzn x.n (x.header c).2 : ℚ) / (x.m : ℚ) *
      (1 + (absP (nz x.n (Storage.read x.state.1.2.1 (x.header c).1).1) : ℚ) / x.m) = _
    unfold In.mass
    push_cast
    field_simp
  have h3 : (Segments.slice x.1.2.2 x.block).length = x.len := by
    rw [members_eq, List.length_map, List.length_range]
  unfold rateQ
  rw [h1, h2, h3, div_grid x.n x.head.2.2.2]
  change 200 * ((x.len : ℚ) + (x.primalSum : ℚ) / x.m + (nzn x.n x.head.2.2.2 : ℚ) / x.m +
    (x.cols.1 : ℚ) / (x.m : ℚ) ^ 2) = _
  unfold In.rateN
  push_cast
  field_simp
  ring

theorem numerQ_eq {j : ℕ} (hj : j < x.len) (a : ℕ) :
    numerQ x.fuel x.n x.prices (columnsAt x.static x.block) x.state j a =
      rq (Storage.read x.cols.2 j) / (x.m : ℚ) ^ 2 -
        rq x.mu / x.m * qH x.fuel (rq (x.primal a) / x.m) := by
  have hsum : ((columnsAt x.static x.block).map fun col =>
      ((col.2.2.filter fun row => row.2.1 = j).map
        fun row => gridVal x.n row.2.2 * predictQ x.fuel x.n x.prices x.state col.1).sum).sum =
      rq (Storage.read x.cols.2 j) / (x.m : ℚ) ^ 2 := by
    rw [columnsAt_eq, List.map_map, cols_row x hj, div_eq_mul_inv, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    rw [Function.comp_apply]
    unfold rowSum
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun row _ => ?_)
    change gridVal x.n row.2.2 * predictQ x.fuel x.n x.prices x.state (x.header c).1 = _
    rw [gridVal_eq, predictQ_eq]
    change rq (nz x.n row.2.2) / (x.m : ℚ) * (rq (x.price c) / (x.m : ℚ)) = _
    ring
  unfold numerQ
  rw [hsum, gridVal_eq, gridVal_eq]
  rfl

theorem rateN_pos {j : ℕ} (hj : j < x.len) (a b : ℕ) : 0 < x.rateN a b := by
  unfold In.rateN
  have h1 := Nat.mul_pos (mpos x) (mpos x)
  have h2 := Nat.mul_pos (show 0 < x.len by omega) h1
  omega

theorem packet_eq : x.packet = gather x.1 x.static x.state x.block := by
  have hm : 0 < x.m := mpos x
  have hhead : x.1.2.1.getD x.block default = x.head := getD_eq_read _ _
  have hrate : rateQ x.n x.head.2.2.2 (Segments.slice x.1.2.2 x.block)
      (columnsAt x.static x.block) x.state =
      decode ((x.rateN x.primalSum x.cols.1, 0), x.m * x.m) := by
    rw [rateQ_eq, Engine.RationalWords.decode_eq]
    simp [MachineKit.Signed.domain_decode, pow_two]
  unfold gather In.packet
  dsimp only
  rw [hhead]
  change (x.packetHeader (reduce ((x.rateN x.primalSum x.cols.1, 0), x.m * x.m)),
    (List.range x.len).map (x.out (x.rateN x.primalSum x.cols.1) x.cols.2)) = _
  refine Prod.ext ?_ ?_
  · change x.packetHeader _ = x.packetHeader (encode (rateQ x.n x.head.2.2.2
      (Segments.slice x.1.2.2 x.block) (columnsAt x.static x.block) x.state))
    rw [hrate, Engine.RationalWords.reduce_eq]
  · change (List.range x.len).map (x.out (x.rateN x.primalSum x.cols.1) x.cols.2) =
      (Segments.slice x.1.2.2 x.block).mapIdx fun j c =>
        (c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2,
          encode (qH x.fuel (gridVal x.n (Storage.read x.state.1.1 c.1)) +
            numerQ x.fuel x.n x.prices (columnsAt x.static x.block) x.state j c.1 /
              rateQ x.n x.head.2.2.2 (Segments.slice x.1.2.2 x.block)
                (columnsAt x.static x.block) x.state))
    rw [hrate]
    have hmap : ∀ f : ℕ → CtxMember → Member,
        (Segments.slice x.1.2.2 x.block).mapIdx f =
          (List.range x.len).map (fun j => f j (x.member j)) := by
      intro f
      rw [members_eq]
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        simp
    rw [hmap]
    apply List.map_congr_left
    intro j hj
    have hj' : j < x.len := List.mem_range.mp hj
    have hR := rateN_pos x hj' x.primalSum x.cols.1
    unfold In.out
    dsimp only
    rw [Engine.RationalWords.reduce_eq, decode_rhsRatio _ _ _ hm hR, numerQ_eq x hj',
      gridVal_eq]
    have hd : decode ((x.rateN x.primalSum x.cols.1, 0), x.m * x.m) =
        (x.rateN x.primalSum x.cols.1 : ℚ) / (x.m : ℚ) ^ 2 := by
      rw [Engine.RationalWords.decode_eq]
      simp [MachineKit.Signed.domain_decode, pow_two]
    rw [hd]
    rfl

end BlockFlow.Word.BlockStep.Region.Gather
