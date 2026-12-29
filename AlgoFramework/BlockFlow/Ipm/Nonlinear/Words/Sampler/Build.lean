import BlockFlow.Ipm.Nonlinear.Words.Sampler.Contract
import BlockFlow.Gen.ColumnWords

/-! # Construct compact sampler tables for arbitrary blocks
The supplied column masses are primitive finite words. The existing
height, heap-loading and forest-packing algorithms compute every
descriptor and tree cell. The representation uses only ordered
block keys, exact scaled masses and omitted-zero support. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Sampler
open BlockFlow.Rbcd SaddleSystem
open Engine Engine.FixedGrid.Storage Engine.NaturalMassTree
open BlockFlow.Gen.NaturalSampler Finset

variable {p q : ℕ}

def ColumnMasses.columns (c : ColumnMasses p q) : Columns p :=
  ⟨c.len,fun j l => (c.key j l).val,c.mass⟩

def ColumnMasses.words (c : ColumnMasses p q) : LoadColumns.Input :=
  c.columns.words (height q)

/-- The actual packed word construction. -/
def buildTables (x : LoadColumns.Input) : SamplerTables :=
  PackForest.build (LoadColumns.build x)

def buildTablesPlan : Algorithm buildTables :=
  LoadColumns.plan.thenDo PackForest.plan

def ColumnMasses.tables (c : ColumnMasses p q) : SamplerTables :=
  buildTables c.words

-- Sketch: ordered compact block keys are injective, so each column
-- length is at most the total number of blocks.
theorem ColumnMasses.len_le (c : ColumnMasses p q)
    (ho : ∀ j, StrictMono (c.key j)) (j : Fin p) :
    c.len j≤q := by
  simpa using Fintype.card_le_of_injective (c.key j) (ho j).injective

theorem ColumnMasses.height_le (c : ColumnMasses p q)
    (ho : ∀ j, StrictMono (c.key j)) (j : Fin p) :
    height (c.len j)≤height q :=
  Nat.clog_mono_right 2 (c.len_le ho j)

-- Sketch: the common height cap accommodates every compact column.
-- The actual loader and packer therefore agree with the logical
-- compact columns and their original heap intervals.
theorem ColumnMasses.tables_eq (c : ColumnMasses p q)
    (ho : ∀ j, StrictMono (c.key j)) :
    c.tables=c.columns.tables := by
  unfold ColumnMasses.tables buildTables ColumnMasses.words
  rw [Columns.load_words c.columns (fun j => c.height_le ho j)]
  rfl

variable {S : SaddleSystem}

-- Sketch: the existing compact forest facts supply descriptor length,
-- height, support and heap bounds, exact key reads and tree validity.
-- The remaining four semantic fields are the supplied positive scale,
-- block ordering, omitted-zero support and represented masses.
theorem ColumnMasses.tables_rep (c : ColumnMasses S.p S.q) {σ : ℝ}
    (hσ : 0<σ) (ho : ∀ j, StrictMono (c.key j))
    (hs : ∀ j i, (∀ l,c.key j l≠i) → S.mBlock i j=0)
    (hm : ∀ j l, (c.mass j l:ℝ)/σ=S.mBlock (c.key j l) j) :
    SamplerTablesRep S σ c (height S.q) c.tables := by
  rw [c.tables_eq ho]
  let a := c.columns
  refine ⟨hσ,a.length,?_,?_,?_,?_,?_,?_,?_,ho,hs,hm,?_⟩
  · intro j
    rw [Columns.descriptor]
    rfl
  · intro j
    rw [Columns.descriptor]
    rfl
  · intro j
    rw [Columns.descriptor]
    exact c.height_le ho j
  · intro j
    rw [Columns.descriptor]
    exact fits (c.len j)
  · intro j
    rw [Columns.descriptor]
    exact a.keys_fit j
  · intro j
    rw [Columns.descriptor]
    exact a.heaps_fit j
  · intro j l
    rw [Columns.descriptor]
    exact a.key_at j l
  · intro j
    unfold columnHeap
    rw [Columns.descriptor]
    exact a.valid j

-- Sketch: the loader retains the input column count in both
-- descriptor length tables. Add the existing per-row/heap charge
-- and the exact prefix/descriptor packing charge.
def buildTablesWork (x : LoadColumns.Input) : Nat :=
  LoadColumns.work x+9*x.2.1.length+12

theorem buildTablesPlan_cost (x : LoadColumns.Input) :
    buildTablesPlan.cost x≤buildTablesWork x := by
  have hh : (LoadColumns.build x).2.1.1.length=x.2.1.length := by
    change (TreeShape.layout (LoadColumns.args x)).2.1.length=_
    simp [TreeShape.layout,TreeShape.sizes,TreeShape.table_eq,LoadColumns.args]
  change LoadColumns.plan.cost x+PackForest.plan.cost (LoadColumns.build x)≤_
  rw [PackForest.plan_cost,hh]
  exact (Nat.add_le_add_right (LoadColumns.cost_le x) _).trans (by
    change LoadColumns.work x+(8*x.2.1.length+x.2.1.length+12)≤_
    unfold buildTablesWork
    omega)

-- Sketch: the packed key buffer contains each original compact
-- column key once; the heap cells use the existing padding bound.
theorem ColumnMasses.tables_size (c : ColumnMasses p q)
    (ho : ∀ j, StrictMono (c.key j)) :
    c.tables.1.length=p ∧
    c.tables.2.1.length=∑ j,c.len j ∧
    c.tables.2.2.length≤4*(∑ j,c.len j)+2*p := by
  rw [c.tables_eq ho]
  let a := c.columns
  refine ⟨a.length,?_,?_⟩
  · rw [Columns.tables,Columns.input,PackForest.build_raw]
    simp [Columns.keys,Segments.encode,List.length_flatten,List.map_ofFn,Function.comp_def,
      List.sum_ofFn,ColumnMasses.columns]
  · rw [Columns.tables,Columns.input,PackForest.build_raw]
    change (Segments.encode a.heaps).2.length≤_
    have h := a.fit (height q)
    rw [a.sizes_eq] at h
    simpa [a,Segments.encode,List.length_flatten,LoadColumns.bound,Columns.words,Columns.lengths,
      List.sum_ofFn,ColumnMasses.columns] using h

-- Sketch: the actual word input has one compact weight per key and
-- one length per column; loading costs are proportional to these
-- entries times the common logarithmic tree height.
theorem ColumnMasses.tables_work (c : ColumnMasses p q) :
    buildTablesWork c.words≤(2*height q+80)*(p+∑ j,c.len j+1) := by
  have hl : c.words.2.1.length=p := by simp [ColumnMasses.words,Columns.words]
  have hw : c.words.2.2.2.length=∑ j,c.len j := by
    simp [ColumnMasses.words,Columns.words,List.length_flatten,Columns.lengths,
      List.sum_ofFn,ColumnMasses.columns]
  unfold buildTablesWork LoadColumns.work
  rw [hl,hw]
  change p*(1+(2*height q+4)+5)+57*p+34+
    (4*(∑ j,c.len j)+(∑ j,c.len j)*(2*(height q+1)+33))+9*p+12≤_
  ring_nf
  omega

end BlockFlow.Ipm.Nonlinear.Words.Sampler
