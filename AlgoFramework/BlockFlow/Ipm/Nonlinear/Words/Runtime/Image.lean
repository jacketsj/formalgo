import BlockFlow.Ipm.Nonlinear.Words.Runtime.Seed

/-! # The reset image from compact columns and block member records -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.Seed
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored Finset

variable {S : SaddleSystem} {n D K : ℕ} {t : Trial S D K}
    {a : Layout} {pt : PriceTable} {cols : Sampler.ColumnMasses S.p S.q}

def weight (S : SaddleSystem) (n : ℕ) (cols : Sampler.ColumnMasses S.p S.q) (j : Fin S.p) :=
  weighted n (entries S cols j)

def column (S : SaddleSystem) (n : ℕ) (pt : PriceTable)
    (cols : Sampler.ColumnMasses S.p S.q) (j : Fin S.p) :=
  let c := Storage.read pt.2.2 j.val
  Updates.columnUpdate j.val n (0,0) c.1 c.2 ((0,0),weight S n cols j)

abbrev Rows (S : SaddleSystem) := Fin S.q → List (Fin S.N)

def leaf (S : SaddleSystem) (n : ℕ) (pt : PriceTable) (cols : Sampler.ColumnMasses S.p S.q)
    (members : Rows S) (offset : Fin S.N → Parts) : Fin (S.p+S.q+S.p) → ℕ :=
  Fin.addCases (Fin.addCases (fun j => (column S n pt cols j).2.2.2.1)
    (fun i => BlockMass.mass (n,(members i).map fun c => ((0,0),offset c))))
    (fun j => (column S n pt cols j).2.2.2.2)

def image (S : SaddleSystem) (n : ℕ) (a : Layout) (pt : PriceTable)
    (cols : Sampler.ColumnMasses S.p S.q) (members : Rows S)
    (offset : Fin S.N → Parts) : Reset.Input :=
  (S.N,List.ofFn (weight S n cols),a.h,a.N,List.ofFn (leaf S n pt cols members offset))

theorem image_valid (hs : 2^t.sampleBits ≤ n) (hp : pt.Rep t n)
    (ht : Sampler.SamplerTablesRep (t.grid n hs).mag.system n cols a.H a.tables)
    (hpower : a.N=2^a.h) (hfit : S.p+S.q+S.p ≤ a.N)
    (members : Rows S) (huniq : ∀ i, (members i).Nodup)
    (hmem : ∀ i c, c ∈ members i ↔ S.blk c=i)
    (offset : Fin S.N → Parts)
    (hoff : ∀ c, value n (offset c) = (t.grid n hs).mag.system.F 0 c) :
    InitialData (t.grid n hs) n a (image S n a pt cols members offset) := by
  let T := (t.grid n hs).mag.system
  have hn : 0<n := Nat.one_le_two_pow.trans hs
  have hw (j : Fin S.p) : (weight S n cols j : ℝ)/(n:ℝ)^2 =
      ∑ i, T.mBlock i j*T.bCoef 0 i := weighted_value hn ht j
  have hc (j : Fin S.p) :
      ((column S n pt cols j).2.2.2.1 : ℝ)/(n:ℝ)^2 = T.priceRate 0 0 j ∧
      ((column S n pt cols j).2.2.2.2 : ℝ)/(n:ℝ)^2 = 200*T.aCoef 0 j*T.colTotal j := by
    unfold column
    rw [hp.column j]
    apply columnUpdate_mass T hn 0 0 j
    · simp [value,raw]
    · change |value n (truncateReal n (S.g j))| = |(|value n (truncateReal n (S.g j))|)|
      rw [abs_abs]
    · exact hw j
    · exact PriceTable.column_total S hn j
  refine ⟨rfl,List.length_ofFn,rfl,rfl,hpower,hfit,List.length_ofFn,?_,?_⟩
  · intro l
    have hread := congrFun (Engine.Coordinates.vector_materialize
      (leaf S n pt cols members offset)) l
    change ((Storage.read (List.ofFn (leaf S n pt cols members offset)) l.val : ℕ) : ℝ) /
      (n:ℝ)^2 = T.leafWeight 0 0 l
    change Storage.read (List.ofFn (leaf S n pt cols members offset)) l.val =
      leaf S n pt cols members offset l at hread
    rw [hread]
    clear hread
    induction l using Fin.addCases with
    | right j =>
      simp only [leaf,Fin.addCases_right]
      exact (hc j).2.trans (Cache.leaf_col T 0 0 j).symm
    | left l =>
      induction l using Fin.addCases with
      | left j =>
        simp only [leaf,Fin.addCases_left]
        exact (hc j).1.trans (Cache.leaf_price T 0 0 j).symm
      | right i =>
        simp only [leaf,Fin.addCases_left,Fin.addCases_right]
        refine Eq.trans ?_ (Cache.leaf_block T 0 0 i).symm
        exact BlockMass.block_value (S := T) n hn i (members i) (huniq i) (hmem i)
          (fun _ => (0,0)) offset 0 (by intros; simp [value,raw]) (fun c _ => hoff c)
  · intro j
    have hread := congrFun (Engine.Coordinates.vector_materialize (weight S n cols)) j
    exact (congrArg (fun k : ℕ => (k:ℝ)/(n:ℝ)^2) hread).trans (hw j)

end BlockFlow.Ipm.Nonlinear.Words.Runtime.Seed
