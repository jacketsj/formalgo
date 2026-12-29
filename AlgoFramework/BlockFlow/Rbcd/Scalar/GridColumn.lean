import BlockFlow.Rbcd.Scalar.GridPrice
import BlockFlow.Gen.BregGrid.PricePrecision

/-! Mathematical interpretation of the cached finite column pair. The
proof ranges over the full column, including zero entries; the machine
receives only its two exact integer totals. A sparse update changes
one represented row's contribution by the checked replacement law. -/

namespace BlockFlow.Rbcd.ScalarData
open BlockFlow Impl SaddleSystem Gen.BregGrid Finset
open Engine.FixedGrid Engine.FixedGrid.Price

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

/-- Full mathematical column in primal-coordinate order. Zero entries
have zero contributions to both exact integer sums. -/
noncomputable def columnRows (S : SaddleSystem) (r : Fin S.N → ℝ) (j : Fin S.p) : List Dot.RealRow :=
  List.ofFn fun c : Fin S.N => (S.M c j,r c,r c)

theorem columnRows_dot (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    ((columnRows S r j).map Dot.realRowDot).sum = (predictParams S r v j).dot := by
  unfold columnRows
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

theorem columnRows_weight (hd : d.Rep S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (j : Fin S.p) : ((columnRows S r j).map Dot.realRowWeight).sum = (predictParams S r v j).weight := by
  unfold columnRows
  rw [List.map_ofFn,List.sum_ofFn]
  let e : Fin S.q ≃ Fin S.N := ⟨d.coord,S.blk,hd.1,hd.2.1⟩
  change (∑ c : Fin S.N, |S.M c j| * (1 + |r c|)) = _
  rw [← Equiv.sum_comp e]
  change (∑ i : Fin S.q, |S.M (d.coord i) j| * (1 + |r (d.coord i)|)) =
    ∑ i, S.mBlock i j * S.bCoef r i
  apply sum_congr rfl
  intro i _
  rw [mBlock_eq_coord S d hd,bCoef_eq_coord S d hd]

/-- Interpret exact finite column totals at the current mathematical
state, with a uniform rounded-entry error. Column length is used only
in the bound; the predicted-price program never traverses this list. -/
theorem cachedApprox_of_column (hd : d.Rep S) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (j : Fin S.p) {x : CachedInput} {rows : List Dot.Row} {q M D : ℝ}
    (hS : 0 < x.2.1.1) (hunit : 1 / (x.2.1.1 : ℝ) ≤ q)
    (hcache : x.2.2 = Dot.totals x.2.1.1 rows)
    (hrows : List.Forall₂ (Dot.ApproxRow x.2.1.1 q M) rows (columnRows S r j))
    (hbase : |value x.2.1.1 x.2.1.2.1 - v j| ≤ q)
    (hg : |value x.2.1.1 x.2.1.2.2.1 - S.g j| ≤ q)
    (hmu : |value x.2.1.1 x.2.1.2.2.2 - S.mu| ≤ q)
    (hv : |v j| ≤ M) (hgB : |S.g j| ≤ M) (hμ : |S.mu| ≤ M)
    (hdot : |S.MT r j| ≤ D) (hM : 1 ≤ M) (hq1 : q ≤ 1)
    (hN : (S.N : ℝ) ≤ M) :
    (predictParams S r v j).Approx (cachedPrepare x) q (3 * M ^ 2 * q) (4 * M ^ 2 * q) M D := by
  have hlen : rows.length = S.N := by simpa [columnRows] using hrows.length_eq
  have ht := Dot.totals_approx hS hrows
  rw [columnRows_dot (v := v),columnRows_weight hd (v := v),hlen] at ht
  have hq : 0 ≤ q := (abs_nonneg _).trans hbase
  have herr := dotErrors_le hM hq hq1 (Nat.cast_nonneg S.N) hN
  have hd' := ht.1.trans herr.1
  have hw' := ht.2.trans herr.2
  rw [← hcache] at hd' hw'
  have hw : 0 ≤ (predictParams S r v j).weight := by
    rw [← columnRows_weight hd]
    unfold columnRows
    rw [List.map_ofFn,List.sum_ofFn]
    exact sum_nonneg (fun c _ => mul_nonneg (abs_nonneg _) (by positivity))
  exact ⟨hS,hunit,hbase,hg,hmu,rfl,hd',hw',hv,hgB,hμ,hdot,hw⟩

end BlockFlow.Rbcd.ScalarData
