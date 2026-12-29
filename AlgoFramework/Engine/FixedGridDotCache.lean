import Engine.FixedGridDotPlan

/-! Update an exact sparse column's two integer accumulators when one
row changes. Keeping the squared-grid totals avoids rounding drift
across repeated sparse updates and avoids rescanning an entire column
when a predicted price is needed. -/

namespace Engine.FixedGrid.Dot

/-- Replace one row's two contributions. The natural weight subtraction
is exact whenever the removed row is present in the cached column. -/
def replaceTotals (S : Nat) (z : Totals) (old new : Row) : Totals :=
  (add (sub z.1 (rowDot old)) (rowDot new),z.2 - rowWeight S old + rowWeight S new)

private theorem raw_inj {p q : Parts} (hp : canonical p) (hq : canonical q)
    (h : raw p = raw q) : p = q := by
  rw [raw_eq_signed,raw_eq_signed] at h
  have he : MachineKit.Signed.domain.decode p = MachineKit.Signed.domain.decode q := by
    exact_mod_cast h
  calc
    p = normalize p := (canonical_normalize p hp).symm
    _ = normalize q := by rw [normalize_eq_signed,normalize_eq_signed,he]
    _ = q := canonical_normalize q hq

/-- The local constant-word update preserves the exact column totals.
The prefix and suffix of the column need not be visited. -/
theorem replaceTotals_eq (S : Nat) (before after : List Row) (old new : Row) :
    replaceTotals S (totals S (before ++ old :: after)) old new =
      totals S (before ++ new :: after) := by
  apply Prod.ext
  · apply raw_inj (normalize_canonical _) (totals_canonical _ _)
    change raw (add (sub (totals S (before ++ old :: after)).1 (rowDot old)) (rowDot new)) = _
    rw [raw_add,raw_sub,totals_raw,totals_raw]
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,rowDot,raw_rawMul]
    ring
  · change (totals S (before ++ old :: after)).2 - rowWeight S old + rowWeight S new = _
    rw [totals_weight,totals_weight]
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega

abbrev ReplaceInput := Nat × Totals × Row × Row

theorem replaceSolves : (Algorithm.act (fun x : ReplaceInput =>
    replaceTotals x.1 x.2.1 x.2.2.1 x.2.2.2)).kernel.Solves
    (fun x y => y = replaceTotals x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => 1) :=
  (Algorithm.act (fun x : ReplaceInput => replaceTotals x.1 x.2.1 x.2.2.1 x.2.2.2)).correct

build_word replaceCompiled from replaceSolves

end Engine.FixedGrid.Dot
