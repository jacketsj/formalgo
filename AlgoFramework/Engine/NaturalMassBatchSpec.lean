import Engine.NaturalMassBatchLoad

/-!
# Specification of the batch loader

The input size and weight rows are ordinary length-prefixed data.
Only the output allocation, capacity and height bounds must agree
with the requested heap layout.
-/

namespace Engine.NaturalMassTree.BatchLoad

theorem weights_eq (x : Input) (i : Nat) :
    weights x i = ((Segments.decode x.1)[i]?).getD [] := by
  rw [Segments.decode_row_items]
  rfl

theorem count_pack (x : Input) : count (pack x) = count x := Segments.prefixEnds_length _ _

/-- The total storage is the sum of the individual heap sizes. -/
def encode (xs : List (List Nat)) (ds : List (Nat × Nat)) (H : Nat) : Input :=
  (Segments.countEncode xs, ds, H, (ds.map (fun d => 2 * d.2)).sum)

def loaded (ws : List Nat) (d : Nat × Nat) := load (d.1, d.2, ws)

variable {p : Nat} (ws : Fin p → List Nat) (d : Fin p → Nat × Nat) (H : Nat)

def batch := encode (List.ofFn ws) (List.ofFn d) H

theorem weights_at (j : Fin p) :
    weights (pack (batch ws d H)) j.val = ws j := by
  rw [weights_eq]
  simp [pack, batch, encode]

theorem width_at (j : Fin p) :
    width (pack (batch ws d H)) j.val = (ws j).length := by
  rw [← weights_at ws d H j]
  simp [weights]

theorem row_at (j : Fin p) (hH : (d j).1 ≤ H) (hN : (d j).2 ≤ 2 * (ws j).length + 1) :
    row (pack (batch ws d H)) j.val = loaded (ws j) (d j) := by
  have hd : (pack (batch ws d H)).2.1.getD j.val (0, 0) = d j := by
    simp [batch, pack, encode, List.getD_eq_getElem?_getD]
  unfold row arg dims loaded
  rw [hd, width_at, weights_at]
  simp only [show (pack (batch ws d H)).2.2.1 = H from rfl, Nat.min_eq_right hH,
    Nat.min_eq_right hN]

theorem rows_eq (hH : ∀ j, (d j).1 ≤ H)
    (hN : ∀ j, (d j).2 ≤ 2 * (ws j).length + 1) :
    (List.range (count (pack (batch ws d H)))).map (row (pack (batch ws d H))) =
      List.ofFn (fun j => loaded (ws j) (d j)) := by
  have hc : count (pack (batch ws d H)) = p := by
    rw [count_pack]
    simp [count, batch, encode, Segments.countEncode]
  rw [hc]
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < p := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact row_at ws d H ⟨i, hi'⟩ (hH _) (hN _)

theorem build_batch (hH : ∀ j, (d j).1 ≤ H)
    (hN : ∀ j, (d j).2 ≤ 2 * (ws j).length + 1) :
    build (batch ws d H) = (List.ofFn (fun j => loaded (ws j) (d j))).flatten := by
  have he := congrArg List.flatten (rows_eq ws d H hH hN)
  rw [← List.flatMap_def] at he
  rw [build, EmitRows.build_eq, he]
  rw [he, List.length_flatten]
  simp [cells, pack, batch, encode, List.map_ofFn, Function.comp_def, loaded, load_length]

end Engine.NaturalMassTree.BatchLoad
