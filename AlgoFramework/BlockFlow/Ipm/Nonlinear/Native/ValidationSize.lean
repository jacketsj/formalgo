import BlockFlow.Ipm.Nonlinear.Execution.Validated.Bound
import Engine.WordMetric
import MachineKit.Entry

/-!
# Encoded size of the actual sparse validation input

The compiler's natural input code consists of four header words,
then the cumulative end table and member payload. End offsets are
bounded by the payload volume, and each vertex index is below the
vertex count. Thus both encoded length and magnitude follow the
same sparse family envelope, even when the sampled quality fails.
-/
namespace BlockFlow.Ipm.Nonlinear.Reachable.Validation
open Formalgo Formalgo.Lib.IR Engine BlockFlow.Impl.Sampling
open BlockFlow.Ipm.Nonlinear.Execution.Validated Driver Gen Approx.Level

-- Sketch: Each natural is one encoded word; the two lists add their
-- lengths. Products concatenate the constituent representations.
theorem input_length (x : Input) :
    (Code.encode (Value:=Nat) x).length = 4+x.2.2.1.length+x.2.2.2.length := by
  rcases x with ⟨n,cap,ends,vs⟩
  change ([n] ++ ([cap] ++ ((ends.length :: ends.flatMap (fun a => [a])) ++
    (vs.length :: vs.flatMap (fun a => [a]))))).length = _
  simp [List.length_flatMap]
  omega

-- Sketch: For a valid packed member representation, all physical
-- end offsets are at most the total member volume. Every member
-- came from an indexed Fin n, so its magnitude is at most n.
theorem pack_metric (cap : Nat) {n : Nat} (rs : List (List (Fin n))) :
    inputMetric (pack cap rs) ≤ n+cap+rs.length+(rs.map List.length).sum+4 := by
  let M := n+cap+rs.length+(rs.map List.length).sum+4
  let ys := rs.map (List.map Fin.val)
  let p := Segments.encode ys
  have hl : p.1.length = rs.length := by simp [p,ys]
  have hv : p.2.length = (rs.map List.length).sum := by simp [p,ys,List.map_map,Function.comp_def]
  have hend : ∀ a ∈ p.1, a ≤ M := by
    intro a ha
    have h := Segments.ends_bounded ha
    change a ≤ p.2.length at h
    unfold M
    omega
  have hvertex : ∀ a ∈ p.2, a ≤ M := by
    intro a ha
    change a ∈ ys.flatten at ha
    obtain ⟨row,hrow,hmem⟩ := List.mem_flatten.mp ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hmem
    have hv' := v.isLt
    unfold M
    omega
  have hlenE : p.1.length ≤ M := hl.trans_le (by unfold M; omega)
  have hlenV : p.2.length ≤ M := hv.trans_le (by unfold M; omega)
  have hf : WordMetric.Fits M (pack cap rs) := by
    change WordMetric.Fits M (n,cap,p)
    exact WordMetric.prod (WordMetric.nat (by unfold M; omega)) (WordMetric.prod
      (WordMetric.nat (by unfold M; omega)) (WordMetric.prod
        (WordMetric.list hlenE (fun a ha => WordMetric.nat (hend a ha)))
        (WordMetric.list hlenV (fun a ha => WordMetric.nat (hvertex a ha)))))
  apply WordMetric.metric_le hf
  rw [input_length]
  change 4+p.1.length+p.2.length ≤ M
  unfold M
  omega

-- Sketch: The actual optional family is either the empty list or
-- its original rows; volume and count are given by its own storage.
theorem family_metric (cap : Nat) {n : Nat} (f : Option (Family n)) :
    inputMetric (familyPack cap f) ≤ n+cap+(memberRows f).length+
      ((memberRows f).map List.length).sum+4 := by
  cases f <;> exact pack_metric cap _

-- Sketch: The natural certificate pays for the sparse validation
-- pass and the compiler's actual encoded input length. Both are
-- bounded by the same published family allowance, including the
-- empty-family case.
theorem family_total_le (cap B : Nat) {n : Nat} (f : Option (Family n))
    (hf : ∀ g, f=some g → g.count ≤ levelCountBound B*n ∧
      Buckets.size g.rows ≤ levelCountBound B*n) :
    MachineKit.Control.total work (familyPack cap f)+1 ≤ 2*guardBudget n B := by
  unfold MachineKit.Control.total MachineKit.Control.words
  rw [input_length]
  cases f with
  | none =>
    rw [familyPack,work_pack]
    simp [familyPack,pack,Segments.encode,Segments.endsFrom,guardBudget]
    omega
  | some f =>
    have ⟨hc,hv⟩ := hf f rfl
    rw [family_work]
    have hl : (familyPack cap (some f)).2.2.1.length = f.count := by
      simp [familyPack,pack]
    have hlen : (familyPack cap (some f)).2.2.2.length = Buckets.size f.rows := by
      simp [familyPack,pack,List.map_map,Function.comp_def,family_volume]
    rw [hl,hlen]
    unfold guardBudget
    omega

end BlockFlow.Ipm.Nonlinear.Reachable.Validation
