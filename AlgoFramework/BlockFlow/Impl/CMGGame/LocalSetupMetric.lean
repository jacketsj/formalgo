import BlockFlow.Impl.CMGGame.LocalGeometryExact
import Engine.WordMetricRows
import Engine.WordMetricPairs

/-! The compact setup input stores only a fixed control, the local
geometry and a single CSR row table. This metric estimate includes
the original edge IDs, both local endpoints, the canonical capacity
words, the top labels, and the row offsets and payload. -/
namespace BlockFlow.Impl.CMGGame.LocalSetupWords

open Engine Engine.RationalWords BlockFlow.Gen
open BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph.ParentWords
open Formalgo Formalgo.Lib.IR

variable {n m a k l L C : Nat}
    (d : BlockFlow.Gen.IncidentPack.Materialized ℚ n m a k l) (rs : Vector (List (Fin (k+3))) L)

private theorem geometry_metric (hC : 1≤C) (hm : m≤C) (ha : a≤C) (hk : k≤C) (hl : l≤C)
    (hcap : ∀ e, WordMetric.Fits C (encode (d.cap e)))
    (hlabel : ∀ v,d.labels v≤C) :
    inputMetric (materializedWords d)≤16*C := by
  let edges := List.ofFn (fun i : Fin l =>
    (d.edges[i.val].val,d.tails[i.val].val,d.heads[i.val].val,encode d.capacities[i.val]))
  have ht : d.top.toList=List.ofFn d.labels := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [BlockFlow.Gen.IncidentPack.Materialized.labels,Method.readVector]
  have he : WordMetric.Fits C edges := WordMetric.ofFn hl fun e =>
    WordMetric.prod (WordMetric.nat (d.edges[e.val].isLt.le.trans hm))
      (WordMetric.prod (WordMetric.nat (d.tails[e.val].isLt.le.trans hk))
        (WordMetric.prod (WordMetric.nat (d.heads[e.val].isLt.le.trans hk)) (hcap e)))
  have ht' : WordMetric.Fits C d.top.toList := by
    rw [ht]
    exact WordMetric.ofFn hk (fun v => WordMetric.nat (hlabel v))
  have hf : WordMetric.Fits C (materializedWords d) :=
    WordMetric.prod (WordMetric.nat hk) (WordMetric.prod (WordMetric.nat ha)
      (WordMetric.prod (WordMetric.nat hl) (WordMetric.prod he ht')))
  apply WordMetric.metric_le
  · exact fun w hw => (hf w hw).trans (Nat.le_mul_of_pos_left _ (by decide : 0<16))
  · change (k :: a :: l :: (Code.encode (Value := Nat) edges ++ Code.encode (Value := Nat) d.top.toList)).length≤_
    simp only [List.length_cons]
    rw [List.length_append,WordMetric.listLength edges (k := 6) (fun _=>rfl),
      WordMetric.listLength d.top.toList (k := 1) (fun _=>rfl)]
    simp only [edges,List.length_ofFn,Vector.length_toList]
    omega

private theorem row_metric (hC : 1≤C) (hk : k+3≤C) (hL : L≤C)
    (hv : rs.toList.flatten.length≤C) :
    inputMetric (Segments.encode (rs.toList.map (List.map Fin.val)))≤4*C := by
  let rows := rs.toList.map (List.map Fin.val)
  let s := Segments.encode rows
  have hs₁ : s.1.length=L := by simp [s,rows]
  have hs₂ : s.2.length=rs.toList.flatten.length := by
    rw [Segments.encode_length,List.length_flatten]
    simp [rows,List.map_map,Function.comp_def]
  have hf : WordMetric.Fits C s := WordMetric.prod
    (WordMetric.list (hs₁ ▸ hL) (fun v hm => WordMetric.nat
      ((Segments.ends_bounded hm).trans (hs₂ ▸ hv))))
    (WordMetric.list (hs₂ ▸ hv) (fun v hm => by
      change v∈rows.flatten at hm
      obtain ⟨r,hr,hm⟩ := List.mem_flatten.mp hm
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      exact WordMetric.nat (i.isLt.le.trans hk)))
  apply WordMetric.metric_le
  · exact fun w hw => (hf w hw).trans (Nat.le_mul_of_pos_left _ (by decide : 0<4))
  · change (Code.encode (Value := Nat) s.1 ++ Code.encode (Value := Nat) s.2).length≤_
    rw [List.length_append,WordMetric.listLength s.1 (k := 1) (fun _=>rfl),
      WordMetric.listLength s.2 (k := 1) (fun _=>rfl),hs₁,hs₂]
    omega

-- Sketch: Sum three component metrics, each proved directly on its
-- actual code. This also bounds the total encoded length.
theorem setup_metric (ctl : Control) (hC : 1≤C)
    (hm : m≤C) (ha : a≤C) (hk : k+3≤C) (hl : l≤C) (hL : L≤C)
    (hv : rs.toList.flatten.length≤C) (hctl : WordMetric.Fits C ctl)
    (hcap : ∀ e, WordMetric.Fits C (encode (d.cap e)))
    (hlabel : ∀ v,d.labels v≤C) :
    inputMetric (sourceInput ctl d rs)≤64*C := by
  have hm₁ : inputMetric ctl≤22*C := WordMetric.metric_le
    (fun w hw => (hctl w hw).trans (Nat.le_mul_of_pos_left _ (by decide : 0<22))) (by
      change 22≤22*C
      omega)
  have hm₂ := geometry_metric d hC hm ha (show k≤C by omega) hl hcap hlabel
  have hm₃ := row_metric rs hC hk hL hv
  change inputMetric (ctl,materializedWords d,Segments.encode (rs.toList.map (List.map Fin.val)))≤_
  have hh := WordMetric.metric_pair_le ctl (materializedWords d,Segments.encode (rs.toList.map (List.map Fin.val)))
  have hh' := WordMetric.metric_pair_le (materializedWords d) (Segments.encode (rs.toList.map (List.map Fin.val)))
  omega

end BlockFlow.Impl.CMGGame.LocalSetupWords
