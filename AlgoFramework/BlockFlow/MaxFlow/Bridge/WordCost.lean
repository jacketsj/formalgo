import BlockFlow.MaxFlow.Bridge.WordReplay
import Engine.WordMetricPairs

/-! # Word width and charge of the public wrapper

The original labels enter the packing pass logarithmically.
Copying the compact graph and translating the answer are
linear in the original edge count. The loader reads the
whole fair tape once.
-/
namespace BlockFlow.MaxFlow.WordFlow

open Engine MachineKit.Control Formalgo Formalgo.Lib.IR Check

variable (P : BlockFlow.MaxFlow.Input) (a C : Nat) (xs : List (Fin 2))

theorem input_length :
    (words (input P a C xs)).length = (words (graph P)).length + 3 + (xs.length+1) := by
  change (words (graph P) ++ (words (a+2,240,C) ++ words (xs.map Fin.val))).length = _
  rw [List.length_append,List.length_append,WordMetric.listLength _ (k := 1) (fun _ => rfl)]
  simp only [List.length_map,show (words (a+2,240,C)).length = 3 from rfl]
  omega

def boundaryCost (P : BlockFlow.MaxFlow.Input) (len : Nat) :=
  (P.n.log2 + 1) * (10*P.m+28) + 70*P.m + 120 + len

theorem total_bound {call : Call} (p : Algorithm call) :
    total (charge p) (input P a C xs) ≤ boundaryCost P xs.length + p.cost (request (input P a C xs)) := by
  have ht := Pack.total_eq (graph P)
  rw [total,Pack.count_graph] at ht
  change Pack.work (graph P) + _ + 1 =
    (P.n.log2 + 1) * (10*P.m + 28) + 20*P.m + 43 at ht
  have hl : (graph P.normalized).2.2.2.length = P.m := Pack.count_graph P.normalized
  have hn : (graph P.normalized).1 ≤ 2*P.m+2 := P.normalized_size
  rw [total,input_length]
  unfold charge boundaryCost
  dsimp only
  rw [show (input P a C xs).1 = graph P from rfl,Pack.pack_graph,Pack.count_graph]
  simp only [ClonePlan.work_prod,ClonePlan.work_nat,ClonePlan.work_list,verifyWork]
  omega

def bits (P : BlockFlow.MaxFlow.Input) (a W n : Nat) :=
  max (Pack.labelBits P) (max (a+240) (max W (n.log2+1))) + 3

theorem metric_bound (W : Nat) :
    inputMetric (input P a (2^W) xs) ≤ 2^(bits P a W xs.length) := by
  let b := max (Pack.labelBits P) (max (a+240) (max W (xs.length.log2+1)))
  have hg := (Pack.graph_metric P).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show Pack.labelBits P ≤ b from le_max_left _ _))
  have ha : a+240 ≤ 2^b :=
    (show a+240 ≤ b by unfold b; omega).trans Nat.lt_two_pow_self.le
  have hw : (2:Nat)^W ≤ 2^b := Nat.pow_le_pow_right (by decide) (by unfold b; omega)
  have hl : xs.length < 2^b := (Nat.lt_log2_self).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show xs.length.log2+1 ≤ b by unfold b; omega))
  have ht : inputMetric (xs.map Fin.val) ≤ 2^b := by
    apply WordMetric.metric_le
    · apply WordMetric.list (by simpa only [List.length_map] using hl.le)
      intro v hv
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hv
      exact WordMetric.nat (e.isLt.le.trans (by omega))
    · rw [WordMetric.listLength _ (k := 1) (fun _ => rfl)]
      simp only [List.length_map]
      omega
  unfold input bits
  rw [pow_add]
  refine (WordMetric.metric_pair_le _ _).trans ?_
  refine (Nat.add_le_add hg (WordMetric.metric_pair_le _ _)).trans ?_
  refine (Nat.add_le_add le_rfl (Nat.add_le_add (WordMetric.metric_pair_le _ _) ht)).trans ?_
  have h := WordMetric.metric_pair_le 240 (2^W)
  simp only [WordMetric.metric_nat] at h ⊢
  change _ ≤ 2^b * 2^3
  omega

end BlockFlow.MaxFlow.WordFlow
