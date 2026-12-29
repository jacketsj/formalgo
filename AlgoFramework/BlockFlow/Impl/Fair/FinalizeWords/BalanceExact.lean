import BlockFlow.Impl.Fair.FinalizeWords.BalancePass

/-! # Exact terminal residual with no restrictions on the endpoints -/

namespace BlockFlow.Impl.Fair.FinalizeWords.BalancePass
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open CMGPrep.EndpointCells

variable {n m D d w W l : ℕ} (G : Digraph n m) (s t : Fin n) (a : ℚ) (f : Fin m → ℚ)

def input (D w W : ℕ) : Input :=
  ((encode a,n,s.val,t.val),2^W,2^(gridWidth D (m*(2*2^w))),graphEdges G,List.ofFn (encode ∘ f))

def demand (i : Fin n) :=
  if i = s then if i = t then 0 else -a else if i = t then a else 0

theorem source : evalRat (targetM s t a) = some (demand s t a) := by
  simp only [targetM,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,zero_sub]
  rfl

theorem target_eq : (target (encode a,n,s.val,t.val)).2 = List.ofFn (encode ∘ demand s t a) := by
  simp only [target]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    simp [TargetWords.cell,demand,Fin.ext_iff,OrientedBox.opposite_encode,
      show zero = encode 0 from rfl,apply_ite encode]

theorem request_eq :
    request (input G s t a f D w W) = BalanceWords.input G (demand s t a) f D w W := by
  simp only [request,pack,input,target_eq,List.length_ofFn,graphEdges]
  rfl

theorem demand_grid (h : GridValue D w a) : Trace.Cells D w (demand s t a) := by
  intro i
  unfold demand
  split_ifs <;> first | exact h | exact h.neg | exact GridValue.zero

theorem residual (ha : GridValue D w a) (hf : Trace.Cells D w f) (hd : GridSize d D)
    (hm : m ≤ 2^l) (hw : d + Trace.errBits l w + 1 ≤ W) :
    ∃ b, evalRat (remainderM G (demand s t a) f) = some b ∧
      output (input G s t a f D w W) =
        (inflowSource G D (2^w) f,1,List.ofFn (encode ∘ b)) := by
  obtain ⟨b,hb,ho⟩ := BalanceWords.exact_output G _ f
    (demand_grid s t a ha) hf hd hm hw
  rw [output,request_eq]
  exact ⟨b,hb,Prod.ext rfl ho⟩

end BlockFlow.Impl.Fair.FinalizeWords.BalancePass
