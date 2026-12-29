import BlockFlow.Impl.Fair.ResidualBoxPlan
import BlockFlow.Impl.Fair.ResidualRowsExact
import BlockFlow.Impl.Fair.ProgressWords
import BlockFlow.Impl.Fair.BoxWords

/-! # The saturation test and the source method agree on rational inputs -/

namespace BlockFlow.Impl.Fair.ResidualBoxWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open OrientedBox (opposite opposite_encode)

def bounds (c f θ : ℚ) (s t : Bool) : ℚ × ℚ :=
  if s = t then (c-f,c+f)
  else if (1-θ)*c ≤ (if s then f else -f) then (0,0) else (c-f,c+f)

theorem frozen_eval (c f k : ℚ) (s t : Bool) :
    evalRat (frozenM c f 0 k s t) =
      some (if s = t then false else decide (k*c ≤ if s then f else -f)) := by
  cases s <;> cases t <;> simp [frozenM,evalRat_bind,evalRat_ask,replyRat] <;> rfl

theorem edge_eval (c f θ : ℚ) (s t : Bool) :
    evalRat (boxEdge c f 0 (1-θ) s t) = some (bounds c f θ s t) := by
  rw [boxEdge,evalRat_bind,frozen_eval,Option.bind_some]
  unfold bounds
  split <;> simp only [Bool.false_eq_true,if_false,decide_eq_true_eq] <;>
    first | rfl | split_ifs <;> rfl

theorem pair_eq (s t : Nat) (a f x y : Words) :
    pair s t (a,f,x,y) = if s = t then (x,y)
      else if le (a,if s = 0 then opposite f else f) then (zero,zero) else (x,y) := by
  simp [pair,le,FixedGrid.le]

theorem selected (c f θ : ℚ) (s t : Bool) :
    pair (if s then 1 else 0) (if t then 1 else 0)
      (encode ((1-θ)*c),encode f,encode (c-f),encode (c+f)) =
      (encode (bounds c f θ s t).1,encode (bounds c f θ s t).2) := by
  cases s <;> cases t <;> simp [pair_eq,opposite_encode,le_encode,bounds]
  all_goals split <;> rfl

variable {n m : ℕ} (G : Digraph n m) (S : Vector Bool n) (c f : Fin m → ℚ) (θ : ℚ)

def values (i : Fin m) :=
  bounds (c i) (f i) θ S[(G.tail i).val] S[(G.head i).val]

def model : BoxData ℚ m :=
  ⟨fun i => (values G S c f θ i).1,fun i => (values G S c f θ i).2⟩

theorem source :
    evalRat (boxM G c f S θ) = some (model G S c f θ) := by
  have he := evalRat_gather (fun i => edge_eval (c i) (f i) θ S[(G.tail i).val] S[(G.head i).val])
  simp only [boxM,evalRat_bind,evalRat_ask,replyRat,Option.bind_some,he]
  rfl

end BlockFlow.Impl.Fair.ResidualBoxWords
