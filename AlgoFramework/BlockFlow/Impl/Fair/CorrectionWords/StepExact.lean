import BlockFlow.Impl.Fair.CorrectionWords.Layout

/-! # The machine takes the source contraction branch

A returned cut is the only failure on valid data. On a flow
reply, the next point stores the exact source residual and adds
the returned flow to the prefix total.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

theorem Data.contract_eq (p : Data n m L) (a : Point n m) :
    evalRat (p.contract a) = (evalRat (p.call a)).bind fun y =>
      some (match y with | some (.inr f) => some f | _ => none) := by
  have hs : evalRat (scaleCapsM a.scale p.base) = some (p.caps a) :=
    evalRat_gather fun _ => rfl
  rw [contract,contractM,evalRat_bind,hs,Option.bind_some,evalRat_bind]
  change ((evalRat (p.call a)).bind _) = _
  cases evalRat (p.call a) with
  | none => rfl
  | some z =>
    rcases z with _ | (s | f) <;> rfl

theorem Room.step (h : Room p a D d w l (j+1)) (v : Valid p l r) :
    (evalRat (p.contract a) = some none ∧ output (p.input a) = (0,p.input a)) ∨
    ∃ f b, evalRat (p.contract a) = some (some f) ∧
      evalRat (remainderM p.G a.demand f) = some b ∧
      output (p.input a) = (1,p.input (a.next f b)) ∧
      Room p (a.next f b) (D*Grid.factor p.k) (d+(1+l)) (Trace.errBits l w) l j := by
  obtain ⟨y,he,hy⟩ := h.route v
  have hr : routed (ready (p.input a)) = p.actual a := by rw [h.ready_eq v]; rfl
  simp only [Data.contract_eq,he,Option.bind_some,output,hr,finish]
  cases y with
  | inl s =>
    rw [if_neg (show ¬ isFlow (p.actual a) from hy.1)]
    exact .inl ⟨rfl,rfl⟩
  | inr f =>
    have hf := h.flow v he
    obtain ⟨b,hb,ht⟩ := h.balance v hf
    rw [if_pos (show isFlow (p.actual a) from hy.1),h.update_exact v hy hf ht]
    exact .inr ⟨f,b,rfl,hb,rfl,h.advance v hf hb⟩

end BlockFlow.Impl.Fair.CorrectionWords
