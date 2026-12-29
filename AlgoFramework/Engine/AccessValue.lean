import Engine.AccessTree

namespace Engine.Access

open Formalgo.Lib.IR

def Value.emit (d : ℕ) : Value → Expr
  | .size => .var 1
  | .index => .var 2
  | .payload => .var 3
  | .zero => .lit 0
  | .one => .lit 1
  | .literal c => .lit c
  | .localAt j => if j < d then .var (4+j) else .lit 0
  | .less a b => .bin .less (a.emit d) (b.emit d)
  | .equal a b => .bin .eq (a.emit d) (b.emit d)
  | .quotient a b => .bin .div (a.emit d) (b.emit d)
  | .rem a b =>
    .bin .sub (a.emit d) (.bin .mul (.bin .div (a.emit d) (b.emit d)) (b.emit d))
  | .pred a => .bin .sub (a.emit d) (.bin .less (.lit 0) (a.emit d))
  | .advanceByOne lim j => .bin .add (j.emit d) (.bin .less (j.emit d) (lim.emit d))

theorem Value.correct (v : Value) {m w n i x : ℕ} {vs : List ℕ} {s : State}
    (ctx : Context m n i x vs s) (hw : m < w) (hf : v.floor ≤ m) :
    evalExpr w s.env (v.emit vs.length) = some (v.eval n i x vs) ∧ v.eval n i x vs ≤ m := by
  have h₁ := ctx.positive
  have hOne : 1 < w := h₁.trans_lt hw
  have hZero : 0 < w := by omega
  induction v with
  | size => simp [emit, eval, evalExpr, ctx.arg1, ctx.size, ctx.size.trans_lt hw]
  | index => simp [emit, eval, evalExpr, ctx.arg2, ctx.index, ctx.index.trans_lt hw]
  | payload => simp [emit, eval, evalExpr, ctx.arg3, ctx.payload, ctx.payload.trans_lt hw]
  | zero => simp [emit, eval, evalExpr, hZero]
  | one => simp [emit, eval, evalExpr, hOne, h₁]
  | literal c =>
    exact ⟨by simp [emit, eval, evalExpr, show c < w from hf.trans_lt hw], hf⟩
  | localAt j =>
    by_cases hj : j < vs.length
    · have hb := ctx.bounds vs[j] (List.getElem_mem hj)
      simp [emit, eval, hj, evalExpr, ctx.locals j hj, hb, hb.trans_lt hw]
    · simp [emit, eval, hj, evalExpr, hZero]
  | less a b ha hb =>
    have bounds : a.floor ≤ m ∧ b.floor ≤ m := by simpa [floor] using hf
    specialize ha bounds.1
    specialize hb bounds.2
    simp [emit, eval, evalExpr, evalBinOp, ha.1, hb.1, hOne]
    split <;> omega
  | equal a b ha hb =>
    have bounds : a.floor ≤ m ∧ b.floor ≤ m := by simpa [floor] using hf
    specialize ha bounds.1
    specialize hb bounds.2
    simp [emit, eval, evalExpr, evalBinOp, ha.1, hb.1, hOne]
    split <;> omega
  | quotient a b ha hb =>
    have bounds : a.floor ≤ m ∧ b.floor ≤ m := by simpa [floor] using hf
    specialize ha bounds.1
    specialize hb bounds.2
    simp [emit, eval, evalExpr, evalBinOp, ha.1, hb.1, ha.2.trans_lt hw]
    exact (Nat.div_le_self _ _).trans ha.2
  | rem a b ha hb =>
    have bounds : a.floor ≤ m ∧ b.floor ≤ m := by simpa [floor] using hf
    specialize ha bounds.1
    specialize hb bounds.2
    let av := a.eval n i x vs
    let bv := b.eval n i x vs
    have hp : av / bv * bv ≤ av := Nat.div_mul_le_self av bv
    have hfit := hp.trans_lt (ha.2.trans_lt hw)
    have hm := Nat.mod_add_div av bv
    rw [Nat.mul_comm bv] at hm
    have hr : av - av / bv * bv = av % bv := by omega
    dsimp [av, bv] at hp hfit hr
    exact ⟨by simp [emit, eval, evalExpr, evalBinOp, ha.1, hb.1, ha.2.trans_lt hw, hfit, hp, hr],
      (Nat.mod_le _ _).trans ha.2⟩
  | advanceByOne lim j hl hj =>
    have bounds : lim.floor ≤ m ∧ j.floor ≤ m := by simpa [floor] using hf
    specialize hl bounds.1
    specialize hj bounds.2
    have lt := hl.2
    have le := hj.2
    simp [emit, eval, advance, evalExpr, evalBinOp, hl.1, hj.1, hOne]
    split <;> simp <;> omega
  | pred a ha =>
    specialize ha hf
    refine ⟨?_, (Nat.sub_le _ _).trans ha.2⟩
    simp [emit, eval, evalExpr, evalBinOp, ha.1, ha.2.trans_lt hw, hOne, hZero]
    split <;> simp_all
    omega

end Engine.Access
