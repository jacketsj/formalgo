import Engine.Cursor
import Engine.Traversal

namespace Engine.Access

open Formalgo.Lib.IR
open scoped Formalgo.Lib.IR
open MachineKit (Fits)

private def guard (c : ℕ) : Expr :=
  .bin .mul (.bin .less (.lit 0) (.var 2)) (.bin .less (.lit 0) (.var c))

private def dec (c : ℕ) : Stmt := .setVar c (.bin .sub (.var c) (.lit 1))

/-- Advance the cursor while it is nonzero and the visit counter still has fuel. -/
def Tree.loop (t : Tree) : Stmt :=
  .whileLoop (guard (4+t.cost)) (t.move ;; dec (4+t.cost))

theorem Tree.loop_plain (t : Tree) : plain t.loop := by
  simp [Tree.loop, plain, dec, t.move_plain]

theorem Tree.loop_run (t : Tree) {m w n i x fuel : ℕ} (a : Array ℕ) (s : State)
    (hf : t.floor ≤ m) (hm : 1 ≤ m) (hw : m < w) (hn : n ≤ m)
    (hi : i ≤ m) (hx : x ≤ m) (hs : a.size = n) (ha : Fits a m)
    (heap : s.heap = [a]) (h1 : s.env 1 = n) (h2 : s.env 2 = i) (h3 : s.env 3 = x)
    (hcount : s.env (4+t.cost) = fuel) (hbound : fuel ≤ m) :
    let r := (walk t.request n x fuel i).run a
    ∃ st k, Exec [] w t.loop s st k ∧
      k ≤ (t.cost + 2) * visits t.request n x fuel i a + 1 ∧
      st.env 0 = s.env 0 ∧ st.env 1 = n ∧ st.env 3 = x ∧
      st.inStream = s.inStream ∧ st.outStream = s.outStream ∧ st.heap = [r.2] ∧
      r.2.size = n ∧ Fits r.2 m ∧ st.env 2 = r.1 ∧ r.1 ≤ m := by
  have hw₀ : 0 < w := by omega
  have hw₁ := hm.trans_lt hw
  have evalGuard (st : State) (j f : ℕ) (hj : st.env 2 = j)
      (hc : st.env (4+t.cost) = f) (hjm : j ≤ m) (hfm : f ≤ m) :
      evalExpr w st.env (guard (4+t.cost)) = some (if j = 0 ∨ f = 0 then 0 else 1) := by
    by_cases j0 : j = 0
    · simp [guard, evalExpr, evalBinOp, hj, hc, hfm.trans_lt hw, hw₀, hw₁, j0]
    · by_cases f0 : f = 0
      · simp [guard, evalExpr, evalBinOp, hj, hc, hjm.trans_lt hw, hw₀, hw₁, f0]
      · simp [guard, evalExpr, evalBinOp, hj, hc, hjm.trans_lt hw, hfm.trans_lt hw, hw₀,
          hw₁, j0, f0, Nat.pos_of_ne_zero j0, Nat.pos_of_ne_zero f0]
  induction fuel generalizing i a s with
  | zero =>
    have hguard := evalGuard s i 0 h2 hcount hi hbound
    exact ⟨s, 1, Exec.whileFalse (by simpa using hguard), by simp [visits],
      rfl, h1, h3, rfl, rfl, heap, hs, ha, h2, hi⟩
  | succ fuel ih =>
    have hguard := evalGuard s i (fuel+1) h2 hcount hi hbound
    by_cases hz : i = 0
    · simp only [walk, if_pos hz, visits, Nat.mul_zero, Nat.zero_add]
      exact ⟨s, 1, Exec.whileFalse (by simpa [hz] using hguard), le_rfl,
        rfl, h1, h3, rfl, rfl, heap, hs, ha, h2, hi⟩
    · let r := (t.request n i x).run a
      obtain ⟨res, k, hmove, hk, henv, hin, hout, hheap, hsize, hfit, hpos, hposBound⟩ :=
        t.move_run a s hf hm hw hn hi hx hs ha heap h1 h2 h3
      have hcount' : res.env (4+t.cost) = fuel+1 := (henv _ (Or.inr le_rfl)).trans hcount
      have hfuel : fuel ≤ m := by omega
      let next := { res with env := res.env.set (4+t.cost) fuel }
      have hdec : Exec [] w (dec (4+t.cost)) res next 1 := by
        apply Exec.setVar
        simp [evalExpr, evalBinOp, hcount', hbound.trans_lt hw, hw₁]
      have keep (j : ℕ) (hj : j < 4) : next.env j = res.env j :=
        Env.set_ne _ _ (by omega)
      obtain ⟨st, k', hloop, hk', he0, he1, he3, hi', ho', hh', hs', ha', hcursor, hb⟩ :=
        ih r.2 next hposBound hsize hfit hheap
          ((keep 1 (by decide)).trans ((henv 1 (Or.inl (by decide))).trans h1))
          ((keep 2 (by decide)).trans hpos)
          ((keep 3 (by decide)).trans ((henv 3 (Or.inl (by decide))).trans h3))
          (by simp [next]) hfuel
      have hrun : (walk t.request n x (fuel+1) i).run a =
          (walk t.request n x fuel r.1).run r.2 := by
        rw [walk, if_neg hz, StateT.run_bind]
        rfl
      refine ⟨st, 1 + (k + 1) + k', ?_, ?_, ?_, he1, he3, hi'.trans hin, ho'.trans hout,
        ?_, ?_, ?_, ?_, ?_⟩
      · exact Exec.whileTrue (v := 1) (by simpa [hz] using hguard) (by decide)
          (Exec.seq hmove hdec) hloop
      · rw [visits, if_neg hz, Nat.mul_succ]
        change 1 + (k + 1) + k' ≤
          (t.cost + 2) * visits t.request n x fuel r.1 r.2 + (t.cost + 2) + 1
        change k' ≤ (t.cost + 2) * visits t.request n x fuel r.1 r.2 + 1 at hk'
        omega
      · exact he0.trans ((keep 0 (by decide)).trans (henv 0 (Or.inl (by decide))))
      · exact hrun ▸ hh'
      · exact hrun ▸ hs'
      · exact hrun ▸ ha'
      · exact hrun ▸ hcursor
      · exact hrun ▸ hb

end Engine.Access
