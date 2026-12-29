import Engine.AccessEmit

namespace Engine.Access

open Formalgo.Lib.IR
open scoped Formalgo.Lib.IR
open MachineKit (Fits)
open Pieces

private def moveAt (d : ℕ) : Tree → Stmt
  | .finish y => .setVar 2 (y.emit d)
  | .fetch key t => fetchCode d key ;; moveAt (d+1) t
  | .put key val t => putCode d key val ;; moveAt d t
  | .branch c t e => .ifThenElse (c.emit d) (moveAt d t) (moveAt d e)

/-- Execute one transaction and leave its result in the cursor register. -/
def Tree.move (t : Tree) : Stmt := moveAt 0 t

theorem Tree.move_plain (t : Tree) : plain t.move := by
  have go (d : ℕ) (t : Tree) : plain (moveAt d t) := by
    induction t generalizing d <;> simp_all [moveAt, plain]
  exact go 0 t

private theorem moveAt_run (t : Tree) {m w n i x : ℕ} {vs : List ℕ} {s : State}
    {a : Array ℕ} (ctx : Context m n i x vs s) (hw : m < w)
    (floor : t.floor ≤ m)
    (hs : a.size = n) (heap : s.heap = [a]) (ha : Fits a m) :
    let r := (t.denote n i x vs).run a
    ∃ st k, Exec [] w (moveAt vs.length t) s st k ∧ k ≤ t.cost ∧
      (∀ j, (j < 4 ∧ j ≠ 2) ∨ 4+vs.length+t.cost ≤ j → st.env j = s.env j) ∧ st.inStream = s.inStream ∧
      st.outStream = s.outStream ∧ st.heap = [r.2] ∧ r.2.size = n ∧ Fits r.2 m ∧
      st.env 2 = r.1 ∧ r.1 ≤ m := by
  induction t generalizing vs s a with
  | finish y =>
    obtain ⟨hy, hbound⟩ := y.correct ctx hw floor
    refine ⟨_, 1, Exec.setVar s hy, le_rfl, ?_, rfl, rfl, heap, hs, ha, ?_, hbound⟩
    · intro j hj
      exact Env.set_ne _ _ (by simp [Tree.cost] at hj; omega)
    · change s.env.set 2 (y.eval n i x vs) 2 = y.eval n i x vs
      simp
  | fetch key t ih =>
    rw [Tree.floor] at floor
    let v := a[key.eval n i x vs]?.getD 0
    let next := { s with env := s.env.set (4+vs.length) v }
    obtain ⟨hfetch, hv⟩ := fetch_run key ctx hw (by omega) hs heap ha
    obtain ⟨st, k, hr, hk, he, hi, ho, hh, hsz, hfit, hcursor, hbound⟩ :=
      ih (s := next) (extend_context ctx hv) (by omega) hs heap ha
    have hlen : (vs ++ [v]).length = vs.length + 1 := by simp
    rw [hlen] at hr
    refine ⟨st, 2+k, Exec.seq hfetch hr, Nat.add_le_add_left hk 2, ?_, hi,
      ho, hh, hsz, hfit, hcursor, hbound⟩
    intro j hj
    simp only [Tree.cost] at hj
    have hne : j ≠ 4+vs.length := by omega
    calc
      st.env j = next.env j := he j (by simp only [hlen]; omega)
      _ = s.env j := by
        change s.env.set (4+vs.length) v j = s.env j
        exact Env.set_ne _ _ hne
  | put key val t ih =>
    rw [Tree.floor] at floor
    let a' := a.setIfInBounds (key.eval n i x vs) (val.eval n i x vs)
    let next := { s with heap := [a'] }
    obtain ⟨hput, hs', ha'⟩ := put_run key val ctx hw (by omega) (by omega) hs heap ha
    have ctx' : Context m n i x vs next :=
      ⟨ctx.positive, ctx.size, ctx.index, ctx.payload, ctx.arg1, ctx.arg2,
        ctx.arg3, ctx.locals, ctx.bounds⟩
    obtain ⟨st, k, hr, hk, he, hi, ho, hh, hsz, hfit, hcursor, hbound⟩ := ih ctx' (by omega) hs' rfl ha'
    exact ⟨st, 2+k, Exec.seq hput hr, Nat.add_le_add_left hk 2, (fun j hj => he j (by simp only [Tree.cost] at hj; omega)),
      hi, ho, hh, hsz, hfit, hcursor, hbound⟩
  | branch c t e iHt iHe =>
    rw [Tree.floor] at floor
    simp only [Tree.denote, Value.select_eq]
    have hc := (c.correct ctx hw (by omega)).1
    by_cases h : c.eval n i x vs = 0
    · rw [if_pos h]
      obtain ⟨st, k, hr, hk, he, hi, ho, hh, hsz, hfit, hcursor, hbound⟩ := iHe ctx (by omega) hs heap ha
      refine ⟨st, k+1, Exec.ifFalse (by simpa [h] using hc) hr,
        Nat.add_le_add_right (hk.trans (le_max_right _ _)) 1, ?_, hi, ho, hh, hsz, hfit, hcursor, hbound⟩
      intro j hj
      have hmax := le_max_right t.cost e.cost
      exact he j (by simp only [Tree.cost] at hj; omega)
    · rw [if_neg h]
      obtain ⟨st, k, hr, hk, he, hi, ho, hh, hsz, hfit, hcursor, hbound⟩ := iHt ctx (by omega) hs heap ha
      refine ⟨st, k+1, Exec.ifTrue hc h hr,
        Nat.add_le_add_right (hk.trans (le_max_left _ _)) 1, ?_, hi, ho, hh, hsz, hfit, hcursor, hbound⟩
      intro j hj
      have hmax := le_max_left t.cost e.cost
      exact he j (by simp only [Tree.cost] at hj; omega)

theorem Tree.move_run (t : Tree) {m w n i x : ℕ} (a : Array ℕ) (s : State)
    (hf : t.floor ≤ m) (hm : 1 ≤ m) (hw : m < w)
    (hn : n ≤ m) (hi : i ≤ m) (hx : x ≤ m)
    (hs : a.size = n) (ha : Fits a m) (heap : s.heap = [a])
    (h1 : s.env 1 = n) (h2 : s.env 2 = i) (h3 : s.env 3 = x) :
    let r := (t.request n i x).run a
    ∃ st k, Exec [] w t.move s st k ∧ k ≤ t.cost ∧
      (∀ j, (j < 4 ∧ j ≠ 2) ∨ 4+t.cost ≤ j → st.env j = s.env j) ∧
      st.inStream = s.inStream ∧ st.outStream = s.outStream ∧ st.heap = [r.2] ∧
      r.2.size = n ∧ Fits r.2 m ∧ st.env 2 = r.1 ∧ r.1 ≤ m := by
  exact moveAt_run t (vs := []) ⟨hm, hn, hi, hx, h1, h2, h3,
    fun j hj => (Nat.not_lt_zero j hj).elim, fun v hv => (List.not_mem_nil hv).elim⟩ hw hf hs heap ha

end Engine.Access
