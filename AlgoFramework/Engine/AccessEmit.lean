import Engine.AccessValue
import Engine.AccessContract

namespace Engine.Access
open Formalgo.Lib.IR
open scoped Formalgo.Lib.IR
open MachineKit (Fits)

private def validKey (d : ℕ) (key : Value) : Expr :=
  .bin .less (key.emit d) (.var 1)

private def fetchCode (d : ℕ) (key : Value) : Stmt :=
  .ifThenElse (validKey d key) (.load (4+d) (.lit 0) (key.emit d)) (.setVar (4+d) (.lit 0))

private def putCode (d : ℕ) (key val : Value) : Stmt :=
  .ifThenElse (validKey d key) (.store (.lit 0) (key.emit d) (val.emit d)) .skip

def Tree.emit (d : ℕ) : Tree → Stmt
  | .finish y => .writeOut (y.emit d)
  | .fetch key t => fetchCode d key ;; t.emit (d+1)
  | .put key val t => putCode d key val ;; t.emit d
  | .branch c t e => .ifThenElse (c.emit d) (t.emit d) (e.emit d)

def Tree.cost : Tree → ℕ
  | .finish _ => 1
  | .fetch _ t | .put _ _ t => 2 + t.cost
  | .branch _ t e => max t.cost e.cost + 1

private theorem emit_plain (t : Tree) (d : ℕ) : plain (t.emit d) := by
  induction t generalizing d <;> simp_all [Tree.emit, plain, fetchCode, putCode]

theorem guard_eval (key : Value) {m w n i x : ℕ} {vs : List ℕ} {s : State}
    (ctx : Context m n i x vs s) (hw : m < w) (hkey : key.floor ≤ m) :
    evalExpr w s.env (validKey vs.length key) =
      some (if key.eval n i x vs < n then 1 else 0) := by
  simp [validKey, evalExpr, evalBinOp, (key.correct ctx hw hkey).1, ctx.arg1,
    ctx.size.trans_lt hw, ctx.positive.trans_lt hw]

theorem extend_context {m n i x v : ℕ} {vs : List ℕ} {s : State}
    (ctx : Context m n i x vs s) (hv : v ≤ m) :
    Context m n i x (vs ++ [v]) { s with env := s.env.set (4+vs.length) v } := by
  refine ⟨ctx.positive, ctx.size, ctx.index, ctx.payload, ?_, ?_, ?_, ?_, ?_⟩
  · change s.env.set (4+vs.length) v 1 = n
    rw [Env.set_ne _ _ (by omega), ctx.arg1]
  · change s.env.set (4+vs.length) v 2 = i
    rw [Env.set_ne _ _ (by omega), ctx.arg2]
  · change s.env.set (4+vs.length) v 3 = x
    rw [Env.set_ne _ _ (by omega), ctx.arg3]
  · intro j hj
    by_cases h : j < vs.length
    · simp only [Env.set_ne _ _ (by omega : 4+j ≠ 4+vs.length), List.getElem_append_left h]
      exact ctx.locals j h
    · have he : j = vs.length := by simp at hj; omega
      subst j
      simp
  · intro u hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact ctx.bounds u hu
    · exact hv

theorem fetch_run (key : Value) {m w n i x : ℕ} {vs : List ℕ} {s : State}
    {a : Array ℕ} (ctx : Context m n i x vs s) (hw : m < w)
    (hkey : key.floor ≤ m)
    (hs : a.size = n) (heap : s.heap = [a]) (ha : Fits a m) :
    let v := a[key.eval n i x vs]?.getD 0
    Exec [] w (fetchCode vs.length key) s { s with env := s.env.set (4+vs.length) v } 2 ∧
      v ≤ m := by
  have hz : 0 < w := by omega
  have e0 : evalExpr w s.env (.lit 0) = some 0 := by simp [evalExpr, hz]
  have ekey := (key.correct ctx hw hkey).1
  have hg := guard_eval key ctx hw hkey
  by_cases h : key.eval n i x vs < a.size
  · have h' : key.eval n i x vs < n := hs ▸ h
    have hload := Exec.load (procs := []) (dst := 4+vs.length) s e0 ekey
      (by simp [heap] : s.heap[0]? = some a) h ((ha _ h).trans_lt hw)
    simp only [getElem?_pos a (key.eval n i x vs) (h := h), Option.getD_some]
    exact ⟨Exec.ifTrue (by simpa [h'] using hg) (by decide : 1 ≠ 0) hload, ha _ h⟩
  · have h' : ¬ key.eval n i x vs < n := hs ▸ h
    simp only [getElem?_neg a (key.eval n i x vs) (h := h), Option.getD_none]
    exact ⟨Exec.ifFalse (by simpa [h'] using hg) (Exec.setVar s e0), Nat.zero_le _⟩

theorem put_run (key val : Value) {m w n i x : ℕ} {vs : List ℕ} {s : State}
    {a : Array ℕ} (ctx : Context m n i x vs s) (hw : m < w)
    (hkey : key.floor ≤ m) (hvalFloor : val.floor ≤ m)
    (hs : a.size = n) (heap : s.heap = [a]) (ha : Fits a m) :
    let a' := a.setIfInBounds (key.eval n i x vs) (val.eval n i x vs)
    Exec [] w (putCode vs.length key val) s { s with heap := [a'] } 2 ∧
      a'.size = n ∧ Fits a' m := by
  have hz : 0 < w := by omega
  have e0 : evalExpr w s.env (.lit 0) = some 0 := by simp [evalExpr, hz]
  have ekey := (key.correct ctx hw hkey).1
  obtain ⟨eval, hval⟩ := val.correct ctx hw hvalFloor
  have hg := guard_eval key ctx hw hkey
  dsimp
  by_cases h : key.eval n i x vs < a.size
  · have h' : key.eval n i x vs < n := hs ▸ h
    have hstore := Exec.store (procs := []) s e0 ekey eval
      (by simp [heap] : s.heap[0]? = some a) h
    simp only [Array.setIfInBounds, dif_pos h]
    refine ⟨Exec.ifTrue (by simpa [h'] using hg) (by decide : 1 ≠ 0) ?_,
      by simpa using hs, ?_⟩
    · simpa only [heap, List.set_cons_zero] using hstore
    · intro j hj
      have hj' : j < a.size := by simpa using hj
      by_cases he : key.eval n i x vs = j
      · simpa [Array.getElem_set, he] using hval
      · simpa [Array.getElem_set, he] using ha j hj'
  · have h' : ¬ key.eval n i x vs < n := hs ▸ h
    simp only [Array.setIfInBounds, dif_neg h]
    refine ⟨Exec.ifFalse (by simpa [h'] using hg) ?_, hs, ha⟩
    rw [← heap]
    exact Exec.skip s

private theorem emit_run (t : Tree) {m w n i x : ℕ} {vs : List ℕ} {s : State}
    {a : Array ℕ} (ctx : Context m n i x vs s) (hw : m < w)
    (floor : t.floor ≤ m)
    (hs : a.size = n) (heap : s.heap = [a]) (ha : Fits a m) :
    let r := (t.denote n i x vs).run a
    ∃ st k, Exec [] w (t.emit vs.length) s st k ∧ k ≤ t.cost ∧
      (∀ j, j < 4 → st.env j = s.env j) ∧ st.inStream = s.inStream ∧
      st.outStream = s.outStream ++ [r.1] ∧ st.heap = [r.2] ∧ r.2.size = n ∧ Fits r.2 m := by
  induction t generalizing vs s a with
  | finish y =>
    exact ⟨_, 1, Exec.writeOut s (y.correct ctx hw floor).1, le_rfl, fun _ _ => rfl, rfl,
      rfl, heap, hs, ha⟩
  | fetch key t ih =>
    rw [Tree.floor] at floor
    let v := a[key.eval n i x vs]?.getD 0
    let next := { s with env := s.env.set (4+vs.length) v }
    obtain ⟨hfetch, hv⟩ := fetch_run key ctx hw (by omega) hs heap ha
    obtain ⟨st, k, hr, hk, he, hi, ho, hh, hsz, hfit⟩ :=
      ih (s := next) (extend_context ctx hv) (by omega) hs heap ha
    have hlen : (vs ++ [v]).length = vs.length + 1 := by simp
    rw [hlen] at hr
    refine ⟨st, 2+k, Exec.seq hfetch hr, Nat.add_le_add_left hk 2, ?_, hi,
      ho, hh, hsz, hfit⟩
    intro j (hj : j < 4)
    have hne : j ≠ 4+vs.length := Nat.ne_of_lt (hj.trans_le (Nat.le_add_right _ _))
    calc
      st.env j = next.env j := he j hj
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
    obtain ⟨st, k, hr, hk, he, hi, ho, hh, hsz, hfit⟩ := ih ctx' (by omega) hs' rfl ha'
    exact ⟨st, 2+k, Exec.seq hput hr, Nat.add_le_add_left hk 2, he, hi, ho, hh, hsz, hfit⟩
  | branch c t e iHt iHe =>
    rw [Tree.floor] at floor
    simp only [Tree.denote, Value.select_eq]
    have hc := (c.correct ctx hw (by omega)).1
    by_cases h : c.eval n i x vs = 0
    · rw [if_pos h]
      obtain ⟨st, k, hr, hk, he, hi, ho, hh, hsz, hfit⟩ := iHe ctx (by omega) hs heap ha
      exact ⟨st, k+1, Exec.ifFalse (by simpa [h] using hc) hr,
        Nat.add_le_add_right (hk.trans (le_max_right _ _)) 1, he, hi, ho, hh, hsz, hfit⟩
    · rw [if_neg h]
      obtain ⟨st, k, hr, hk, he, hi, ho, hh, hsz, hfit⟩ := iHt ctx (by omega) hs heap ha
      exact ⟨st, k+1, Exec.ifTrue hc h hr,
        Nat.add_le_add_right (hk.trans (le_max_left _ _)) 1, he, hi, ho, hh, hsz, hfit⟩

theorem Tree.implements (t : Tree) : Implements t.request (t.emit 0) t.cost t.floor := by
  refine ⟨emit_plain t 0, ?_⟩
  intro m w n i x a s floor hm hw hn hi hx hs ha heap h1 h2 h3
  exact emit_run t (vs := []) ⟨hm, hn, hi, hx, h1, h2, h3,
    fun j hj => (Nat.not_lt_zero j hj).elim, fun v hv => (List.not_mem_nil hv).elim⟩ hw floor hs heap ha

end Engine.Access

namespace Engine.Access.Pieces

abbrev fetchCode := Access.fetchCode
abbrev putCode := Access.putCode

@[simp] theorem fetch_plain (d : ℕ) (key : Value) : plain (fetchCode d key) := rfl
@[simp] theorem put_plain (d : ℕ) (key val : Value) : plain (putCode d key val) := rfl

end Engine.Access.Pieces
