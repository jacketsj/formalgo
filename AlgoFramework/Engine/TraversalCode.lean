import Engine.Walk
import Engine.MeteredDriver
import Engine.AccessQuote
import Engine.Potential

/-! Compile three ordinary transactions and a bounded cursor traversal. -/
namespace Engine.Access.Traversal
open Formalgo Formalgo.Lib.IR
open scoped Formalgo.Lib.IR

def algorithm (b t e : Tree) : Traversal := ⟨b.request, t.request, e.request⟩

def code (b t e : Tree) : Stmt :=
  b.move ;; .setVar (4+t.cost) (.var 1) ;; t.loop ;; e.emit 0

theorem metered (b t e : Tree) : Metered (algorithm b t e).request (algorithm b t e).count
    (code b t e) (b.cost + t.cost + e.cost + 4) (max b.floor (max t.floor e.floor)) where
  plainCode := by simp [code, plain, b.move_plain, t.loop_plain, e.implements.plainCode]
  step := by
    intro m w n i x a s hf hm hw hn hi hx hs ha heap h1 h2 h3
    let r := (b.request n i x).run a
    obtain ⟨s₁,k₁,hr₁,hk₁,henv,hin,hout,hheap,hsz,hfit,hcursor,hbound⟩ :=
      b.move_run a s (by omega) hm hw hn hi hx hs ha heap h1 h2 h3
    let s₂ := {s₁ with env := s₁.env.set (4+t.cost) n}
    have keep (j : ℕ) (hj : j < 4) : s₂.env j = s₁.env j := Env.set_ne _ _ (by omega)
    have one := (henv 1 (Or.inl (by decide))).trans h1
    have set : Exec [] w (.setVar (4+t.cost) (.var 1)) s₁ s₂ 1 := by
      apply Exec.setVar
      simp [evalExpr, one, hn.trans_lt hw]
    obtain ⟨s₃,k₃,hr₃,hk₃,z₃,one₃,three₃,in₃,out₃,heap₃,sz₃,fit₃,cursor₃,bound₃⟩ :=
      t.loop_run (i := r.1) (fuel := n) r.2 s₂ (by omega) hm hw hn hbound hx hsz hfit hheap
        ((keep 1 (by decide)).trans one) ((keep 2 (by decide)).trans hcursor)
        ((keep 3 (by decide)).trans ((henv 3 (Or.inl (by decide))).trans h3)) (by simp [s₂]) hn
    let last := (walk t.request n x n r.1).run r.2
    obtain ⟨s₄,k₄,hr₄,hk₄,he,hii,hoo,hh,hs₄,hf₄⟩ :=
      e.implements.step last.2 s₃ (by omega) hm hw hn bound₃ hx sz₃ fit₃ heap₃ one₃ cursor₃ three₃
    refine ⟨s₄, _, Exec.seq hr₁ (Exec.seq set (Exec.seq hr₃ hr₄)), ?_,
      (he 0 (by decide)).trans (z₃.trans ((keep 0 (by decide)).trans (henv 0 (Or.inl (by decide))))),
      (he 1 (by decide)).trans (one₃.trans h1.symm), hii.trans (in₃.trans hin), ?_, hh, hs₄, hf₄⟩
    · change k₁ + (1 + (k₃ + k₄)) ≤ (b.cost + t.cost + e.cost + 4) *
        (visits t.request n x n r.1 r.2 + 1)
      rw [Nat.mul_succ]
      have := Nat.mul_le_mul_right (visits t.request n x n r.1 r.2)
        (show t.cost + 2 ≤ b.cost + t.cost + e.cost + 4 by omega)
      omega
    · rw [hoo, out₃.trans hout]
      rfl

theorem compileAs (p : Traversal) (b t e : Tree) (ok : algorithm b t e = p) :
    ∃ C : ℕ, (tdWordRAM (operations (driver (code b t e)))).SolvableWithin p.spec
      (fun q => C * p.budget q) := by
  subst p
  exact (metered b t e).compile (algorithm b t e).count_le

def Linear.spec {p : Traversal} (_ : p.Linear) := p.spec

theorem compileLinear (p : Traversal) (b t e : Tree) (ok : algorithm b t e = p) (h : p.Linear) :
    ∃ C : ℕ, (tdWordRAM (operations (driver (code b t e)))).SolvableWithin h.spec
      (fun q => C * MachineKit.length q) := by
  subst p
  obtain ⟨K,hK⟩ := h
  obtain ⟨C,hC⟩ := (metered b t e).compileWithin (algorithm b t e).count_le
    (fun q => K * MachineKit.length q) hK
  exact ⟨C * K, by simpa only [Linear.spec, spec, Nat.mul_assoc] using hC⟩

end Engine.Access.Traversal
