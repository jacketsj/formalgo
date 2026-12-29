/-!
# A compiler pass for open, structured programs

LLM-generated; not checked by a human.

Operations and tests may have explicit operands, including logical variable names.
The state includes any relevant resources. No host language closure appears in the
program syntax. The model interprets only the primitive leaves.
-/

namespace Staging

inductive Program (O G : Type) where
  | act (op : O)
  | seq (a b : Program O G)
  | branch (test : G) (yes no : Program O G)
  | loop (test : G) (body : Program O G)

variable {O G S : Type}

structure Model (O G S : Type) where
  action : O → S → S → Nat → Prop
  check : G → S → Bool → Prop

/-- A successful finite execution. Each guard check costs one unit. -/
inductive Run (M : Model O G S) : Program O G → S → S → Nat → Prop where
  | act {o s t n} : M.action o s t n → Run M (.act o) s t n
  | seq {a b s u t n m} :
    Run M a s u n → Run M b u t m → Run M (.seq a b) s t (n + m)
  | yes {g a b s t n} :
    M.check g s true → Run M a s t n → Run M (.branch g a b) s t (n + 1)
  | no {g a b s t n} :
    M.check g s false → Run M b s t n → Run M (.branch g a b) s t (n + 1)
  | stop {g a s} : M.check g s false → Run M (.loop g a) s s 1
  | more {g a s u t n m} :
    M.check g s true → Run M a s u n → Run M (.loop g a) u t m →
    Run M (.loop g a) s t (1 + n + m)

variable {P H T : Type}

/-- A syntactic transformation can replace each operation by a whole program. -/
structure Pass (O G P H : Type) where
  emit : O → Program P H
  guard : G → H

def Pass.lower (p : Pass O G P H) : Program O G → Program P H
  | .act o => p.emit o
  | .seq a b => .seq (p.lower a) (p.lower b)
  | .branch g l r => .branch (p.guard g) (p.lower l) (p.lower r)
  | .loop g body => .loop (p.guard g) (p.lower body)

/-- Credits may depend on both states, the chosen layout and the history.
A provider must justify the whole cost of its replacement on the same run. -/
structure Valid (A : Model O G S) (B : Model P H T)
    (p : Pass O G P H) (R : S → T → Nat → Prop) (k : Nat) : Prop where
  positive : 1 ≤ k
  test : ∀ {s t c g b}, R s t c → A.check g s b → B.check (p.guard g) t b
  op : ∀ {s t c o u n}, R s t c → A.action o s u n →
    ∃ v d m, Run B (p.emit o) t v m ∧ R u v d ∧ m + d ≤ k * n + c

end Staging
