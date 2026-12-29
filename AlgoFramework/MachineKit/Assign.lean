import MachineKit.Field

/-! Parallel assignment on arbitrary product trees. All observations see the
original state, including in assignments that permute or duplicate fields.
A fixed scratch area avoids re-evaluating a changing argument. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

private def scratch (es : List Expr) (n : Nat) : Nat :=
  es.foldr (fun e lo => max e.maxVar lo) n

private theorem scratch_bounds (es : List Expr) (n : Nat) :
    n ≤ scratch es n ∧ ∀ e ∈ es, e.maxVar ≤ scratch es n := by
  induction es with
  | nil => exact ⟨le_rfl, by simp⟩
  | cons e es ih =>
    change n ≤ max e.maxVar (scratch es n) ∧ _
    refine ⟨ih.1.trans (le_max_right _ _), ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_max_left _ _
    · exact (ih.2 v hv).trans (le_max_right _ _)

variable {A B C : Type} [Layout A] [Layout B] [Layout C] {limit : Nat}

abbrev Compiled (p : Kernel A B) (limit : Nat) :=
  Code p (ready A limit) (ready B limit)

/-- The source can change the number of registers. A change of array
contents instead goes through an operation with its own local proof. -/
def Terms.assignFrom {R : Rep A} {f : A → B} (t : Terms R f)
    (pre : ∀ {W x st}, R W x st → Resident limit W x st)
    (preserve : ∀ x, arrays (f x) = arrays x) : Code (Kernel.act f) R (ready B limit) :=
  let n := width (A := B)
  let base := scratch t.exprs n
  Code.act f (.seq (moveSpan base t.exprs) (copySpan 0 base n))
    ⟨moveSpan_wf .., copySpan_wf ..⟩ (t.exprs.length + 1 + (n + 1)) (by
      intro W x st input
      have eval := t.sound input
      have hr := pre input
      have fits := evalExprs_lt eval
      obtain ⟨hi, bound⟩ := scratch_bounds t.exprs n
      obtain ⟨mid, he, hs, hi₁, hh₁, ho₁, _⟩ := moveSpan_run (st := st) eval bound
      have len : (fields (f x)).length = n := length _
      have disjoint : 0 + (fields (f x)).length ≤ base := by
        rw [Nat.zero_add, len]
        exact hi
      obtain ⟨out, hc, hspan, hi₂, hh₂, ho₂, _⟩ :=
        copySpan_run (st := mid) disjoint hs fits
      rw [len] at hc
      have heap : out.heap = st.heap := hh₂.trans hh₁
      refine ⟨_, _, Exec.seq he hc, ?_, le_rfl⟩
      refine ⟨hr.room, hi₂.trans (hi₁.trans hr.input), ho₂.trans (ho₁.trans hr.output),
        heap.trans (hr.heap.trans (preserve x).symm), ?_, ?_, fits, ?_⟩
      · rw [heap]
        exact hr.space
      · rw [heap]
        exact hr.bounded
      · intro i h
        have v := hspan i h
        rwa [Nat.zero_add] at v)

def Terms.assign {f : A → B} (t : Terms (ready A limit) f)
    (preserve : ∀ x, arrays (f x) = arrays x) : Compiled (Kernel.act f) limit :=
  t.assignFrom id preserve

namespace Compiled
variable {p q : Kernel A B}

/-- The ordinary control operators do not demand a branch-specific
invariant. The more general Code rules can exploit one when necessary. -/
def branch {g : A → Prop} (test : Guard g (ready A limit))
    (left : Compiled p limit) (right : Compiled q limit) :
    Compiled (Kernel.branch g p q) limit :=
  Code.branch test (left.consequence (fun h => h.1) id)
    (right.consequence (fun h => h.1) id)

def loop {g : A → Prop} {body : Kernel A A} (test : Guard g (ready A limit))
    (step : Compiled body limit) : Compiled (Kernel.loop g body) limit :=
  (Code.loop test (step.consequence (fun h => h.1) id)).consequence id (fun h => h.1)

end Compiled
end MachineKit.Control
