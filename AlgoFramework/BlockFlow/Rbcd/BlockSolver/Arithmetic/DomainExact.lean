import BlockFlow.Rbcd.BlockSolver.Arithmetic.Domain

/-! The local scan returns precisely the least violating fiber
coordinate. Hence the actual domain callback agrees with the
reference domain separator, including its chosen unit axis. -/
namespace BlockFlow.Rbcd.BlockSolver.Arithmetic
open Engine BlockFlow.Spec Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q}

def Hit (axis : Layout S i) (lo : Fiber S i→ℝ) (x : Vec ℝ (dim S i))
    (js : List (Fin (dim S i))) (c : Fiber S i) : Prop :=
  axis (.inr c)∈js ∧ x (axis (.inr c))≤lo c

theorem hit_cons (axis : Layout S i) (lo : Fiber S i→ℝ) (x : Vec ℝ (dim S i))
    (j : Fin (dim S i)) (js : List (Fin (dim S i))) (c : Fiber S i) :
    Hit axis lo x (j::js) c ↔ Hit axis lo x js c ∨ (axis.symm j=.inr c ∧ x j≤lo c) := by
  unfold Hit
  constructor
  · rintro ⟨hj,hx⟩
    rcases List.mem_cons.mp hj with he|he
    · exact Or.inr ⟨by rw [← he,Equiv.symm_apply_apply],he ▸ hx⟩
    · exact Or.inl ⟨he,hx⟩
  · rintro (⟨hj,hx⟩|⟨he,hx⟩)
    · exact ⟨List.mem_cons_of_mem _ hj,hx⟩
    · have hj : axis (.inr c)=j := by rw [← he,Equiv.apply_symm_apply]
      exact ⟨List.mem_cons.mpr (Or.inl hj),hj ▸ hx⟩

/-- A minimum is both a hit and no larger than any other hit. -/
def LeastSpec {A : Type} [LE A] (P : A→Prop) : Option A→Prop
  | none => ∀ a,¬P a
  | some a => P a ∧ ∀ b,P b→a≤b

theorem least_congr {A : Type} [LE A] {P Q : A→Prop} (h : ∀ a,P a↔Q a) (o : Option A) :
    LeastSpec P o ↔ LeastSpec Q o := by cases o <;> simp [LeastSpec,h]

-- Sketch: An added hit either becomes the minimum or the old
-- minimum stays below it and all other hits.
theorem least_add {A : Type} [LinearOrder A] {P : A→Prop} (c : A) {o : Option A}
    (h : LeastSpec P o) : LeastSpec (fun a=>P a∨a=c)
      (some (o.elim c (min c))) := by
  cases o with
  | none =>
    refine ⟨Or.inr rfl,?_⟩
    intro b hb
    rcases hb with hb|rfl
    · exact (h b hb).elim
    · exact le_rfl
  | some d =>
    change P d ∧ ∀ b,P b→d≤b at h
    change (P (min c d)∨min c d=c) ∧ ∀ b,P b∨b=c→min c d≤b
    constructor
    · by_cases hc : c≤d
      · exact Or.inr (min_eq_left hc)
      · rw [min_eq_right (le_of_not_ge hc)]
        exact Or.inl h.1
    · intro b hb
      rcases hb with hb|rfl
      · exact (min_le_right _ _).trans (h.2 b hb)
      · exact min_le_left _ _

-- Sketch: For each visited index, exactly one fiber coordinate can
-- be added to the hit set. The comparison determines whether it is
-- added, and least_add handles the same minimum selection as code.
theorem scanM_spec (axis : Layout S i) (lo : Fiber S i→ℝ) (x : Vec ℝ (dim S i))
    (js : List (Fin (dim S i))) :
    LeastSpec (Hit axis lo x js) (evalExact (scanM axis lo x js)) := by
  induction js with
  | nil => simp [scanM,LeastSpec,Hit]
  | cons j js ih =>
    rw [scanM,evalExact_bind]
    cases he : axis.symm j with
    | inl a =>
      have hc c : Hit axis lo x (j::js) c ↔ Hit axis lo x js c := by rw [hit_cons,he]; simp
      exact (least_congr hc _).mpr ih
    | inr c =>
      simp only [evalExact_bind,evalExact_ask,evalOp,evalExact_pure]
      by_cases hb : x j≤lo c
      · simp only [hb,decide_true,if_true]
        have hc d : Hit axis lo x (j::js) d ↔ Hit axis lo x js d ∨ d=c := by
          rw [hit_cons,he]
          simp only [Sum.inr.injEq]
          by_cases hd : d=c
          · subst d; simp [hb]
          · simp [hd,Ne.symm hd]
        apply (least_congr hc _).mpr
        have he' (o : Option (Fiber S i)) : o.elim c (min c)=least c o := by cases o <;> rfl
        simpa only [he'] using (least_add c ih)
      · simp only [hb,decide_false,if_false]
        have hc d : Hit axis lo x (j::js) d ↔ Hit axis lo x js d := by
          rw [hit_cons,he]
          simp only [Sum.inr.injEq]
          by_cases hd : d=c
          · subst d; simp [hb]
          · simp [hd,Ne.symm hd]
        exact (least_congr hc _).mpr ih

-- Sketch: The full local enumeration covers every fiber key.
-- The reference bad set contains exactly the scan's hits. When
-- nonempty, minimum membership and lower bounds in both directions
-- identify the selected key exactly.
theorem scanM_reference (S : SaddleSystem) (i : Fin S.q) (x : Space S i) :
    evalExact (scanM (axisIndex S i) (fun c=>S.lo c.val) (coordinates (basis S i) x)
      (List.finRange (dim S i)))=
      if h : (bad S i x).Nonempty then some ((bad S i x).min' h) else none := by
  classical
  have hs := scanM_spec (axisIndex S i) (fun c=>S.lo c.val) (coordinates (basis S i) x) (List.finRange (dim S i))
  have hc (c : Fiber S i) : Hit (axisIndex S i) (fun c=>S.lo c.val) (coordinates (basis S i) x)
      (List.finRange (dim S i)) c ↔ c∈bad S i x := by
    simp [Hit,bad,basis_at_axis]
  have hh := (least_congr hc _).mp hs
  generalize he : evalExact (scanM (axisIndex S i) (fun c=>S.lo c.val) (coordinates (basis S i) x)
      (List.finRange (dim S i)))=o at hh ⊢
  by_cases h : (bad S i x).Nonempty
  · rw [dif_pos h]
    cases o with
    | none => exact (hh _ (Finset.min'_mem _ h)).elim
    | some c =>
      have hm := hh.2 _ (Finset.min'_mem _ h)
      exact congrArg some (le_antisymm hm (Finset.min'_le _ _ hh.1))
  · rw [dif_neg h]
    cases o with
    | none => rfl
    | some c => exact (h ⟨c,hh.1⟩).elim

-- Sketch: Once the selected axis is known, both methods return
-- the same single-coordinate normal with entry −1.
theorem domainM_eval (S : SaddleSystem) (i : Fin S.q) (x : Space S i) :
    evalExact (domainM (axisIndex S i) (fun c=>S.lo c.val) (coordinates (basis S i) x))=
      (domain S i x).map (coordinates (basis S i)) := by
  classical
  unfold domainM domain
  rw [evalExact_bind,scanM_reference]
  by_cases h : (bad S i x).Nonempty
  · simp only [dif_pos h]
    simp only [Option.map_some,evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,Rat.cast_neg,
      Rat.cast_one,eval_gather,evalExact_pure]
    congr 1
    funext j
    rw [basis_coordinates]
    simp [EuclideanSpace.single_apply,eq_comm]
  · simp only [dif_neg h]
    rfl

end BlockFlow.Rbcd.BlockSolver.Arithmetic
