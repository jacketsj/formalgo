import BlockFlow.Impl.Level.Driver
import BlockFlow.Approx.Level.Result

/-!
# Conditional correctness of represented clustering

The node provider must meet its split contract whenever the current
parent satisfies the exterior-routing invariant. The executable
driver passes only the two actual recursive child lists, threading
scratch between them. Induction on depth establishes the original
bottom-up mixing/routing certificates for returned label records.
The error bound uses disjoint child sizes and holds for every
initial scratch state.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Gen BlockFlow.Gen.CutCoords BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.PackedGraph BlockFlow.Approx BlockFlow.Approx.Level Finset
open scoped ENNReal

variable {n m L : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {cuts : List (Finset (Fin n))}
variable (p : Params G c) (x : Input ℝ G cuts L)
variable {Q : Type} {R : Q → Type} (node : NodeCall R ℝ n m) (provide : ∀ q, PMF (R q))

/-- Conditional node success, expressed in original parent coordinates. -/
def NodeGood {A : Finset (Fin n)} {k l : ℕ} (pack : IncidentPack G A k l) :
    Option (BlockFlow.Impl.Repair.SplitData k) → Prop
  | none => (p.game A).volume A = 0
  | some s => Split.Valid p A (s.lift pack)

/-- A local provider must succeed given the already certified parent,
independently of the stale contents of the reusable rank table. -/
def NodeContract (δ : ℝ≥0∞) : Prop :=
  ∀ (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) (fuel : ℕ),
    ∀ kpack : IncidentPack G vs.toFinset (packedSize vs) (x.prepare vs hn scratch).1.1,
    Rep kpack (x.prepare vs hn scratch).1.2 x.top x.capacity cuts L →
    Ready p fuel vs.toFinset →
    Almost ((node (x.prepare vs hn scratch).1.2).interpret provide) (NodeGood p kpack) δ

/-- Returned record list carries some entire semantic partition with
its certificates on the current parent. -/
def Post (fuel : ℕ) (A : Finset (Fin n)) (out : Labels n × Scratch n) : Prop :=
  ∃ Q, out.1.Rep A Q ∧ Certified p fuel A Q

-- Sketch: The leaf record map encodes label zero and a zero-volume
-- parent already satisfies both subtree certificates.
theorem leaf_post (fuel : ℕ) (vs : List (Fin n)) (hn : vs.Nodup)
    (scratch : Scratch n) (hz : (p.game vs.toFinset).volume vs.toFinset = 0) :
    Post p fuel vs.toFinset (Labels.leaf vs, scratch) :=
  ⟨fun _ => 0, Labels.leaf_rep vs hn, certified_leaf p fuel (zero_weight p hz)⟩

-- Sketch: The original split operation combines the two recursive
-- certificates. Restricted record merging observes precisely join.
theorem merge_recursive {A U : Finset (Fin n)} {ls rs : Labels n × Scratch n}
    {fuel : ℕ} (hs : Split.Valid p A ⟨U, true⟩)
    (hl : Post p fuel U ls) (hr : Post p fuel (A \ U) rs) :
    Post p (fuel + 1) A (Labels.merge ls.1 rs.1, rs.2) := by
  obtain ⟨l, hlr, hlc⟩ := hl
  obtain ⟨r, hrr, hrc⟩ := hr
  refine ⟨join U l r, ?_, ?_⟩
  · apply Labels.merge_rep
    · simpa [inter_eq_right.mpr hs.subset] using hlr
    · exact hrr
  · exact ⟨mixes_join p hs fuel hlc.1 (fun _ => hrc.1) (by simp),
      routes_join p hs fuel hlc.2 hrc.2⟩

-- Sketch: A completed right child uses label zero. The repaired
-- mixing and routing clauses supply the same parent merge certificate.
theorem merge_finished {A U : Finset (Fin n)} {ls : Labels n × Scratch n}
    {fuel : ℕ} (hs : Split.Valid p A ⟨U, false⟩)
    (hl : Post p fuel U ls) (vs : List (Fin n)) (hn : vs.Nodup)
    (hv : vs.toFinset = A \ U) :
    Post p (fuel + 1) A (Labels.merge ls.1 (Labels.leaf vs), ls.2) := by
  obtain ⟨l, hlr, hlc⟩ := hl
  refine ⟨join U l (fun _ => 0), ?_, ?_⟩
  · apply Labels.merge_rep
    · simpa [inter_eq_right.mpr hs.subset] using hlr
    · simpa only [← hv] using Labels.leaf_rep vs hn
  · exact ⟨mixes_join p hs fuel hlc.1 (fun h => Bool.noConfusion h) (fun _ => rfl),
      routes_join p hs fuel hlc.2 (routes_leaf p _ fuel 0)⟩

-- Sketch: Increasing the error allowance preserves a probability bound.
theorem risk_mono {A : Type} {law : PMF A} {H : A → Prop} {δ ε : ℝ≥0∞}
    (h : Almost law H δ) (he : δ ≤ ε) : Almost law H ε :=
  h.trans he

-- Sketch: Every successful node draw either supplies a zero-volume
-- leaf or two disjoint smaller children. Apply the induction
-- hypotheses sequentially, including arbitrary scratch returned from
-- the left branch. Their combined failure allowance is depth times
-- the total number of parent vertices; the nonempty node pays one
-- additional per-vertex allowance.
theorem runM_almost {δ : ℝ≥0∞} (hc : NodeContract p x node provide δ)
    (fuel : ℕ) (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n)
    (hr : Ready p fuel vs.toFinset) :
    Almost ((runM x node fuel vs hn scratch).interpret provide) (Post p fuel vs.toFinset)
      (↑(fuel * vs.length) * δ) := by
  induction fuel generalizing vs scratch with
  | zero =>
    exact Almost.pure_of ⟨fun _ => 0, Labels.leaf_rep vs hn,
      certified_leaf p 0 (p.terminal_weight (by simpa using hr.volume))⟩ _
  | succ fuel ih =>
    by_cases hnil : vs.isEmpty = true
    · have he : vs = [] := by simpa using hnil
      subst vs
      simp only [runM, List.isEmpty_nil, if_true]
      exact Almost.pure_of (leaf_post p (fuel + 1) [] hn scratch
        (by simp [CMGContext.volume, cutDemand])) _
    · let prepared := x.prepare vs hn scratch
      obtain ⟨pack, hpack⟩ := x.prepare_rep vs hn scratch
      have hdraw := hc vs hn scratch (fuel + 1) pack hpack hr
      have hvpos : 1 ≤ vs.length := by
        cases vs <;> simp_all
      have hsum : δ + ↑(fuel * vs.length) * δ ≤ ↑((fuel + 1) * vs.length) * δ := by
        rw [Nat.add_mul, Nat.one_mul, Nat.cast_add, add_mul, add_comm]
        apply add_le_add_right
        have hv : (1 : ℝ≥0∞) ≤ (vs.length : ℝ≥0∞) := by exact_mod_cast hvpos
        simpa only [one_mul] using (mul_le_mul_left hv δ)
      unfold runM
      simp only [hnil, Bool.false_eq_true, if_false, Method.interpret_bind]
      apply risk_mono _ hsum
      apply hdraw.bind
      intro reply _ hgood
      cases reply with
      | none =>
        exact Almost.pure_of (leaf_post p (fuel + 1) vs hn prepared.2 hgood) _
      | some s =>
        let kids := x.children vs hn scratch s
        let split := s.lift pack
        have hsplit : Split.Valid p vs.toFinset split := hgood
        have hsets := x.children_sets vs hn scratch s hpack
        change kids.left.toFinset = split.U ∧ kids.right.toFinset = vs.toFinset \ split.U at hsets
        have hlReady : Ready p fuel kids.left.toFinset := by
          rw [hsets.1]
          exact ready_child p hr hsplit (.inl rfl) hsplit.left
        have hleft := ih kids.left kids.left_nodup prepared.2 hlReady
        have hlen : kids.left.length + kids.right.length = vs.length := by
          rw [← List.toFinset_card_of_nodup kids.left_nodup,
            ← List.toFinset_card_of_nodup kids.right_nodup, hsets.1, hsets.2,
            card_sdiff_of_subset hsplit.subset, List.toFinset_card_of_nodup hn]
          have hle := card_le_card hsplit.subset
          have he := List.toFinset_card_of_nodup hn
          omega
        have hbudget : ↑(fuel * kids.left.length) * δ + ↑(fuel * kids.right.length) * δ =
            ↑(fuel * vs.length) * δ := by
          rw [← add_mul, ← Nat.cast_add, ← Nat.mul_add, hlen]
        -- Both branches consume the same prepared left child; only
        -- the right recursion depends on the returned recursion flag.
        simp only [Method.interpret_bind]
        change Almost (( (runM x node fuel kids.left kids.left_nodup prepared.2).interpret provide).bind
          (fun left => _)) _ _
        rw [← hbudget]
        apply hleft.bind
        intro left _ hl
        rw [hsets.1] at hl
        by_cases hflag : s.recurRight = true
        · simp only [hflag, if_true, Method.interpret_bind]
          have hrReady : Ready p fuel kids.right.toFinset := by
            rw [hsets.2]
            exact ready_child p hr hsplit (.inr rfl) (hsplit.right hflag)
          have hright := ih kids.right kids.right_nodup left.2 hrReady
          apply risk_mono (hright.bind ?_) (by rw [add_zero])
          intro right _ hrc
          rw [hsets.2] at hrc
          have hs : Split.Valid p vs.toFinset ⟨split.U, true⟩ := by
            have he : split = ⟨split.U, true⟩ := by
              change Split.mk (pack.liftSet s.set) s.recurRight = Split.mk (pack.liftSet s.set) true
              rw [hflag]
            rwa [← he]
          exact Almost.pure_of (merge_recursive p hs hl hrc) 0
        · have hflagfalse : s.recurRight = false := Bool.eq_false_of_not_eq_true hflag
          simp only [hflagfalse, Bool.false_eq_true, if_false, Method.interpret_bind]
          have hs : Split.Valid p vs.toFinset ⟨split.U, false⟩ := by
            have he : split = ⟨split.U, false⟩ := by
              change Split.mk (pack.liftSet s.set) s.recurRight = Split.mk (pack.liftSet s.set) false
              rw [hflagfalse]
            rwa [← he]
          change Almost ((PMF.pure (Labels.leaf kids.right, left.2)).bind
            (fun out => PMF.pure (Labels.merge left.1 out.1, out.2))) _ _
          rw [PMF.pure_bind]
          exact Almost.pure_of (merge_finished p hs hl kids.right kids.right_nodup hsets.2) _

-- Sketch: Root record coverage is all original vertices, so one
-- final scatter reproduces the partition certified by the recursion.
theorem levelM_almost {δ : ℝ≥0∞} (hc : NodeContract p x node provide δ) :
    Almost ((levelM x node p.depth).interpret provide)
      (fun labels => Success G c p.top labels p.α p.β) (↑(p.depth * n) * δ) := by
  have h := runM_almost p x node provide hc p.depth (List.finRange n) (List.nodup_finRange n)
    (Scratch.empty n) (by simpa using ready_root p)
  simp only [List.length_finRange, List.toFinset_finRange] at h
  unfold levelM
  rw [Method.interpret_bind]
  apply risk_mono (h.bind (ε := 0) ?_) (by rw [add_zero])
  intro out _ hp
  obtain ⟨Q, hrep, hcert⟩ := hp
  have hread := hrep.root_read
  have hs : Success G c p.top Q (p.depth * p.mixCost) (2 * p.depth * p.K) :=
    ⟨mixes_root p Q p.depth hcert.1, routes_root p Q hcert.2⟩
  change Almost (PMF.pure (Method.readVector (out.1.scatter (Vector.replicate n 0)))) _ 0
  rw [hread]
  have hsucc : Success G c p.top Q p.α p.β := hs.mono (fun e => (p.pos e).le) (le_max_right ..) (le_max_right ..)
  exact Almost.pure_of (P := fun labels => Success G c p.top labels p.α p.β) hsucc 0

end BlockFlow.Impl.Level
