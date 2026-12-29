import BlockFlow.Ipm.Nonlinear.Native.Sampler.BuildNode

/-!
# Linear physical bottom-up tree construction

The internal-node cursor descends from the end of the internal
heap prefix to zero. All heap indices greater than the cursor
already contain canonical sums. The two children always lie
in that established range, so one local native write extends
the invariant to the next internal node.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Build
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode BlockFlow.Impl

def AboveRep (B n : Nat) (w : Fin n → ℝ) (h : Nat) (t : Memory) : Prop :=
  ∀ d≤STLevels n, ∀ j<2^d, h<2^d+j → t.read (nodeAddr B d j)=STNodeSum n w d j

-- Sketch: Every nonzero heap index below the leaf offset has
-- a unique level and position in its dyadic level interval.
-- The logarithm is proof-only, since the code uses a decreasing
-- heap index and never evaluates this decomposition.
theorem internal_index (n h : Nat) (hpos : 0<h) (hlt : h<STLeafStart n) :
    ∃ d<STLevels n, ∃ j<2^d, h=2^d+j := by
  let d := Nat.log 2 h
  have hlo : 2^d≤h := Nat.pow_log_le_self 2 (by omega)
  have hhi : h<2^(d+1) := Nat.lt_pow_succ_log_self (by decide) h
  have hd : d<STLevels n := by
    by_contra hn
    have hp := Nat.pow_le_pow_right (by decide : 0<2) (show STLevels n≤d by omega)
    unfold STLeafStart at hlt
    omega
  refine ⟨d,hd,h-2^d,?_,by omega⟩
  rw [pow_succ] at hhi
  omega

-- Sketch: If the original padded leaves are present, the only
-- valid heap nodes beyond the last internal index are those
-- leaves. Their STNodeSum is exactly STLeafVal.
theorem above_initial (B n : Nat) (w : Fin n → ℝ) (t : Memory)
    (h : ∀ j<STLeafStart n, t.read (nodeAddr B (STLevels n) j)=STLeafVal n w j) :
    AboveRep B n w (STLeafStart n-1) t := by
  intro d hd j hj hidx
  have he : d=STLevels n := by
    by_contra hn
    have hlt : d+1≤STLevels n := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0<2) hlt
    rw [pow_succ] at hp
    unfold STLeafStart at hidx
    omega
  subst d
  rw [STNodeSum_leaf]
  exact h j hj

-- Sketch: Both children of the internal index are already above
-- the cursor, so their actual stored sums realize the canonical
-- parent sum. All higher indices survive the parent write.
theorem AboveRep.advance {r B n h : Nat} {w : Fin n → ℝ} {t u : Memory}
    (hrep : AboveRep B n w (h+1) t) (hh : h+1<STLeafStart n)
    (hB : r+16≤B)
    (hout : u.read (B+(h+1))=t.read (B+2*(h+1))+t.read (B+2*(h+1)+1))
    (hf : PreservesOutside t u (fun a => (registers r).contains a ∨ a=B+(h+1))) :
    AboveRep B n w h u := by
  obtain ⟨d,hd,j,hj,he⟩ := internal_index n (h+1) (by omega) hh
  have hpow : 2^(d+1)=2*2^d := by rw [pow_succ]; ring
  have hleft : B+2*(h+1)=nodeAddr B (d+1) (2*j) := by
    unfold nodeAddr
    rw [he,hpow]
    omega
  have hright : B+2*(h+1)+1=nodeAddr B (d+1) (2*j+1) := by
    rw [hleft]
    unfold nodeAddr
    omega
  have hparent : B+(h+1)=nodeAddr B d j := by unfold nodeAddr; omega
  have hL := hrep (d+1) (by omega) (2*j) (by omega) (by omega)
  have hR := hrep (d+1) (by omega) (2*j+1) (by omega) (by omega)
  have hval : u.read (nodeAddr B d j)=STNodeSum n w d j := by
    rw [← hparent,hout,hright,hleft,hL,hR,STNodeSum_split n w hd hj]
  intro e he' k hk hidx
  by_cases hcur : 2^e+k=h+1
  · have heq : nodeAddr B e k=nodeAddr B d j := by unfold nodeAddr; omega
    obtain ⟨rfl,rfl⟩ := node_inj hk hj heq
    exact hval
  · have hne : nodeAddr B e k≠B+(h+1) := by unfold nodeAddr; omega
    exact (hf _ (by
      rintro (ha | ha)
      · exact bank_outside r _ (hB.trans (node_bound B n e k he' hk).1) ha
      · exact hne ha)).trans (hrep e he' k hk (by omega))

/-- Runtime descending parent traversal. -/
def code : LocalCode.Block := fun r =>
  CodeFragment.repeatUntil (equal (r+2) (r+7)) (step r)

-- Sketch: The zero cursor finishes the tree. Otherwise exactly
-- one internal node is materialized, and the decreasing cursor
-- extends the initialized suffix. The cost is ten instructions
-- per node, including each loop test, plus the terminal test.
theorem runs (r B n h : Nat) (w : Fin n → ℝ) (s : State) (t : Memory)
    (hB : r+16≤B) (hmax : h<STLeafStart n) (hs : Ready s B h)
    (ht : (registers r).Rep s t) (hrep : AboveRep B n w h t) :
    ∃ u, (code r).Runs sem t u (10*h+1) ∧ HeapRep B n (STNodeSum n w) u ∧
      PreservesOutside t u (fun a => (registers r).contains a ∨ (B<a ∧ a<B+STLeafStart n)) := by
  induction h generalizing s t with
  | zero =>
    have hf : sem.exec (equal (r+2) (r+7)) t=(some true,t) := by
      apply equal_true
      rw [show t.read (r+2)=s 2 from ht (2:Fin 16),
        show t.read (r+7)=s 7 from ht (7:Fin 16),hs.index,hs.zero]
      norm_num
    refine ⟨t,CodeFragment.until_stop hf,?_,fun _ _ => rfl⟩
    intro d hd j hj
    exact hrep d hd j hj (by positivity)
  | succ h ih =>
    have hf : sem.exec (equal (r+2) (r+7)) t=(some false,t) := by
      apply equal_false
      rw [show t.read (r+2)=s 2 from ht (2:Fin 16),
        show t.read (r+7)=s 7 from ht (7:Fin 16),hs.index,hs.zero]
      exact_mod_cast (show h+1≠0 by omega)
    obtain ⟨v,q,hq,hstate,hready,hout,hframe⟩ := step_runs r hs hB ht
    obtain ⟨u,hu,hnew,hrest⟩ := ih v q (by omega) hready hstate
      (hrep.advance hmax hB hout hframe)
    refine ⟨u,?_,hnew,fun a ha => (hrest a ha).trans (hframe a ?_)⟩
    · simpa only [code,show 9+(10*h+1)+1=10*(h+1)+1 by omega] using CodeFragment.until_step hf hq hu
    · rintro (hh | hh)
      · exact ha (.inl hh)
      · exact ha (.inr (by omega))

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Build
