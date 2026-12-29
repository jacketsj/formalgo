import BlockFlow.Impl.Hierarchy.DriverAdvance
import BlockFlow.Impl.Hierarchy.StepsWords

/-! # Replay the adaptive sequence of hierarchy levels

The number of levels comes from the public schedule. Each
level pushes one frame and only its actual draws move the
shared cursor. All following labels use the new prefix.
-/

namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine BlockFlow.Gen.IncidentPack BlockFlow.Impl.Sampling
open BlockFlow.Approx BlockFlow.Approx.Level

variable {N M : ℕ} (G : Digraph N M) (a : Fin M → ℚ)
    (B r : ℕ) (ctrl : Control) (xs : List Nat)
    {call : Call} {c : Nat}

theorem run_exact (hk : Keeps call) (ha : Agrees G a B r ctrl call c)
    (k i : Nat) (s : PrefixData N) (hc : FrameWords.Bounded c s)
    (h : s.length+k = (hierarchyStepsPlan N M B).value+1) :
    ∃ s' j, FrameWords.Bounded c s' ∧ s'.length = s.length+k ∧
      Level.Replay.run xs (roundedHierarchyRunM floorRat (Incidence.make G) a B r k s) i =
        (some s',j) ∧
      run call (state G a ctrl s xs c k i) = state G a ctrl s' xs c 0 j := by
  induction k generalizing s i with
  | zero => exact ⟨s,i,hc,rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨t,j,ht,hl,hr,hm⟩ := advance G a B r ctrl s xs hk ha hc (by omega) k i
    obtain ⟨u,l,hu,hu',hs,hs'⟩ := ih j t ht (by omega)
    refine ⟨u,l,hu,by omega,?_,?_⟩
    · rw [roundedHierarchyRunM,Level.Replay.bind xs hr]
      exact hs
    · change Countdown.run flag (step call) (k+1) (state G a ctrl s xs c (k+1) i) = _
      rw [Countdown.run,if_pos (show flag _ = 0 from rfl),hm]
      exact hs'

def input (c i : Nat) : Input :=
  ((hierarchyStepsPlan N M B).value,c,ctrl,graph G a,xs,i)

theorem prefix_exact (hk : Keeps call) (ha : Agrees G a B r ctrl call c)
    (hc : N ≤ c) (i : Nat) :
    ∃ s j, FrameWords.Bounded c s ∧
      s.length = (hierarchyStepsPlan N M B).value+1 ∧
      Level.Replay.run xs (roundedPrefixM floorRat G a B r) i = (some s,j) ∧
      run call (start (input G a B ctrl xs c i)) = state G a ctrl s xs c 0 j := by
  obtain ⟨s,j,hs,hl,hr,hm⟩ := run_exact G a B r ctrl xs hk ha
    (hierarchyStepsPlan N M B).value i (PrefixData.start N) (FrameWords.start_bounded hc)
    (by rw [Nat.add_comm]; rfl)
  refine ⟨s,j,hs,?_,hr,?_⟩
  · rw [hl,Nat.add_comm]; rfl
  · rw [input,start_eq]
    exact hm

def familyWords (f : Family N) :=
  Segments.encode (List.ofFn fun i => (Buckets.row f.rows i).map Fin.val)

theorem family_eq (s : PrefixData N) :
    SuffixWords.familyTable s = familyWords (refinementDataPlan s).value.family := by
  unfold SuffixWords.familyTable familyWords
  congr 1
  apply List.ext_getElem
  · simp [RefinementData.family]
  · intro i hi hj
    simp [Buckets.row,RefinementData.family]

theorem exact_output (hk : Keeps call)
    (ha : Agrees G a B (gameExponent r) ctrl call c)
    (hc : N ≤ c) (i : Nat) :
    ∃ f j, Level.Replay.run xs (roundedBuilderRat G a B r) i = (some (some f),j) ∧
      output call (input G a B ctrl xs c i) = (1,familyWords f,j) := by
  obtain ⟨s,j,hs,_,hr,hm⟩ := prefix_exact G a B (gameExponent r) ctrl xs hk ha hc i
  refine ⟨(refinementDataPlan s).value.family,j,?_,?_⟩
  · exact (Level.Replay.bind xs hr
      (fun t => pure (some (refinementDataPlan t).value.family))).trans rfl
  · rw [output,hm,state,finish_eq s c hs,family_eq]

end BlockFlow.Impl.Hierarchy.DriverWords
